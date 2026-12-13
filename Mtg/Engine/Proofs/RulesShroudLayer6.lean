import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.18 Shroud AST, Counter, Layer-6 & Snapshot Proofs (`Mtg.Engine.Proofs.RulesShroudLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of permanent-level **CR 702.18 (Shroud)** (`Game/Layers/Snapshot.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.18a** (AST, canonical name, `SimpleKeyword.ofName?`, `KeywordAbility.ofSimpleName?`,
  tag matching, empty `KeywordAbility.expand`, zero expanded triggers, Layer-3 text-change
  invariance, and LKI `EventObject.hasSimpleKeyword ... .shroud` consistency)
- **CR 702.18b** (redundancy of multiple instances, `countSimple ... .shroud ≤ 1`, and
  `currentKeywords_shroud_count_le_one` / `currentKeywords_shroud_count`)
- **CR 122.1b** (absence of shroud keyword counters)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a** (battlefield-only zone
  scope, `resolveProtectionKeywords`, `baseKeywordsWithCounters`, `hasShroud_lkiSnapshot`,
  `mkLayer6InitState`, `applyLayer6Removal` including preservation under `loseHexproof`,
  `applyLayer6Entry`, `finalizeLayer6State`, `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6`,
  and `Game.snapshot` agreement on shroud).

Re-exported by `Mtg.Engine.Proofs.RulesShroud`, which adds permanent targeting prohibition,
target collection, CR 608.2b fizzling, and non-targeted attachment independence theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ObjectId`, `Target`, String & Array Helpers for `Keyword.shroud` -/

private theorem simpleKeyword_beq_shroud_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.shroud) = true ↔ sk = .shroud := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem shroud_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.shroud == sk) = true ↔ sk = .shroud := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_shroud_iff (k : KeywordAbility) :
    (k == Keyword.shroud) = true ↔ k = Keyword.shroud := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.shroud) = true ↔
      KeywordAbility.simple sk = .simple .shroud
    rw [simpleKeyword_beq_shroud_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem shroud_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.shroud == k) = true ↔ k = Keyword.shroud := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.shroud == sk) = true ↔
      KeywordAbility.simple sk = .simple .shroud
    rw [shroud_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_shroud_symm (k : KeywordAbility) :
    (Keyword.shroud == k) = (k == Keyword.shroud) :=
  Bool.eq_iff_iff.mpr
    ((shroud_beq_keyword_iff k).trans (keyword_beq_shroud_iff k).symm)

private theorem list_countShroud_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.shroud) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_shroud_push (ks : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .shroud =
      KeywordAbility.countSimple ks .shroud +
        if (k == Keyword.shroud) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.shroud) = true
  · simp [Keyword.shroud] at hk ⊢
    simp [hk]
  · simp [Keyword.shroud] at hk ⊢
    simp [hk]

private theorem hasShroud_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasShroud ks = ks.toList.any (· == Keyword.shroud) := by
  unfold KeywordAbility.hasShroud KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.shroud == x) =
      (fun x : KeywordAbility => x == Keyword.shroud) := by
    funext x
    exact keyword_beq_shroud_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem hasShroud_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShroud (a.push k) =
      (KeywordAbility.hasShroud a || (k == Keyword.shroud)) := by
  rw [hasShroud_eq_any_list, hasShroud_eq_any_list, Array.toList_push,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem list_countShroud_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.shroud) = false) :
    xs.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_shroud_eq_zero_of_not_hasShroud
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShroud ks = false) :
    KeywordAbility.countSimple ks .shroud = 0 := by
  rw [hasShroud_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countShroud_eq_zero_of_any_false h

private theorem list_countShroud_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.shroud) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.shroud) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countShroud_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.shroud) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_shroud_pos_of_hasShroud {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShroud ks = true) :
    0 < KeywordAbility.countSimple ks .shroud := by
  rw [hasShroud_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countShroud_pos_of_any_true h

private theorem list_filter_countShroud_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.shroud) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countShroud_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.shroud) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countShroud_foldl (rest.filter p) 1,
          list_countShroud_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_shroud_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .shroud ≤
      KeywordAbility.countSimple ks .shroud := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countShroud_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_shroud (s : String)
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

/-! ### 1. CR 702.18a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.18a: Canonical Oracle text name of `SimpleKeyword.shroud`. -/
theorem shroud_oracleName :
    SimpleKeyword.shroud.oracleName = "shroud" := rfl

/-- CR 702.18a: `SimpleKeyword.shroud` belongs to `SimpleKeyword.all`. -/
theorem shroud_mem_all : SimpleKeyword.shroud ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.18a: `SimpleKeyword.ofName?` parses `"shroud"` to `some .shroud`. -/
theorem shroud_ofName? :
    SimpleKeyword.ofName? "shroud" = some .shroud := by
  unfold SimpleKeyword.ofName?
  have htr : "shroud".trimAscii.copy = "shroud" :=
    trimAscii_copy_eq_self_of_no_ws_shroud "shroud" (by decide)
  have hlow : "shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.18a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Shroud"` to
`some .shroud`. -/
theorem shroud_ofName?_title :
    SimpleKeyword.ofName? "Shroud" = some .shroud := by
  unfold SimpleKeyword.ofName?
  have htr : "Shroud".trimAscii.copy = "Shroud" :=
    trimAscii_copy_eq_self_of_no_ws_shroud "Shroud" (by decide)
  have hlow : "Shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.18b: Multiple instances of shroud on the same permanent are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem shroud_not_cumulative :
    SimpleKeyword.shroud.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.18a: Layer-3 text-changing effects leave `Keyword.shroud`
unchanged. -/
theorem applyTextChanges_shroud (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.shroud = Keyword.shroud := by
  change (if tcs.isEmpty then Keyword.shroud else _) = Keyword.shroud
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.18a: `KeywordAbility.ofSimpleName?` parses `"shroud"` to `some Keyword.shroud`. -/
theorem ofSimpleName?_shroud :
    KeywordAbility.ofSimpleName? "shroud" = some Keyword.shroud := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "shroud".trimAscii.copy = "shroud" :=
    trimAscii_copy_eq_self_of_no_ws_shroud "shroud" (by decide)
  have hlow : "shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.shroud_ofName?]
  rfl

/-- CR 702.18a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Shroud"` to
`some Keyword.shroud`. -/
theorem ofSimpleName?_shroud_title :
    KeywordAbility.ofSimpleName? "Shroud" = some Keyword.shroud := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Shroud".trimAscii.copy = "Shroud" :=
    trimAscii_copy_eq_self_of_no_ws_shroud "Shroud" (by decide)
  have hlow : "Shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.shroud_ofName?]
  rfl

/-- CR 702.18a: `Keyword.shroud` matches the simple keyword tag `.simple sk` if and only if
`sk = .shroud`. -/
theorem matchesTag_shroud_simple_iff (sk : SimpleKeyword) :
    Keyword.shroud.matchesTag (.simple sk) = true ↔ sk = .shroud := by
  change (SimpleKeyword.shroud == sk) = true ↔ sk = .shroud
  exact shroud_beq_simpleKeyword_iff sk

/-- CR 702.18a: `Keyword.shroud` never matches any parameterized keyword tag (including
`.param .hexproof`, contrasting CR 702.18a shroud with CR 702.11a hexproof). -/
theorem matchesTag_shroud_param (pt : ParamKeywordTag) :
    Keyword.shroud.matchesTag (.param pt) = false := rfl

/-- CR 702.18a: A keyword `kw` matches `.simple .shroud` if and only if `kw = Keyword.shroud`. -/
theorem matchesTag_eq_simple_shroud_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple .shroud) = true ↔ kw = Keyword.shroud := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.shroud) = true ↔ KeywordAbility.simple sk = Keyword.shroud
    rw [simpleKeyword_beq_shroud_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.18a: Shroud is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_shroud_empty :
    KeywordAbility.expand Keyword.shroud = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.18a: Layer-3 text-changing effects neither add nor remove shroud
from any keyword array. -/
theorem hasShroud_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasShroud (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasShroud ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.shroud) =
        (k == Keyword.shroud) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.shroud) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasShroud
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasShroud ks
  split
  · rfl
  · rw [hasShroud_eq_any_list, hasShroud_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.shroud) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.shroud) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.18a: Layer-3 text-changing effects preserve the exact number of
shroud instances in any keyword array. -/
theorem countSimple_applyTextChanges_shroud (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .shroud =
      KeywordAbility.countSimple ks .shroud := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.shroud) =
        (k == Keyword.shroud) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.shroud) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .shroud =
    KeywordAbility.countSimple ks .shroud
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hfn : (fun n k =>
        if HasTextChange.applyTextChanges tcs k == Keyword.shroud then n + 1 else n) =
        (fun n k => if k == Keyword.shroud then n + 1 else n) := by
      funext n k
      rw [hsingle k]
    exact congrArg (fun f => ks.toList.foldl f 0) hfn

/-! ### 2. CR 702.18b — Redundancy of Multiple Shroud Instances -/

/-- CR 702.18b: `Keyword.shroud` is non-cumulative (`isCumulative = false`). -/
theorem shroud_not_cumulative : Keyword.shroud.isCumulative = false := rfl

/-- `KeywordAbility.hasShroud ks = true` iff `Keyword.shroud ∈ ks`. -/
theorem hasShroud_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasShroud ks = true ↔ Keyword.shroud ∈ ks := by
  rw [hasShroud_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hk, hbeq⟩
    have heq : k = Keyword.shroud := (keyword_beq_shroud_iff k).mp hbeq
    subst heq
    exact hk
  · intro hmem
    exact ⟨Keyword.shroud, hmem, rfl⟩

/-- `KeywordAbility.countSimple ks .shroud` is positive iff `KeywordAbility.hasShroud ks = true`. -/
theorem countSimple_shroud_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .shroud ↔ KeywordAbility.hasShroud ks = true := by
  constructor
  · intro hpos
    cases hs : KeywordAbility.hasShroud ks with
    | true => rfl
    | false =>
      have hz := countSimple_shroud_eq_zero_of_not_hasShroud hs
      omega
  · exact countSimple_shroud_pos_of_hasShroud

/-- CR 702.18b: Adding `Keyword.shroud` to an array that already has shroud is a no-op. -/
theorem add_shroud_of_hasShroud {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShroud ks = true) :
    KeywordAbility.add ks Keyword.shroud = ks := by
  unfold add
  have hcont : ks.contains Keyword.shroud = true := h
  simp [shroud_not_cumulative, hcont]

/-- CR 702.18b: Adding `Keyword.shroud` twice equals adding it once. -/
theorem add_shroud_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.shroud) Keyword.shroud =
      KeywordAbility.add ks Keyword.shroud := by
  apply add_shroud_of_hasShroud
  unfold add
  by_cases h : ks.contains Keyword.shroud = true
  · simp [shroud_not_cumulative, h]; exact h
  · simp only [shroud_not_cumulative, h, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact (hasShroud_iff_mem _).mpr (Array.mem_push_self)

/-- Adding `Keyword.shroud` always yields an array with `hasShroud = true`. -/
theorem add_shroud_hasShroud (ks : Array KeywordAbility) :
    KeywordAbility.hasShroud (KeywordAbility.add ks Keyword.shroud) = true := by
  unfold add
  by_cases h : ks.contains Keyword.shroud = true
  · simp [shroud_not_cumulative, h]; exact h
  · simp only [shroud_not_cumulative, h, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact (hasShroud_iff_mem _).mpr (Array.mem_push_self)

/-- Adding any keyword `k` gives `hasShroud = true` iff `ks` already had shroud or
`k = Keyword.shroud`. -/
theorem add_hasShroud_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShroud (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasShroud ks = true ∨ k = Keyword.shroud := by
  unfold add
  split
  · rw [hasShroud_iff_mem, hasShroud_iff_mem, Array.mem_push]
    exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
  · next hskip =>
    have hcont : ks.contains k = true := by
      cases hc : ks.contains k with
      | true => rfl
      | false =>
        simp [hc] at hskip
    constructor
    · exact Or.inl
    · rintro (hks | rfl)
      · exact hks
      · exact hcont

private theorem foldl_add_hasShroud_iff (xs : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasShroud (xs.foldl add acc) = true ↔
      KeywordAbility.hasShroud acc = true ∨ Keyword.shroud ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add acc k), add_hasShroud_iff]
    constructor
    · rintro ((hacc | rfl) | hrest)
      · exact Or.inl hacc
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (hacc | (rfl | hrest))
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has shroud iff either input has shroud. -/
theorem merge_hasShroud_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasShroud (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasShroud a = true ∨ KeywordAbility.hasShroud b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasShroud_iff, Array.mem_toList_iff, ← hasShroud_iff_mem]

/-- CR 702.18b: Adding `Keyword.shroud` to an array with at most one shroud instance produces
exact count `1`. -/
theorem countSimple_add_shroud_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .shroud ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.shroud) .shroud = 1 := by
  by_cases h : KeywordAbility.hasShroud ks = true
  · rw [add_shroud_of_hasShroud h]
    have hpos := countSimple_shroud_pos_of_hasShroud h
    omega
  · have hfalse : KeywordAbility.hasShroud ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_shroud_eq_zero_of_not_hasShroud hfalse
    have hcont : ks.contains Keyword.shroud = false := hfalse
    unfold add
    simp only [shroud_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_shroud_push, hz]
    have hbeq : (Keyword.shroud == Keyword.shroud) = true := rfl
    simp [hbeq]

/-- CR 702.18b: Adding any keyword `k` to an array with at most one shroud instance preserves
`countSimple ... .shroud ≤ 1`. -/
theorem countSimple_add_shroud_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .shroud ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .shroud ≤ 1 := by
  by_cases hk : (k == Keyword.shroud) = true
  · have heq : k = Keyword.shroud := (keyword_beq_shroud_iff k).mp hk
    subst heq
    rw [countSimple_add_shroud_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_shroud_push]
      have hkF : (k == Keyword.shroud) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.18b: Merging any keyword array `b` (even containing repeated shroud entries) into
an array `a` with at most one shroud instance never exceeds one shroud instance. -/
theorem countSimple_merge_shroud_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .shroud ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .shroud ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_shroud_le_one a k hle)

private theorem foldl_merge_hasShroud_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasShroud (xss.foldl merge acc) = true ↔
      KeywordAbility.hasShroud acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasShroud ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasShroud_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hsh⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hsh⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hsh⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hsh)
      · exact Or.inr ⟨ys, hys, hsh⟩

/-- `KeywordAbility.mergeAll kss` has shroud iff some input array in `kss` has shroud. -/
theorem mergeAll_hasShroud_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasShroud (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasShroud ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasShroud_iff]
  have hempty : KeywordAbility.hasShroud #[] = false := by
    simp [KeywordAbility.hasShroud, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.18b: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.shroud` instance, regardless of how many shroud entries appear across `kss`. -/
theorem countSimple_mergeAll_shroud_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .shroud ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .shroud ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .shroud ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_shroud_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.18a / 113.7a: `EventObject.hasSimpleKeyword o .shroud` agrees with
`KeywordAbility.hasShroud` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_shroud_eq_hasShroud (o : EventObject) :
    o.hasSimpleKeyword .shroud = KeywordAbility.hasShroud o.keywords := rfl

/-- CR 702.18a / 113.7a: `EventObject.hasSimpleKeyword o .shroud = true` if and only if
`Keyword.shroud ∈ o.keywords`. -/
theorem hasSimpleKeyword_shroud_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .shroud = true ↔ Keyword.shroud ∈ o.keywords :=
  KeywordAbility.hasShroud_iff_mem o.keywords

/-- CR 702.18a / 113.7a: When an `EventObject` has no `printed` override (`o.printed = none`),
synthesizing its `CardDef` via `EventObject.toCardDef` preserves shroud (neither changeling
merging nor toxic injection alters shroud). -/
theorem hasSimpleKeyword_shroud_toCardDef_none (o : EventObject)
    (hnone : o.printed = none) :
    KeywordAbility.hasShroud o.toCardDef.keywords = o.hasSimpleKeyword .shroud := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasShroud (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasShroud kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasShroud_push]
      change (KeywordAbility.hasShroud kws || false) = KeywordAbility.hasShroud kws
      exact Bool.or_false _
  have hbase :
      KeywordAbility.hasShroud
        (if o.changeling then KeywordAbility.merge o.keywords #[Keyword.changeling]
         else o.keywords) = KeywordAbility.hasShroud o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasShroud_iff]
      have hno : KeywordAbility.hasShroud #[Keyword.changeling] = false :=
        Bool.eq_false_iff.mpr fun h => by
          have hm := (KeywordAbility.hasShroud_iff_mem _).mp h
          simp [Keyword.shroud, Keyword.changeling] at hm
      simp [hno]
  unfold toCardDef
  simp only [hnone]
  rw [htoxic, hbase]
  rfl

/-- CR 702.18a / 113.7a: When an `EventObject` carries `printed = some c`,
`o.toCardDef.keywords` has shroud iff `c.keywords` has shroud. -/
theorem hasSimpleKeyword_shroud_toCardDef_some (o : EventObject) (c : CardDef)
    (hsome : o.printed = some c) :
    KeywordAbility.hasShroud o.toCardDef.keywords = KeywordAbility.hasShroud c.keywords := by
  simp [toCardDef, hsome]

end EventObject

/-! ### 3. CR 122.1b — Absence of Shroud Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters (or any other `CounterKind`) grants
`Keyword.shroud`. -/
theorem grantedKeyword?_ne_shroud (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.shroud := by
  cases k <;> simp [grantedKeyword?, Keyword.shroud]

end CounterKind

namespace Game

private theorem foldl_keywordCounters_no_shroud (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (hno : ∀ p ∈ entries, p.2 ≠ Keyword.shroud)
    (hacc : KeywordAbility.hasShroud acc = false) :
    KeywordAbility.hasShroud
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
    have hkw : kw ≠ Keyword.shroud := hno (k, kw) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.2 ≠ Keyword.shroud :=
      fun q hq => hno q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons]
    apply ih _ hrest
    split
    · apply Bool.eq_false_iff.mpr
      intro hsh
      rw [KeywordAbility.merge_hasShroud_iff] at hsh
      rcases hsh with h1 | h2
      · rw [hacc] at h1; exact Bool.noConfusion h1
      · rw [KeywordAbility.hasShroud_iff_mem] at h2
        split at h2
        · exact hkw (Array.eq_of_mem_replicate h2).symm
        · rw [← Array.mem_toList_iff] at h2
          simp only [List.mem_singleton] at h2
          exact hkw h2.symm
    · exact hacc

/-- CR 122.1b: `keywordCounterAbilities o` never grants `Keyword.shroud` for any permanent
or counter configuration. -/
theorem keywordCounterAbilities_hasShroud_false (o : GameObject) :
    KeywordAbility.hasShroud (keywordCounterAbilities o) = false := by
  unfold keywordCounterAbilities
  split
  · simp [KeywordAbility.hasShroud, KeywordAbility.hasSimple]
  · rw [← Array.foldl_toList]
    have hno : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.shroud := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        intro heq
        exact CounterKind.grantedKeyword?_ne_shroud k (hgk.trans (congrArg some heq))
    exact foldl_keywordCounters_no_shroud o CounterKind.keywordCounters.toList #[] hno
      (by simp [KeywordAbility.hasShroud, KeywordAbility.hasSimple])

/-- CR 122.1b: `keywordCounterAbilities o` always has `0` shroud instances. -/
theorem keywordCounterAbilities_shroud_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .shroud = 0 :=
  countSimple_shroud_eq_zero_of_not_hasShroud (keywordCounterAbilities_hasShroud_false o)

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Layer 6 -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies `Keyword.shroud` as
battlefield-only for off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`). -/
theorem keywordFunctionsInZone_shroud (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.shroud = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.18a: Any multiplicity of `Keyword.shroud` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_shroud_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.shroud) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepShroud (src : GameObject) (cmdId? : Option ColorSet)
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
    | none =>
      if dropUnchosen then acc else acc.push (.hexproof (some (.color .chosenOnSource)))
  | .hexproof (some (.subtype .chosenOnSource)) =>
    match src.status.chosenCreatureType with
    | some ty => acc.push (.hexproof (some (.subtype (.literal ty))))
    | none =>
      if dropUnchosen then acc else acc.push (.hexproof (some (.subtype .chosenOnSource)))
  | other => acc.push other

private theorem resolveProtStepShroud_hasShroud (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (acc : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShroud (resolveProtStepShroud src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasShroud acc || (k == Keyword.shroud)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasShroud
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasShroud a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasShroud_push]
        change (KeywordAbility.hasShroud a || false) = KeywordAbility.hasShroud a
        exact Bool.or_false _
  unfold resolveProtStepShroud
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.shroud) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasShroud_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasShroud_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasShroud_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => dsimp only; exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasShroud_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.shroud) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasShroud_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasShroud_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
  | _ => exact hasShroud_push acc _

private theorem resolveProtectionKeywords_foldl_hasShroud (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasShroud
        (ks.foldl (resolveProtStepShroud src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasShroud acc || ks.any (· == Keyword.shroud)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepShroud_hasShroud, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords preserves `KeywordAbility.hasShroud`. -/
theorem resolveProtectionKeywords_hasShroud (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasShroud (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasShroud ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepShroud src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasShroud]
  have hemp : KeywordAbility.hasShroud #[] = false := by
    simp [KeywordAbility.hasShroud, KeywordAbility.hasSimple]
  rw [hemp, Bool.false_or, hasShroud_eq_any_list]

private theorem resolveProtStepShroud_countSimple_shroud (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (acc : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple
        (resolveProtStepShroud src cmdId? dropUnchosen acc k) .shroud =
      KeywordAbility.countSimple acc .shroud +
        if (k == Keyword.shroud) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .shroud = KeywordAbility.countSimple a .shroud := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_shroud_push]
        exact Nat.add_zero _
  unfold resolveProtStepShroud
  cases k with
  | protection q =>
    have hneq : (KeywordAbility.protection q == Keyword.shroud) = false := rfl
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_shroud_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_shroud_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_shroud_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => dsimp only; exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_shroud_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hneq : (KeywordAbility.hexproof q? == Keyword.shroud) = false := rfl
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_shroud_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_shroud_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
  | _ => exact countSimple_shroud_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_shroud (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepShroud src cmdId? dropUnchosen) acc) .shroud =
      KeywordAbility.countSimple acc .shroud +
        ks.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepShroud_countSimple_shroud]
    by_cases hk : (k == Keyword.shroud) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countShroud_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.shroud`. -/
theorem resolveProtectionKeywords_countSimple_shroud (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .shroud =
      KeywordAbility.countSimple ks .shroud := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepShroud src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_shroud]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.18a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded shroud status. -/
theorem baseKeywordsWithCounters_lki_hasShroud (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasShroud (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasShroud o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasShroud o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.18a: A face-down masked non-LKI object has no shroud in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
shroud). -/
theorem baseKeywordsWithCounters_faceDown_hasShroud_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasShroud (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasShroud_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.18a: A face-up non-LKI object has shroud in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has shroud (regardless
of Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasShroud (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasShroud (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasShroud (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasShroud_iff, resolveProtectionKeywords_hasShroud,
    keywordCounterAbilities_hasShroud_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasShroud_applyTextChanges, or_false]

/-- CR 113.7a / 702.18a: On an LKI snapshot, `Game.hasShroud` evaluates directly to
`KeywordAbility.hasShroud o.printed.keywords`. -/
theorem hasShroud_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasShroud o = KeywordAbility.hasShroud o.printed.keywords := by
  unfold hasShroud hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasShroud o o.printed.keywords false

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes shroud. -/
theorem applyLayer6Removal_all_hasShroud (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasShroud (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasShroud, KeywordAbility.hasSimple]

/-- CR 613.1f: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
shroud unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_shroud (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasShroud
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasShroud st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasShroud_iff_mem, KeywordAbility.hasShroud_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f: `"loses [keywords]"` removes shroud when `Keyword.shroud ∈ ks`. -/
theorem applyLayer6Removal_loseShroud_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.shroud ∈ ks) :
    KeywordAbility.hasShroud
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hsh
  rw [KeywordAbility.hasShroud_iff_mem, Array.mem_filter] at hsh
  rcases hsh with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.shroud (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f: `"loses [keywords]"` leaves shroud untouched when `Keyword.shroud ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_shroud (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.shroud ∉ ks) :
    KeywordAbility.hasShroud
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasShroud st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasShroud_iff_mem, KeywordAbility.hasShroud_iff_mem,
      Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk =>
        have hsk : sk = .shroud := (simpleKeyword_beq_shroud_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | outlast _ => exact Bool.noConfusion hmatch
      | reinforce _ _ => exact Bool.noConfusion hmatch
      | transfigure _ => exact Bool.noConfusion hmatch
      | transmute _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.18a: Removing hexproof (`#[.hexproof none]`) in Layer 6 does not
remove shroud. -/
theorem applyLayer6Removal_loseHexproof_preserves_shroud (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasShroud
        (applyLayer6Removal trackKw isOnBf (.loseKeywords #[.hexproof none]) st).kw =
      KeywordAbility.hasShroud st.kw := by
  apply applyLayer6Removal_loseKeywords_preserves_shroud
  intro hmem
  rw [← Array.mem_toList_iff] at hmem
  simp only [List.mem_singleton] at hmem
  exact nomatch hmem

/-- CR 613.1f / 702.18b: Layer-6 ability removals never increase the count of shroud
instances. -/
theorem applyLayer6Removal_countSimple_shroud_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .shroud ≤
      KeywordAbility.countSimple st.kw .shroud := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_shroud_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_shroud_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .shroud ≤ _
    exact Nat.zero_le _

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains shroud grants shroud to the resulting
`Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasShroud_of_addShroud (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasShroud e.addKw = true) :
    KeywordAbility.hasShroud
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasShroud_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasShroud_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasShroud_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.18b: Applying any Layer-6 entry preserves the single-instance shroud
bound `countSimple ... .shroud ≤ 1`. -/
theorem applyLayer6Entry_countSimple_shroud_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .shroud ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .shroud ≤ 1 := by
  have hbase :
      KeywordAbility.countSimple
          (applyLayer6Removal trackKw isOnBf e.rem cur).kw .shroud ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_shroud_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_shroud_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_shroud_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_shroud_le_one _ _ hbase

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasShroud`. -/
theorem evalLayer6Fast_hasShroud_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasShroud (g.evalLayer6Fast o).kw =
      KeywordAbility.hasShroud (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasShroud (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed shroud. -/
theorem mkLayer6InitState_masked_hasShroud (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasShroud
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasShroud, KeywordAbility.hasSimple]

/-- CR 613.1a,c,f: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasShroud bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasShroud (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasShroud
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasShroud bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasShroud]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasShroud_applyTextChanges]

/-- CR 613.1f / 702.18b: `mkLayer6InitState` produces at most as many shroud instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_shroud_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .shroud ≤
      KeywordAbility.countSimple bc.keywords .shroud := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_shroud]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_shroud]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.18b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of shroud instances. -/
theorem finalizeLayer6State_countSimple_shroud_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .shroud ≤
      KeywordAbility.countSimple st.kw .shroud := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_shroud_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_shroud_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_shroud_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.18b: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .shroud ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_shroud_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .shroud ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .shroud ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_shroud_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.18b: `runLayer6Entries` preserves `countSimple ... .shroud ≤ 1` whenever
`initState` has at most one shroud instance and `finalize` does not increase shroud count. -/
theorem runLayer6Entries_countSimple_shroud_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .shroud ≤
      KeywordAbility.countSimple s.kw .shroud)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .shroud ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .shroud ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_shroud_le_one mode trackKw isOnBf _
            initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_shroud_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.18b: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
shroud instance on any object whose base card (or LKI snapshot) has at most one printed
shroud instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous
effects in `g`. -/
theorem evalLayer6Aux_countSimple_shroud_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .shroud ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .shroud ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_shroud]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc :
          (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
            g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_shroud_le_one
      · intro s
        exact finalizeLayer6State_countSimple_shroud_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_shroud_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.18b / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.shroud`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shroud instance
(`hle`). -/
theorem evalLayer6Fast_shroud_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .shroud ≤ 1 :=
  evalLayer6Aux_countSimple_shroud_le_one g false .full 2 o hle

/-- CR 702.18b / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.shroud` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed shroud instance (`hle`). -/
theorem evalLayer6_shroud_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .shroud ≤ 1 :=
  evalLayer6Aux_countSimple_shroud_le_one g true .full 2 o hle

/-- CR 702.18b / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.shroud`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shroud instance
(`hle`). -/
theorem currentKeywords_shroud_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .shroud ≤ 1 :=
  evalLayer6Aux_countSimple_shroud_le_one g false .keywords 2 o hle

/-- CR 702.18b / 613.1f: Exact shroud-instance count in `Game.currentKeywords g o` (`1` if
`g.hasShroud o = true` and `0` if `g.hasShroud o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed shroud instance (`hle`). -/
theorem currentKeywords_shroud_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .shroud =
      if g.hasShroud o then 1 else 0 := by
  have hbound := currentKeywords_shroud_count_le_one g o hle
  cases hsh : g.hasShroud o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .shroud :=
      (KeywordAbility.countSimple_shroud_pos_iff _).mpr hsh
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_shroud_eq_zero_of_not_hasShroud hsh

/-- CR 113.7a / 613.1f: `Game.snapshot g o` records the exact Layer-6 shroud status of `o`
(`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasShroud_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .shroud = KeywordAbility.hasShroud (g.evalLayer6Fast o).kw :=
  rfl

/-- CR 113.7a / 613.1f: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on shroud. -/
theorem snapshot_hasShroud_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .shroud = KeywordAbility.hasShroud (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasShroud_eq_evalLayer6 g o

end Game
end Mtg.Engine
