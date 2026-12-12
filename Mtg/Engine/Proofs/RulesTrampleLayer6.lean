import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.19 Trample AST, Counter, Layer-6 & Snapshot Proofs (`Mtg.Engine.Proofs.RulesTrampleLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.19 (Trample)** (`Game/Layers/Snapshot.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.19a** (AST, canonical name, `SimpleKeyword.ofName?`, `KeywordAbility.ofSimpleName?`,
  tag matching, empty `KeywordAbility.expand`, zero expanded triggers, Layer-3 text-change
  invariance, and LKI `EventObject.hasTrample` / `EventObject.hasSimpleKeyword` consistency)
- **CR 702.19g** (redundancy of multiple instances, `countSimple ... .trample ≤ 1`, and
  `currentKeywords_trample_count_le_one` / `currentKeywords_trample_count`)
- **CR 122.1b** (trample keyword counters and single-instance deduplication)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a** (battlefield-only zone
  scope, `resolveProtectionKeywords`, `baseKeywordsWithCounters`, `hasTrample_lkiSnapshot`,
  `mkLayer6InitState`, `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6`, and `Game.snapshot` agreement on trample).

Re-exported by `Mtg.Engine.Proofs.RulesTrample`, which adds attacking-only combat-damage
assignment, lethal-damage accounting, and default trample assignment theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ObjectId`, String & Array Helpers for `Keyword.trample` -/

private theorem simpleKeyword_beq_trample_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.trample) = true ↔ sk = .trample := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem trample_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.trample == sk) = true ↔ sk = .trample := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_trample_iff (k : KeywordAbility) :
    (k == Keyword.trample) = true ↔ k = Keyword.trample := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.trample) = true ↔
      KeywordAbility.simple sk = .simple .trample
    rw [simpleKeyword_beq_trample_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem trample_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.trample == k) = true ↔ k = Keyword.trample := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.trample == sk) = true ↔
      KeywordAbility.simple sk = .simple .trample
    rw [trample_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_trample_symm (k : KeywordAbility) :
    (Keyword.trample == k) = (k == Keyword.trample) :=
  Bool.eq_iff_iff.mpr
    ((trample_beq_keyword_iff k).trans (keyword_beq_trample_iff k).symm)

private theorem list_countTrample_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.trample then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.trample) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_trample_push (ks : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .trample =
      KeywordAbility.countSimple ks .trample +
        if (k == Keyword.trample) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.trample) = true
  · simp [Keyword.trample] at hk ⊢
    simp [hk]
  · simp [Keyword.trample] at hk ⊢
    simp [hk]

private theorem hasTrample_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasTrample ks = ks.toList.any (· == Keyword.trample) := by
  unfold KeywordAbility.hasTrample KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.trample == x) =
      (fun x : KeywordAbility => x == Keyword.trample) := by
    funext x
    exact keyword_beq_trample_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countTrample_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.trample) = false) :
    xs.foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_trample_eq_zero_of_not_hasTrample
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasTrample ks = false) :
    KeywordAbility.countSimple ks .trample = 0 := by
  rw [hasTrample_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countTrample_eq_zero_of_any_false h

private theorem list_countTrample_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.trample) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.trample) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countTrample_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.trample) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_trample_pos_of_hasTrample {ks : Array KeywordAbility}
    (h : KeywordAbility.hasTrample ks = true) :
    0 < KeywordAbility.countSimple ks .trample := by
  rw [hasTrample_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countTrample_pos_of_any_true h

private theorem list_filter_countTrample_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.trample) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countTrample_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.trample) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countTrample_foldl (rest.filter p) 1,
          list_countTrample_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_trample_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .trample ≤
      KeywordAbility.countSimple ks .trample := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countTrample_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_trample (s : String)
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

/-! ### 1. CR 702.19a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.19a: Canonical Oracle text name of `SimpleKeyword.trample`. -/
theorem trample_oracleName :
    SimpleKeyword.trample.oracleName = "trample" := rfl

/-- CR 702.19a: `SimpleKeyword.trample` belongs to `SimpleKeyword.all`. -/
theorem trample_mem_all : SimpleKeyword.trample ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.19a: `SimpleKeyword.ofName?` parses `"trample"` to `some .trample`. -/
theorem trample_ofName? :
    SimpleKeyword.ofName? "trample" = some .trample := by
  unfold SimpleKeyword.ofName?
  have htr : "trample".trimAscii.copy = "trample" :=
    trimAscii_copy_eq_self_of_no_ws_trample "trample" (by decide)
  have hlow : "trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.19a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Trample"` to
`some .trample`. -/
theorem trample_ofName?_title :
    SimpleKeyword.ofName? "Trample" = some .trample := by
  unfold SimpleKeyword.ofName?
  have htr : "Trample".trimAscii.copy = "Trample" :=
    trimAscii_copy_eq_self_of_no_ws_trample "Trample" (by decide)
  have hlow : "Trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.19g: Multiple instances of trample on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem trample_not_cumulative :
    SimpleKeyword.trample.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.19a: Layer-3 text-changing effects leave `Keyword.trample`
unchanged. -/
theorem applyTextChanges_trample (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.trample = Keyword.trample := by
  change (if tcs.isEmpty then Keyword.trample else _) = Keyword.trample
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.19a: `KeywordAbility.ofSimpleName?` parses `"trample"` to
`some Keyword.trample`. -/
theorem ofSimpleName?_trample :
    KeywordAbility.ofSimpleName? "trample" = some Keyword.trample := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "trample".trimAscii.copy = "trample" :=
    trimAscii_copy_eq_self_of_no_ws_trample "trample" (by decide)
  have hlow : "trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.trample_ofName?]
  rfl

/-- CR 702.19a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Trample"` to
`some Keyword.trample`. -/
theorem ofSimpleName?_trample_title :
    KeywordAbility.ofSimpleName? "Trample" = some Keyword.trample := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Trample".trimAscii.copy = "Trample" :=
    trimAscii_copy_eq_self_of_no_ws_trample "Trample" (by decide)
  have hlow : "Trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.trample_ofName?]
  rfl

/-- CR 702.19a: `Keyword.trample` matches the simple keyword tag `.simple sk` if and only if
`sk = .trample`. -/
theorem matchesTag_trample_simple_iff (sk : SimpleKeyword) :
    Keyword.trample.matchesTag (.simple sk) = true ↔ sk = .trample := by
  change (SimpleKeyword.trample == sk) = true ↔ sk = .trample
  exact trample_beq_simpleKeyword_iff sk

/-- CR 702.19a: `Keyword.trample` never matches any parameterized keyword tag. -/
theorem matchesTag_trample_param (pt : ParamKeywordTag) :
    Keyword.trample.matchesTag (.param pt) = false := rfl

/-- CR 702.19a: Trample is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_trample_empty :
    KeywordAbility.expand Keyword.trample = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.19a: Layer-3 text-changing effects neither add nor remove trample
from any keyword array. -/
theorem hasTrample_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasTrample (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasTrample ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.trample) =
        (k == Keyword.trample) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.trample) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasTrample
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasTrample ks
  split
  · rfl
  · rw [hasTrample_eq_any_list, hasTrample_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.trample) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.trample) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.19a: Layer-3 text-changing effects preserve the exact number of
trample instances in any keyword array. -/
theorem countSimple_applyTextChanges_trample (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .trample =
      KeywordAbility.countSimple ks .trample := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.trample) =
        (k == Keyword.trample) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.trample) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .trample =
    KeywordAbility.countSimple ks .trample
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.trample) = true then n + 1
          else n) =
        (if (k == Keyword.trample) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.trample) = true then n + 1
          else n) =
        (fun n k => if (k == Keyword.trample) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.19g — Redundancy & Deduplication of Multiple Trample Instances -/

/-- CR 702.19g: Multiple instances of trample on the same creature are redundant. -/
theorem trample_not_cumulative : Keyword.trample.isCumulative = false := rfl

/-- `KeywordAbility.hasTrample ks = true` if and only if `Keyword.trample ∈ ks`. -/
theorem hasTrample_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasTrample ks = true ↔ Keyword.trample ∈ ks := by
  rw [hasTrample_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_trample_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.trample, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .trample` if and only if
`KeywordAbility.hasTrample ks = true`. -/
theorem countSimple_trample_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .trample ↔
      KeywordAbility.hasTrample ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasTrample ks with
    | true => rfl
    | false =>
      have hz := countSimple_trample_eq_zero_of_not_hasTrample h
      omega
  · exact countSimple_trample_pos_of_hasTrample

/-- CR 702.19g: Adding `Keyword.trample` to a keyword array that already has trample is a
no-op. -/
theorem add_trample_of_hasTrample {ks : Array KeywordAbility}
    (h : KeywordAbility.hasTrample ks = true) :
    KeywordAbility.add ks Keyword.trample = ks := by
  unfold add
  have hcont : ks.contains Keyword.trample = true := h
  simp [trample_not_cumulative, hcont]

/-- Adding `Keyword.trample` guarantees `hasTrample = true`. -/
theorem add_trample_hasTrample (ks : Array KeywordAbility) :
    KeywordAbility.hasTrample (KeywordAbility.add ks Keyword.trample) = true := by
  by_cases h : KeywordAbility.hasTrample ks = true
  · rw [add_trample_of_hasTrample h]; exact h
  · have hfalse : ks.contains Keyword.trample = false := Bool.eq_false_iff.mpr h
    rw [hasTrample_iff_mem]
    unfold add
    simp only [trample_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasTrample = true` iff `ks` already had trample or
`k = Keyword.trample`. -/
theorem add_hasTrample_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasTrample (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasTrample ks = true ∨ k = Keyword.trample := by
  rw [hasTrample_iff_mem, hasTrample_iff_mem]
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
      · exact (hasTrample_iff_mem ks).mp hcont

/-- CR 702.19g: Merging two trample instances deduplicates to a single instance. -/
theorem merge_trample_dup :
    KeywordAbility.merge #[Keyword.trample] #[Keyword.trample] =
      #[Keyword.trample] := by
  have htr : KeywordAbility.hasTrample #[Keyword.trample] = true :=
    (hasTrample_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_trample_of_hasTrample htr]

/-- CR 702.19g: Merging `#[Keyword.trample]` into an array that already has trample is a
no-op. -/
theorem merge_trample_of_hasTrample {ks : Array KeywordAbility}
    (h : KeywordAbility.hasTrample ks = true) :
    KeywordAbility.merge ks #[Keyword.trample] = ks := by
  unfold merge
  simp [add_trample_of_hasTrample h]

private theorem foldl_add_hasTrample_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasTrample (xs.foldl add a) = true ↔
      KeywordAbility.hasTrample a = true ∨ Keyword.trample ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasTrample_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has trample iff either input array has trample. -/
theorem merge_hasTrample_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasTrample (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasTrample a = true ∨ KeywordAbility.hasTrample b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasTrample_iff, Array.mem_toList_iff,
    ← hasTrample_iff_mem]

/-- CR 702.19g: Adding `Keyword.trample` to an array with at most one trample instance
produces exactly one trample instance (never two). -/
theorem countSimple_add_trample_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .trample ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.trample) .trample = 1 := by
  by_cases h : KeywordAbility.hasTrample ks = true
  · rw [add_trample_of_hasTrample h]
    have hpos := countSimple_trample_pos_of_hasTrample h
    omega
  · have hfalse : KeywordAbility.hasTrample ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_trample_eq_zero_of_not_hasTrample hfalse
    have hcont : ks.contains Keyword.trample = false := hfalse
    unfold add
    simp only [trample_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_trample_push, hz]
    have hbeq : (Keyword.trample == Keyword.trample) = true := rfl
    simp [hbeq]

/-- CR 702.19g: Adding any keyword `k` to an array with at most one trample instance preserves
`countSimple ... .trample ≤ 1`. -/
theorem countSimple_add_trample_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .trample ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .trample ≤ 1 := by
  by_cases hk : (k == Keyword.trample) = true
  · have heq : k = Keyword.trample := (keyword_beq_trample_iff k).mp hk
    subst heq
    rw [countSimple_add_trample_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_trample_push]
      have hkF : (k == Keyword.trample) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.19g: Merging any keyword array `b` (even containing repeated trample entries) into
an array `a` with at most one trample instance never exceeds one trample instance. -/
theorem countSimple_merge_trample_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .trample ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .trample ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_trample_le_one a k hle)

private theorem foldl_merge_hasTrample_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasTrample (xss.foldl merge acc) = true ↔
      KeywordAbility.hasTrample acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasTrample ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasTrample_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, htr⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, htr⟩
    · rintro (hacc | ⟨ys, (rfl | hys), htr⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr htr)
      · exact Or.inr ⟨ys, hys, htr⟩

/-- `KeywordAbility.mergeAll kss` has trample iff some input array in `kss` has trample. -/
theorem mergeAll_hasTrample_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasTrample (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasTrample ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasTrample_iff]
  have hempty : KeywordAbility.hasTrample #[] = false := by
    simp [KeywordAbility.hasTrample, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.19g: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.trample` instance, regardless of how many trample entries appear across `kss`. -/
theorem countSimple_mergeAll_trample_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .trample ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .trample ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .trample ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_trample_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.19a / 113.7a: `EventObject.hasTrample o` agrees with
`o.hasSimpleKeyword .trample`. -/
theorem hasTrample_eq_hasSimpleKeyword (o : EventObject) :
    o.hasTrample = o.hasSimpleKeyword .trample := rfl

/-- CR 702.19a / 113.7a: `EventObject.hasSimpleKeyword o .trample` agrees with
`KeywordAbility.hasTrample` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_trample_eq_hasTrample (o : EventObject) :
    o.hasSimpleKeyword .trample = KeywordAbility.hasTrample o.keywords := rfl

/-- CR 702.19a / 113.7a: `EventObject.hasTrample o = true` if and only if
`Keyword.trample ∈ o.keywords`. -/
theorem hasTrample_iff_mem (o : EventObject) :
    o.hasTrample = true ↔ Keyword.trample ∈ o.keywords :=
  KeywordAbility.hasTrample_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Trample Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.19a: Canonical Oracle name of `CounterKind.trample`. -/
theorem trample_oracleName :
    CounterKind.trample.oracleName = "trample" := rfl

/-- CR 122.1b / 702.19a: A trample counter grants `Keyword.trample`. -/
theorem trample_grantedKeyword? :
    CounterKind.trample.grantedKeyword? = some Keyword.trample := rfl

/-- CR 122.1b: Only `CounterKind.trample` grants `Keyword.trample` among all counter
kinds. -/
theorem grantedKeyword?_eq_trample_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.trample ↔ k = .trample := by
  cases k <;> simp [grantedKeyword?, Keyword.trample]

/-- CR 122.1b: `(.trample, Keyword.trample)` is present in
`CounterKind.keywordCounters`. -/
theorem trample_mem_keywordCounters :
    (CounterKind.trample, Keyword.trample) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.trample]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_trample {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasTrample (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.trample ↔ p.1 = .trample) :
    KeywordAbility.hasTrample
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasTrample acc = true ∨
        ((.trample, Keyword.trample) ∈ entries ∧
          0 < o.status.counterCount .trample) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.trample ↔ q.1 = .trample :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.trample ↔ k = .trample :=
      huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasTrample_iff]
      by_cases hk : k = .trample
      · subst hk
        have hkw : kw = Keyword.trample := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasTrample #[Keyword.trample] = true :=
          (KeywordAbility.hasTrample_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.trample_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.trample := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.trample, Keyword.trample) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoTr : KeywordAbility.hasTrample
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro htr
          rw [KeywordAbility.hasTrample_iff_mem] at htr
          split at htr
          · exact hkw (Array.eq_of_mem_replicate htr).symm
          · rw [← Array.mem_toList_iff] at htr
            simp only [List.mem_singleton] at htr
            exact hkw htr.symm
        simp only [hnoTr, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .trample
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .trample) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.trample, Keyword.trample) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.19a: `keywordCounterAbilities o` grants `Keyword.trample` if and only if
`o` has at least one trample counter. -/
theorem keywordCounterAbilities_hasTrample_iff (o : GameObject) :
    KeywordAbility.hasTrample (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .trample := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .trample = 0 :=
      counterBag_count_eq_zero_of_isEmpty_trample hemp .trample
    simp [KeywordAbility.hasTrample, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList,
        p.2 = Keyword.trample ↔ p.1 = .trample := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.trample])
    rw [foldl_keywordCounters_hasTrample o CounterKind.keywordCounters.toList #[] huniq]
    have hmem :
        (CounterKind.trample, Keyword.trample) ∈
          CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.trample_mem_keywordCounters
    simp [KeywordAbility.hasTrample, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.19g: Regardless of how many trample counters are on `o`,
`keywordCounterAbilities o` contains `1` trample instance when `o` has at least one
trample counter and `0` otherwise. -/
theorem keywordCounterAbilities_trample_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .trample =
      if 0 < o.status.counterCount .trample then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .trample ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .trample ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .trample ≤ 1 by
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
        · exact KeywordAbility.countSimple_merge_trample_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .trample
  · simp only [hpos, ↓reduceIte]
    have htr : KeywordAbility.hasTrample (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasTrample_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .trample :=
      (KeywordAbility.countSimple_trample_pos_iff _).mpr htr
    omega
  · simp only [hpos, ↓reduceIte]
    have htr : KeywordAbility.hasTrample (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr
        (fun h => hpos ((keywordCounterAbilities_hasTrample_iff o).mp h))
    exact countSimple_trample_eq_zero_of_not_hasTrample htr

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Layer 6 -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies `Keyword.trample` as
battlefield-only for off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`). -/
theorem keywordFunctionsInZone_trample (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.trample = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.19a: Any multiplicity of `Keyword.trample` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_trample_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.trample) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepTrample (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem hasTrample_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasTrample (a.push k) =
      (KeywordAbility.hasTrample a || (k == Keyword.trample)) := by
  rw [hasTrample_eq_any_list, hasTrample_eq_any_list, Array.toList_push,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepTrample_hasTrample (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasTrample
        (resolveProtStepTrample src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasTrample acc || (k == Keyword.trample)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasTrample
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasTrample a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasTrample_push]
        change (KeywordAbility.hasTrample a || false) = KeywordAbility.hasTrample a
        exact Bool.or_false _
  unfold resolveProtStepTrample
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.trample) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasTrample_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasTrample_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasTrample_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasTrample_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.trample) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasTrample_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasTrample_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
  | _ => exact hasTrample_push acc _

private theorem resolveProtectionKeywords_foldl_hasTrample (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasTrample
        (ks.foldl (resolveProtStepTrample src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasTrample acc || ks.any (· == Keyword.trample)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepTrample_hasTrample, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.trample`. -/
theorem resolveProtectionKeywords_hasTrample (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasTrample (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasTrample ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepTrample src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasTrample, hasTrample_eq_any_list ks]
  have hempty : KeywordAbility.hasTrample #[] = false := by
    simp [KeywordAbility.hasTrample, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepTrample_countSimple_trample (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
        (resolveProtStepTrample src cmdId? dropUnchosen acc k) .trample =
      KeywordAbility.countSimple acc .trample +
        if (k == Keyword.trample) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .trample =
        KeywordAbility.countSimple a .trample := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_trample_push]
        change KeywordAbility.countSimple a .trample +
          (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepTrample
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.trample) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_trample_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_trample_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_trample_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_trample_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.trample) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_trample_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_trample_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
  | _ => exact countSimple_trample_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_trample (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepTrample src cmdId? dropUnchosen) acc) .trample =
      KeywordAbility.countSimple acc .trample +
        ks.foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepTrample_countSimple_trample]
    by_cases hk : (k == Keyword.trample) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countTrample_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.trample`. -/
theorem resolveProtectionKeywords_countSimple_trample (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .trample =
      KeywordAbility.countSimple ks .trample := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepTrample src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_trample]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.19a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded trample status. -/
theorem baseKeywordsWithCounters_lki_hasTrample (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasTrample (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasTrample o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasTrample o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.19a: A face-down masked non-LKI object has no printed trample in
`baseKeywordsWithCounters`; it has trample there iff it has a trample counter. -/
theorem baseKeywordsWithCounters_faceDown_hasTrample_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasTrample (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .trample := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasTrample_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.19a: A face-up non-LKI object has trample in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has trample or it has a
trample counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasTrample_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasTrample (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasTrample (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .trample := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasTrample_iff, resolveProtectionKeywords_hasTrample,
    keywordCounterAbilities_hasTrample_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasTrample_applyTextChanges]

/-- CR 113.7a / 702.19a: On an LKI snapshot, `Game.hasTrample` evaluates directly to
`KeywordAbility.hasTrample o.printed.keywords`. -/
theorem hasTrample_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasTrample o = KeywordAbility.hasTrample o.printed.keywords := by
  unfold hasTrample hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasTrample o o.printed.keywords false

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes trample. -/
theorem applyLayer6Removal_all_hasTrample (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasTrample (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasTrample, KeywordAbility.hasSimple]

/-- CR 613.1f: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
trample unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_trample (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasTrample
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasTrample st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasTrample_iff_mem, KeywordAbility.hasTrample_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f: `"loses [keywords]"` removes trample when `Keyword.trample ∈ ks`. -/
theorem applyLayer6Removal_loseTrample_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.trample ∈ ks) :
    KeywordAbility.hasTrample
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro htr
  rw [KeywordAbility.hasTrample_iff_mem, Array.mem_filter] at htr
  rcases htr with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.trample (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f: `"loses [keywords]"` leaves trample untouched when
`Keyword.trample ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_trample (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.trample ∉ ks) :
    KeywordAbility.hasTrample
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasTrample st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasTrample_iff_mem, KeywordAbility.hasTrample_iff_mem,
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
        have hsk : sk = .trample := (simpleKeyword_beq_trample_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.19g: Layer-6 ability removals never increase the count of trample
instances. -/
theorem applyLayer6Removal_countSimple_trample_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .trample ≤
      KeywordAbility.countSimple st.kw .trample := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_trample_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_trample_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .trample ≤ _
    exact Nat.zero_le _

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains trample grants trample to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasTrample_of_addTrample (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasTrample e.addKw = true) :
    KeywordAbility.hasTrample
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasTrample_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasTrample_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasTrample_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.19g: Applying any Layer-6 entry preserves the single-instance trample
bound `countSimple ... .trample ≤ 1`. -/
theorem applyLayer6Entry_countSimple_trample_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .trample ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .trample ≤ 1 := by
  have hbase :
      KeywordAbility.countSimple
          (applyLayer6Removal trackKw isOnBf e.rem cur).kw .trample ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_trample_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_trample_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_trample_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_trample_le_one _ _ hbase

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasTrample`. -/
theorem evalLayer6Fast_hasTrample_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasTrample (g.evalLayer6Fast o).kw =
      KeywordAbility.hasTrample (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasTrample (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed trample. -/
theorem mkLayer6InitState_masked_hasTrample (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasTrample
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasTrample, KeywordAbility.hasSimple]

/-- CR 613.1a,c,f: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasTrample bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasTrample (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasTrample
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasTrample bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasTrample]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasTrample_applyTextChanges]

/-- CR 613.1f / 702.19g: `mkLayer6InitState` produces at most as many trample instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_trample_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .trample ≤
      KeywordAbility.countSimple bc.keywords .trample := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_trample]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_trample]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.19g: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of trample instances. -/
theorem finalizeLayer6State_countSimple_trample_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .trample ≤
      KeywordAbility.countSimple st.kw .trample := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_trample_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_trample_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_trample_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.19g: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .trample ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_trample_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .trample ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .trample ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_trample_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.19g: `runLayer6Entries` preserves `countSimple ... .trample ≤ 1` whenever
`initState` has at most one trample instance and `finalize` does not increase trample
count. -/
theorem runLayer6Entries_countSimple_trample_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .trample ≤
      KeywordAbility.countSimple s.kw .trample)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .trample ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .trample ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_trample_le_one mode trackKw isOnBf _
            initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_trample_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.19g: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
trample instance on any object whose base card (or LKI snapshot) has at most one printed
trample instance (`hle`), regardless of trample counters, Auras, Equipment, static
abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_trample_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .trample ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .trample ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_trample]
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
      apply runLayer6Entries_countSimple_trample_le_one
      · intro s
        exact finalizeLayer6State_countSimple_trample_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_trample_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.19g / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.trample`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed trample
instance (`hle`). -/
theorem evalLayer6Fast_trample_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .trample ≤ 1 :=
  evalLayer6Aux_countSimple_trample_le_one g false .full 2 o hle

/-- CR 702.19g / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.trample`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed trample
instance (`hle`). -/
theorem evalLayer6_trample_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .trample ≤ 1 :=
  evalLayer6Aux_countSimple_trample_le_one g true .full 2 o hle

/-- CR 702.19g / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.trample`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed trample
instance (`hle`). -/
theorem currentKeywords_trample_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .trample ≤ 1 :=
  evalLayer6Aux_countSimple_trample_le_one g false .keywords 2 o hle

/-- CR 702.19g / 613.1f: Exact trample-instance count in `Game.currentKeywords g o` (`1` if
`g.hasTrample o = true` and `0` if `g.hasTrample o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed trample instance (`hle`). -/
theorem currentKeywords_trample_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .trample =
      if g.hasTrample o then 1 else 0 := by
  have hbound := currentKeywords_trample_count_le_one g o hle
  cases htr : g.hasTrample o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .trample :=
      (KeywordAbility.countSimple_trample_pos_iff _).mpr htr
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_trample_eq_zero_of_not_hasTrample htr

/-- CR 113.7a / 613.1f: `Game.snapshot g o` records the exact Layer-6 trample status of `o`
(`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasTrample_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasTrample = KeywordAbility.hasTrample (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on trample. -/
theorem snapshot_hasTrample_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasTrample = KeywordAbility.hasTrample (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasTrample_eq_evalLayer6 g o

end Game
end Mtg.Engine
