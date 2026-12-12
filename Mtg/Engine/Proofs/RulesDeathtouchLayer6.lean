import Mtg.Engine.Game.Layers.Layer56
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.2 Deathtouch AST, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesDeathtouchLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.2 (Deathtouch)** (`Game/Layers/Layer56.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.2a** (static ability AST, canonical name, `SimpleKeyword.ofName?`,
  `KeywordAbility.ofSimpleName?`, tag matching, empty `KeywordAbility.expand`, zero expanded
  triggers, Layer-3 text-change invariance, and `EventObject.hasDeathtouch` /
  `EventObject.hasSimpleKeyword` LKI consistency)
- **CR 702.2f** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... .deathtouch ≤ 1`,
  and `currentKeywords_deathtouch_count_le_one` / `currentKeywords_deathtouch_count`)
- **CR 122.1b** (deathtouch keyword counters and single-instance deduplication in
  `keywordCounterAbilities_hasDeathtouch_iff` / `keywordCounterAbilities_deathtouch_count`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.2a,d,f / 702.178b / 708.2a**
  (zone-scope characterization in `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, `hasDeathtouch_lkiSnapshot`, `mkLayer6InitState`,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` / `evalLayer6Aux`, and
  `evalLayer6Fast` vs. `evalLayer6` agreement).

Re-exported by `Mtg.Engine.Proofs.RulesDeathtouch`, which adds LKI damage-source resolution,
SBA destruction, and combat-damage / Trample excess-damage theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ObjectId`, String, Range & Array Helpers for `Keyword.deathtouch` -/

private theorem simpleKeyword_beq_deathtouch_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.deathtouch) = true ↔ sk = .deathtouch := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem deathtouch_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.deathtouch == sk) = true ↔ sk = .deathtouch := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_deathtouch_iff (k : KeywordAbility) :
    (k == Keyword.deathtouch) = true ↔ k = Keyword.deathtouch := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.deathtouch) = true ↔
      KeywordAbility.simple sk = .simple .deathtouch
    rw [simpleKeyword_beq_deathtouch_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem deathtouch_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.deathtouch == k) = true ↔ k = Keyword.deathtouch := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.deathtouch == sk) = true ↔
      KeywordAbility.simple sk = .simple .deathtouch
    rw [deathtouch_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_deathtouch_symm (k : KeywordAbility) :
    (Keyword.deathtouch == k) = (k == Keyword.deathtouch) :=
  Bool.eq_iff_iff.mpr
    ((deathtouch_beq_keyword_iff k).trans (keyword_beq_deathtouch_iff k).symm)

private theorem list_countDeathtouch_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.deathtouch) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_deathtouch_push (ks : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .deathtouch =
      KeywordAbility.countSimple ks .deathtouch +
        if (k == Keyword.deathtouch) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.deathtouch) = true
  · simp [Keyword.deathtouch] at hk ⊢
    simp [hk]
  · simp [Keyword.deathtouch] at hk ⊢
    simp [hk]

theorem hasDeathtouch_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch ks = ks.toList.any (· == Keyword.deathtouch) := by
  unfold KeywordAbility.hasDeathtouch KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.deathtouch == x) =
      (fun x : KeywordAbility => x == Keyword.deathtouch) := by
    funext x
    exact keyword_beq_deathtouch_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countDeathtouch_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.deathtouch) = false) :
    xs.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_deathtouch_eq_zero_of_not_hasDeathtouch
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDeathtouch ks = false) :
    KeywordAbility.countSimple ks .deathtouch = 0 := by
  rw [hasDeathtouch_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDeathtouch_eq_zero_of_any_false h

private theorem list_countDeathtouch_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.deathtouch) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.deathtouch) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDeathtouch_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.deathtouch) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_deathtouch_pos_of_hasDeathtouch {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDeathtouch ks = true) :
    0 < KeywordAbility.countSimple ks .deathtouch := by
  rw [hasDeathtouch_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDeathtouch_pos_of_any_true h

private theorem list_filter_countDeathtouch_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.deathtouch) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDeathtouch_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.deathtouch) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDeathtouch_foldl (rest.filter p) 1,
          list_countDeathtouch_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_deathtouch_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .deathtouch ≤
      KeywordAbility.countSimple ks .deathtouch := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countDeathtouch_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_deathtouch (s : String)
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

/-! ### 1. CR 702.2a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.2a: Canonical Oracle text name of `SimpleKeyword.deathtouch`. -/
theorem deathtouch_oracleName :
    SimpleKeyword.deathtouch.oracleName = "deathtouch" := rfl

/-- CR 702.2a: `SimpleKeyword.deathtouch` belongs to `SimpleKeyword.all`. -/
theorem deathtouch_mem_all : SimpleKeyword.deathtouch ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.2a: `SimpleKeyword.ofName?` parses `"deathtouch"` to `some .deathtouch`. -/
theorem deathtouch_ofName? :
    SimpleKeyword.ofName? "deathtouch" = some .deathtouch := by
  unfold SimpleKeyword.ofName?
  have htr : "deathtouch".trimAscii.copy = "deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws_deathtouch "deathtouch" (by decide)
  have hlow : "deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.2a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Deathtouch"` to
`some .deathtouch`. -/
theorem deathtouch_ofName?_title :
    SimpleKeyword.ofName? "Deathtouch" = some .deathtouch := by
  unfold SimpleKeyword.ofName?
  have htr : "Deathtouch".trimAscii.copy = "Deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws_deathtouch "Deathtouch" (by decide)
  have hlow : "Deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.2f: Multiple instances of deathtouch on the same object are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem deathtouch_not_cumulative :
    SimpleKeyword.deathtouch.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.2a: Layer-3 text-changing effects leave `Keyword.deathtouch`
unchanged. -/
theorem applyTextChanges_deathtouch (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.deathtouch = Keyword.deathtouch := by
  change (if tcs.isEmpty then Keyword.deathtouch else _) = Keyword.deathtouch
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.2a: `KeywordAbility.ofSimpleName?` parses `"deathtouch"` to
`some Keyword.deathtouch`. -/
theorem ofSimpleName?_deathtouch :
    KeywordAbility.ofSimpleName? "deathtouch" = some Keyword.deathtouch := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "deathtouch".trimAscii.copy = "deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws_deathtouch "deathtouch" (by decide)
  have hlow : "deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.deathtouch_ofName?]
  rfl

/-- CR 702.2a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Deathtouch"` to
`some Keyword.deathtouch`. -/
theorem ofSimpleName?_deathtouch_title :
    KeywordAbility.ofSimpleName? "Deathtouch" = some Keyword.deathtouch := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Deathtouch".trimAscii.copy = "Deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws_deathtouch "Deathtouch" (by decide)
  have hlow : "Deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.deathtouch_ofName?]
  rfl

/-- CR 702.2a: `Keyword.deathtouch` matches the simple keyword tag `.simple sk` if and only if
`sk = .deathtouch`. -/
theorem matchesTag_deathtouch_simple_iff (sk : SimpleKeyword) :
    Keyword.deathtouch.matchesTag (.simple sk) = true ↔ sk = .deathtouch := by
  change (SimpleKeyword.deathtouch == sk) = true ↔ sk = .deathtouch
  exact deathtouch_beq_simpleKeyword_iff sk

/-- CR 702.2a: `Keyword.deathtouch` never matches any parameterized keyword tag. -/
theorem matchesTag_deathtouch_param (pt : ParamKeywordTag) :
    Keyword.deathtouch.matchesTag (.param pt) = false := rfl

/-- CR 702.2a: Deathtouch is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_deathtouch_empty :
    KeywordAbility.expand Keyword.deathtouch = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.2a: Layer-3 text-changing effects neither add nor remove deathtouch
from any keyword array. -/
theorem hasDeathtouch_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasDeathtouch ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.deathtouch) =
        (k == Keyword.deathtouch) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.deathtouch) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasDeathtouch
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasDeathtouch ks
  split
  · rfl
  · rw [hasDeathtouch_eq_any_list, hasDeathtouch_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.deathtouch) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.deathtouch) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.2a: Layer-3 text-changing effects preserve the exact number of
deathtouch instances in any keyword array. -/
theorem countSimple_applyTextChanges_deathtouch (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .deathtouch =
      KeywordAbility.countSimple ks .deathtouch := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.deathtouch) =
        (k == Keyword.deathtouch) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.deathtouch) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .deathtouch =
    KeywordAbility.countSimple ks .deathtouch
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.deathtouch) = true then n + 1
          else n) =
        (if (k == Keyword.deathtouch) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.deathtouch) = true then n + 1
          else n) =
        (fun n k => if (k == Keyword.deathtouch) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.2f — Redundancy & Deduplication of Multiple Deathtouch Instances -/

/-- CR 702.2f: Multiple instances of deathtouch on the same object are redundant. -/
theorem deathtouch_not_cumulative : Keyword.deathtouch.isCumulative = false := rfl

/-- `KeywordAbility.hasDeathtouch ks = true` if and only if `Keyword.deathtouch ∈ ks`. -/
theorem hasDeathtouch_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch ks = true ↔ Keyword.deathtouch ∈ ks := by
  rw [hasDeathtouch_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_deathtouch_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.deathtouch, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .deathtouch` if and only if
`KeywordAbility.hasDeathtouch ks = true`. -/
theorem countSimple_deathtouch_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .deathtouch ↔
      KeywordAbility.hasDeathtouch ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasDeathtouch ks with
    | true => rfl
    | false =>
      have hz := countSimple_deathtouch_eq_zero_of_not_hasDeathtouch h
      omega
  · exact countSimple_deathtouch_pos_of_hasDeathtouch

/-- CR 702.2f: Adding `Keyword.deathtouch` to a keyword array that already has deathtouch is a
no-op. -/
theorem add_deathtouch_of_hasDeathtouch {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDeathtouch ks = true) :
    KeywordAbility.add ks Keyword.deathtouch = ks := by
  unfold add
  have hcont : ks.contains Keyword.deathtouch = true := h
  simp [deathtouch_not_cumulative, hcont]

/-- Adding `Keyword.deathtouch` guarantees `hasDeathtouch = true`. -/
theorem add_deathtouch_hasDeathtouch (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (KeywordAbility.add ks Keyword.deathtouch) = true := by
  by_cases h : KeywordAbility.hasDeathtouch ks = true
  · rw [add_deathtouch_of_hasDeathtouch h]; exact h
  · have hfalse : ks.contains Keyword.deathtouch = false := Bool.eq_false_iff.mpr h
    rw [hasDeathtouch_iff_mem]
    unfold add
    simp only [deathtouch_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasDeathtouch = true` iff `ks` already had deathtouch or
`k = Keyword.deathtouch`. -/
theorem add_hasDeathtouch_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDeathtouch (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasDeathtouch ks = true ∨ k = Keyword.deathtouch := by
  rw [hasDeathtouch_iff_mem, hasDeathtouch_iff_mem]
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
      · exact (hasDeathtouch_iff_mem ks).mp hcont

/-- CR 702.2f: Merging two deathtouch instances deduplicates to a single instance. -/
theorem merge_deathtouch_dup :
    KeywordAbility.merge #[Keyword.deathtouch] #[Keyword.deathtouch] =
      #[Keyword.deathtouch] := by
  have hdt : KeywordAbility.hasDeathtouch #[Keyword.deathtouch] = true :=
    (hasDeathtouch_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_deathtouch_of_hasDeathtouch hdt]

/-- CR 702.2f: Merging `#[Keyword.deathtouch]` into an array that already has deathtouch is a
no-op. -/
theorem merge_deathtouch_of_hasDeathtouch {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDeathtouch ks = true) :
    KeywordAbility.merge ks #[Keyword.deathtouch] = ks := by
  unfold merge
  simp [add_deathtouch_of_hasDeathtouch h]

private theorem foldl_add_hasDeathtouch_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (xs.foldl add a) = true ↔
      KeywordAbility.hasDeathtouch a = true ∨ Keyword.deathtouch ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasDeathtouch_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has deathtouch iff either input array has deathtouch. -/
theorem merge_hasDeathtouch_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasDeathtouch a = true ∨ KeywordAbility.hasDeathtouch b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasDeathtouch_iff, Array.mem_toList_iff,
    ← hasDeathtouch_iff_mem]

/-- CR 702.2f: Adding `Keyword.deathtouch` to an array with at most one deathtouch instance
produces exactly one deathtouch instance (never two). -/
theorem countSimple_add_deathtouch_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .deathtouch ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.deathtouch) .deathtouch = 1 := by
  by_cases h : KeywordAbility.hasDeathtouch ks = true
  · rw [add_deathtouch_of_hasDeathtouch h]
    have hpos := countSimple_deathtouch_pos_of_hasDeathtouch h
    omega
  · have hfalse : KeywordAbility.hasDeathtouch ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_deathtouch_eq_zero_of_not_hasDeathtouch hfalse
    have hcont : ks.contains Keyword.deathtouch = false := hfalse
    unfold add
    simp only [deathtouch_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_deathtouch_push, hz]
    have hbeq : (Keyword.deathtouch == Keyword.deathtouch) = true := rfl
    simp [hbeq]

/-- CR 702.2f: Adding any keyword `k` to an array with at most one deathtouch instance preserves
`countSimple ... .deathtouch ≤ 1`. -/
theorem countSimple_add_deathtouch_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .deathtouch ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .deathtouch ≤ 1 := by
  by_cases hk : (k == Keyword.deathtouch) = true
  · have heq : k = Keyword.deathtouch := (keyword_beq_deathtouch_iff k).mp hk
    subst heq
    rw [countSimple_add_deathtouch_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_deathtouch_push]
      have hkF : (k == Keyword.deathtouch) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.2f: Merging any keyword array `b` (even containing repeated deathtouch entries) into
an array `a` with at most one deathtouch instance never exceeds one deathtouch instance. -/
theorem countSimple_merge_deathtouch_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .deathtouch ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .deathtouch ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_deathtouch_le_one a k hle)

private theorem foldl_merge_hasDeathtouch_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (xss.foldl merge acc) = true ↔
      KeywordAbility.hasDeathtouch acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasDeathtouch ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasDeathtouch_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hdt⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hdt⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hdt⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hdt)
      · exact Or.inr ⟨ys, hys, hdt⟩

/-- `KeywordAbility.mergeAll kss` has deathtouch iff some input array in `kss` has deathtouch. -/
theorem mergeAll_hasDeathtouch_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasDeathtouch (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasDeathtouch ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasDeathtouch_iff]
  have hempty : KeywordAbility.hasDeathtouch #[] = false := by
    simp [KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.2f: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.deathtouch` instance, regardless of how many deathtouch entries appear across `kss`. -/
theorem countSimple_mergeAll_deathtouch_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .deathtouch ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .deathtouch ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .deathtouch ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_deathtouch_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.2a / 113.7a: `EventObject.hasDeathtouch o` agrees with
`o.hasSimpleKeyword .deathtouch`. -/
theorem hasDeathtouch_eq_hasSimpleKeyword (o : EventObject) :
    o.hasDeathtouch = o.hasSimpleKeyword .deathtouch := rfl

/-- CR 702.2a / 113.7a: `EventObject.hasSimpleKeyword o .deathtouch` agrees with
`KeywordAbility.hasDeathtouch` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_deathtouch_eq_hasDeathtouch (o : EventObject) :
    o.hasSimpleKeyword .deathtouch = KeywordAbility.hasDeathtouch o.keywords := rfl

/-- CR 702.2a / 113.7a: `EventObject.hasDeathtouch o = true` if and only if
`Keyword.deathtouch ∈ o.keywords`. -/
theorem hasDeathtouch_iff_mem (o : EventObject) :
    o.hasDeathtouch = true ↔ Keyword.deathtouch ∈ o.keywords :=
  KeywordAbility.hasDeathtouch_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Deathtouch Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.2a: Canonical Oracle name of `CounterKind.deathtouch`. -/
theorem deathtouch_oracleName :
    CounterKind.deathtouch.oracleName = "deathtouch" := rfl

/-- CR 122.1b / 702.2a: A deathtouch counter grants `Keyword.deathtouch`. -/
theorem deathtouch_grantedKeyword? :
    CounterKind.deathtouch.grantedKeyword? = some Keyword.deathtouch := rfl

/-- CR 122.1b: Only `CounterKind.deathtouch` grants `Keyword.deathtouch` among all counter
kinds. -/
theorem grantedKeyword?_eq_deathtouch_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.deathtouch ↔ k = .deathtouch := by
  cases k <;> simp [grantedKeyword?, Keyword.deathtouch]

/-- CR 122.1b: `(.deathtouch, Keyword.deathtouch)` is present in
`CounterKind.keywordCounters`. -/
theorem deathtouch_mem_keywordCounters :
    (CounterKind.deathtouch, Keyword.deathtouch) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.deathtouch]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_deathtouch {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasDeathtouch (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.deathtouch ↔ p.1 = .deathtouch) :
    KeywordAbility.hasDeathtouch
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasDeathtouch acc = true ∨
        ((.deathtouch, Keyword.deathtouch) ∈ entries ∧
          0 < o.status.counterCount .deathtouch) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.deathtouch ↔ q.1 = .deathtouch :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.deathtouch ↔ k = .deathtouch :=
      huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasDeathtouch_iff]
      by_cases hk : k = .deathtouch
      · subst hk
        have hkw : kw = Keyword.deathtouch := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasDeathtouch #[Keyword.deathtouch] = true :=
          (KeywordAbility.hasDeathtouch_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.deathtouch_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.deathtouch := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.deathtouch, Keyword.deathtouch) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoDt : KeywordAbility.hasDeathtouch
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hdt
          rw [KeywordAbility.hasDeathtouch_iff_mem] at hdt
          split at hdt
          · exact hkw (Array.eq_of_mem_replicate hdt).symm
          · rw [← Array.mem_toList_iff] at hdt
            simp only [List.mem_singleton] at hdt
            exact hkw hdt.symm
        simp only [hnoDt, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .deathtouch
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .deathtouch) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.deathtouch, Keyword.deathtouch) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.2a: `keywordCounterAbilities o` grants `Keyword.deathtouch` if and only if
`o` has at least one deathtouch counter. -/
theorem keywordCounterAbilities_hasDeathtouch_iff (o : GameObject) :
    KeywordAbility.hasDeathtouch (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .deathtouch := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .deathtouch = 0 :=
      counterBag_count_eq_zero_of_isEmpty_deathtouch hemp .deathtouch
    simp [KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList,
        p.2 = Keyword.deathtouch ↔ p.1 = .deathtouch := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.deathtouch])
    rw [foldl_keywordCounters_hasDeathtouch o CounterKind.keywordCounters.toList #[] huniq]
    have hmem :
        (CounterKind.deathtouch, Keyword.deathtouch) ∈
          CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.deathtouch_mem_keywordCounters
    simp [KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.2f: Regardless of how many deathtouch counters are on `o`,
`keywordCounterAbilities o` contains `1` deathtouch instance when `o` has at least one
deathtouch counter and `0` otherwise. -/
theorem keywordCounterAbilities_deathtouch_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .deathtouch =
      if 0 < o.status.counterCount .deathtouch then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .deathtouch ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .deathtouch ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .deathtouch ≤ 1 by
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
        · exact KeywordAbility.countSimple_merge_deathtouch_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .deathtouch
  · simp only [hpos, ↓reduceIte]
    have hdt : KeywordAbility.hasDeathtouch (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasDeathtouch_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .deathtouch :=
      (KeywordAbility.countSimple_deathtouch_pos_iff _).mpr hdt
    omega
  · simp only [hpos, ↓reduceIte]
    have hdt : KeywordAbility.hasDeathtouch (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr
        (fun h => hpos ((keywordCounterAbilities_hasDeathtouch_iff o).mp h))
    exact countSimple_deathtouch_eq_zero_of_not_hasDeathtouch hdt

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.2a,d,f / 702.178b / 708.2a — Layer 6 -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies `Keyword.deathtouch` as
battlefield-only for off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`).
Printed/copied deathtouch on non-battlefield objects is preserved separately by
`baseKeywordsWithCounters` and `mkLayer6InitState` (CR 702.2d). -/
theorem keywordFunctionsInZone_deathtouch (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.deathtouch = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.2a: Any multiplicity of `Keyword.deathtouch` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_deathtouch_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.deathtouch) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepDeathtouch (src : GameObject) (cmdId? : Option ColorSet)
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

theorem hasDeathtouch_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDeathtouch (a.push k) =
      (KeywordAbility.hasDeathtouch a || (k == Keyword.deathtouch)) := by
  rw [hasDeathtouch_eq_any_list, hasDeathtouch_eq_any_list, Array.toList_push,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepDeathtouch_hasDeathtouch (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasDeathtouch
        (resolveProtStepDeathtouch src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasDeathtouch acc || (k == Keyword.deathtouch)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasDeathtouch
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasDeathtouch a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasDeathtouch_push]
        change (KeywordAbility.hasDeathtouch a || false) = KeywordAbility.hasDeathtouch a
        exact Bool.or_false _
  unfold resolveProtStepDeathtouch
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.deathtouch) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasDeathtouch_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasDeathtouch_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasDeathtouch_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasDeathtouch_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.deathtouch) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasDeathtouch_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasDeathtouch_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
  | _ => exact hasDeathtouch_push acc _

private theorem resolveProtectionKeywords_foldl_hasDeathtouch (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch
        (ks.foldl (resolveProtStepDeathtouch src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasDeathtouch acc || ks.any (· == Keyword.deathtouch)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepDeathtouch_hasDeathtouch, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.deathtouch`. -/
theorem resolveProtectionKeywords_hasDeathtouch (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasDeathtouch (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasDeathtouch ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDeathtouch src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasDeathtouch, hasDeathtouch_eq_any_list ks]
  have hempty : KeywordAbility.hasDeathtouch #[] = false := by
    simp [KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepDeathtouch_countSimple_deathtouch (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
        (resolveProtStepDeathtouch src cmdId? dropUnchosen acc k) .deathtouch =
      KeywordAbility.countSimple acc .deathtouch +
        if (k == Keyword.deathtouch) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .deathtouch =
        KeywordAbility.countSimple a .deathtouch := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_deathtouch_push]
        change KeywordAbility.countSimple a .deathtouch +
          (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepDeathtouch
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.deathtouch) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.deathtouch) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
  | _ => exact countSimple_deathtouch_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_deathtouch (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepDeathtouch src cmdId? dropUnchosen) acc) .deathtouch =
      KeywordAbility.countSimple acc .deathtouch +
        ks.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepDeathtouch_countSimple_deathtouch]
    by_cases hk : (k == Keyword.deathtouch) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDeathtouch_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.deathtouch`. -/
theorem resolveProtectionKeywords_countSimple_deathtouch (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .deathtouch =
      KeywordAbility.countSimple ks .deathtouch := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDeathtouch src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_deathtouch]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.2a,e: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded deathtouch status. -/
theorem baseKeywordsWithCounters_lki_hasDeathtouch (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasDeathtouch (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDeathtouch o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasDeathtouch o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.2a: A face-down masked non-LKI object has no printed deathtouch in
`baseKeywordsWithCounters`; it has deathtouch there iff it has a deathtouch counter. -/
theorem baseKeywordsWithCounters_faceDown_hasDeathtouch_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasDeathtouch (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .deathtouch := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasDeathtouch_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.2a,d: A face-up non-LKI object in ANY zone (`o.zone`
unconstrained) has deathtouch in `baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base
card has deathtouch or it has a deathtouch counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasDeathtouch_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasDeathtouch (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasDeathtouch (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .deathtouch := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasDeathtouch_iff, resolveProtectionKeywords_hasDeathtouch,
    keywordCounterAbilities_hasDeathtouch_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasDeathtouch_applyTextChanges]

/-- CR 113.7a / 702.2a,e: On an LKI snapshot, `Game.hasDeathtouch` evaluates directly to
`KeywordAbility.hasDeathtouch o.printed.keywords`. -/
theorem hasDeathtouch_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasDeathtouch o = KeywordAbility.hasDeathtouch o.printed.keywords := by
  unfold hasDeathtouch hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasDeathtouch o o.printed.keywords false

/-- CR 613.1f / 702.2a: `"loses all abilities"` (`AbilityRemoval.all`) removes deathtouch. -/
theorem applyLayer6Removal_all_hasDeathtouch (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasDeathtouch (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.2a: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
deathtouch unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_deathtouch (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasDeathtouch st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDeathtouch_iff_mem, KeywordAbility.hasDeathtouch_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.2a: `"loses [keywords]"` removes deathtouch when
`Keyword.deathtouch ∈ ks`. -/
theorem applyLayer6Removal_loseDeathtouch_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.deathtouch ∈ ks) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hdt
  rw [KeywordAbility.hasDeathtouch_iff_mem, Array.mem_filter] at hdt
  rcases hdt with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.deathtouch (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.2a: `"loses [keywords]"` leaves deathtouch untouched when
`Keyword.deathtouch ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_deathtouch (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.deathtouch ∉ ks) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasDeathtouch st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDeathtouch_iff_mem, KeywordAbility.hasDeathtouch_iff_mem,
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
        have hsk : sk = .deathtouch := (simpleKeyword_beq_deathtouch_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.2f: Layer-6 ability removals never increase the count of deathtouch
instances. -/
theorem applyLayer6Removal_countSimple_deathtouch_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .deathtouch ≤
      KeywordAbility.countSimple st.kw .deathtouch := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_deathtouch_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_deathtouch_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .deathtouch ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.2a: Any Layer-6 entry whose `addKw` contains deathtouch grants deathtouch
to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasDeathtouch_of_addDeathtouch (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasDeathtouch e.addKw = true) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDeathtouch_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDeathtouch_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDeathtouch_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.2f: Applying any Layer-6 entry preserves the single-instance deathtouch
bound `countSimple ... .deathtouch ≤ 1`. -/
theorem applyLayer6Entry_countSimple_deathtouch_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .deathtouch ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .deathtouch ≤ 1 := by
  have hbase :
      KeywordAbility.countSimple
          (applyLayer6Removal trackKw isOnBf e.rem cur).kw .deathtouch ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_deathtouch_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_deathtouch_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_deathtouch_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_deathtouch_le_one _ _ hbase

/-- CR 613.1f / 702.2a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasDeathtouch`. -/
theorem evalLayer6Fast_hasDeathtouch_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasDeathtouch (g.evalLayer6Fast o).kw =
      KeywordAbility.hasDeathtouch (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasDeathtouch (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed deathtouch. -/
theorem mkLayer6InitState_masked_hasDeathtouch (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDeathtouch
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple]

/-- CR 613.1a,c,f / 702.2a,d: For any unmasked, unstripped object in ANY zone (`o.zone`
unconstrained), `mkLayer6InitState` preserves `KeywordAbility.hasDeathtouch bc.keywords` when
tracking keywords (`trackKw = true`), regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasDeathtouch (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDeathtouch
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasDeathtouch bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasDeathtouch]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasDeathtouch_applyTextChanges]

/-- CR 613.1f / 702.2f: `mkLayer6InitState` produces at most as many deathtouch instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_deathtouch_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .deathtouch ≤
      KeywordAbility.countSimple bc.keywords .deathtouch := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_deathtouch]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_deathtouch]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.2f: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of deathtouch instances. -/
theorem finalizeLayer6State_countSimple_deathtouch_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .deathtouch ≤
      KeywordAbility.countSimple st.kw .deathtouch := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_deathtouch_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_deathtouch_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_deathtouch_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.2f: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .deathtouch ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_deathtouch_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .deathtouch ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .deathtouch ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_deathtouch_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.2f: `runLayer6Entries` preserves `countSimple ... .deathtouch ≤ 1` whenever
`initState` has at most one deathtouch instance and `finalize` does not increase deathtouch
count. -/
theorem runLayer6Entries_countSimple_deathtouch_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .deathtouch ≤
      KeywordAbility.countSimple s.kw .deathtouch)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .deathtouch ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .deathtouch ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_deathtouch_le_one mode trackKw isOnBf _
            initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_deathtouch_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.2f: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
deathtouch instance on any object whose base card (or LKI snapshot) has at most one printed
deathtouch instance (`hle`), regardless of deathtouch counters, Auras, Equipment, static
abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_deathtouch_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .deathtouch ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .deathtouch ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_deathtouch]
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
      apply runLayer6Entries_countSimple_deathtouch_le_one
      · intro s
        exact finalizeLayer6State_countSimple_deathtouch_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_deathtouch_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.2f / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.deathtouch`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed deathtouch
instance (`hle`). -/
theorem evalLayer6Fast_deathtouch_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .deathtouch ≤ 1 :=
  evalLayer6Aux_countSimple_deathtouch_le_one g false .full 2 o hle

/-- CR 702.2f / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.deathtouch`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed deathtouch
instance (`hle`). -/
theorem evalLayer6_deathtouch_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .deathtouch ≤ 1 :=
  evalLayer6Aux_countSimple_deathtouch_le_one g true .full 2 o hle

/-- CR 702.2f / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.deathtouch`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed deathtouch
instance (`hle`). -/
theorem currentKeywords_deathtouch_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .deathtouch ≤ 1 :=
  evalLayer6Aux_countSimple_deathtouch_le_one g false .keywords 2 o hle

/-- CR 702.2f / 613.1f: Exact deathtouch-instance count in `Game.currentKeywords g o` (`1` if
`g.hasDeathtouch o = true` and `0` if `g.hasDeathtouch o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed deathtouch instance (`hle`). -/
theorem currentKeywords_deathtouch_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .deathtouch =
      if g.hasDeathtouch o then 1 else 0 := by
  have hbound := currentKeywords_deathtouch_count_le_one g o hle
  cases hdt : g.hasDeathtouch o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .deathtouch :=
      (KeywordAbility.countSimple_deathtouch_pos_iff _).mpr hdt
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_deathtouch_eq_zero_of_not_hasDeathtouch hdt

end Game
end Mtg.Engine
