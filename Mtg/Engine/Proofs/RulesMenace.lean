import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.111 Menace Rule Proofs (`Mtg.Engine.Proofs.RulesMenace`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.111 (Menace)** and its interactions with CR 101.2, CR 113.6,
CR 113.7a, CR 122.1b, CR 305.7, CR 509.1b, CR 612.2 / 613.1c, CR 613.1f,
CR 701.60c, and CR 708.2a:

- **CR 702.111a** (evasion ability, AST / canonical name / `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?` / tag matching / direct empty
  `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance / `EventObject.hasSimpleKeyword ... .menace` LKI consistency)
- **CR 702.111c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .menace ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_menace_count_le_one` / `currentKeywords_menace_count`
  whenever the base card or LKI snapshot has at most one printed menace
  instance)
- **CR 122.1b** (menace keyword counters: `CounterKind.menace.grantedKeyword?`,
  `CounterKind.grantedKeyword?_eq_menace_iff`,
  `CounterKind.menace_mem_keywordCounters`,
  `keywordCounterAbilities_hasMenace_iff`, and single-instance deduplication
  across arbitrary positive menace-counter counts in
  `keywordCounterAbilities_menace_count`)
- **CR 113.6 / 113.7a / 305.7 / 613.1f / 701.60c / 708.2a** (battlefield-only
  zone scope, `resolveProtectionKeywords` and `baseKeywordsWithCounters`
  characterizations for LKI snapshots, face-down permanents, and face-up
  permanents, `hasMenace_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` [including CR 701.60c suspected
  menace grants] / `finalizeLayer6State` / `evalLayer6Loop` /
  `runLayer6Entries` / `evalLayer6Aux` menace semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.111b & CR 509.1b** (collective blocker-count evasion in
  `Game.minBlockersRequired`, `Game.maxBlockersAllowed`, and
  `Game.legalBlockerCount`: whenever `g.hasMenace o = true`,
  `2 ≤ g.minBlockersRequired o`; a single blocker is rejected
  (`g.legalBlockerCount attacker 1 = false`); leaving the attacker unblocked
  always satisfies `Game.legalBlockerCount` (`g.legalBlockerCount attacker 0 = true`);
  any legal blocker count satisfies `n = 0 ∨ 2 ≤ n` (and any positive legal
  count satisfies `2 ≤ n`); static `.combat (.minBlockers ...)` and
  `.combat (.maxBlockers ...)` rules compose with menace; and combining menace
  with a `≤ 1` maximum-blocker cap leaves `n = 0` as the unique count accepted
  by `Game.legalBlockerCount`). Note that menace is a collective blocker-count
  restriction enforced via `minBlockersRequired` / `legalBlockerCount` rather
  than pairwise `Game.canBlock`.
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ObjectId` & Array Helpers for `Keyword.menace` -/

private theorem simpleKeyword_beq_menace_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.menace) = true ↔ sk = .menace := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem menace_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.menace == sk) = true ↔ sk = .menace := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_menace_iff (k : KeywordAbility) :
    (k == Keyword.menace) = true ↔ k = Keyword.menace := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.menace) = true ↔
      KeywordAbility.simple sk = .simple .menace
    rw [simpleKeyword_beq_menace_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem menace_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.menace == k) = true ↔ k = Keyword.menace := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.menace == sk) = true ↔
      KeywordAbility.simple sk = .simple .menace
    rw [menace_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_menace_symm (k : KeywordAbility) :
    (Keyword.menace == k) = (k == Keyword.menace) :=
  Bool.eq_iff_iff.mpr ((menace_beq_keyword_iff k).trans (keyword_beq_menace_iff k).symm)

private theorem objectId_beq_self_menace (id : ObjectId) : (id == id) = true := by
  cases id with
  | mk n => exact Nat.beq_refl n

private theorem list_countMenace_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.menace then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.menace then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.menace) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_menace_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .menace =
      KeywordAbility.countSimple ks .menace +
        if (k == Keyword.menace) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.menace) = true
  · simp [Keyword.menace] at hk ⊢
    simp [hk]
  · simp [Keyword.menace] at hk ⊢
    simp [hk]

private theorem hasMenace_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasMenace ks = ks.toList.any (· == Keyword.menace) := by
  unfold KeywordAbility.hasMenace KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.menace == x) =
      (fun x : KeywordAbility => x == Keyword.menace) := by
    funext x
    exact keyword_beq_menace_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countMenace_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.menace) = false) :
    xs.foldl (fun n k => if k == Keyword.menace then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_menace_eq_zero_of_not_hasMenace {ks : Array KeywordAbility}
    (h : KeywordAbility.hasMenace ks = false) :
    KeywordAbility.countSimple ks .menace = 0 := by
  rw [hasMenace_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countMenace_eq_zero_of_any_false h

private theorem list_countMenace_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.menace) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.menace then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.menace) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countMenace_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.menace) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_menace_pos_of_hasMenace {ks : Array KeywordAbility}
    (h : KeywordAbility.hasMenace ks = true) :
    0 < KeywordAbility.countSimple ks .menace := by
  rw [hasMenace_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countMenace_pos_of_any_true h

private theorem list_filter_countMenace_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.menace then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.menace then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.menace) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countMenace_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.menace) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countMenace_foldl (rest.filter p) 1, list_countMenace_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_menace_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .menace ≤
      KeywordAbility.countSimple ks .menace := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countMenace_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_menace (s : String)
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

/-! ### 1. CR 702.111a — Evasion Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.111a: Canonical Oracle text name of `SimpleKeyword.menace`. -/
theorem menace_oracleName : SimpleKeyword.menace.oracleName = "menace" := rfl

/-- CR 702.111a: `SimpleKeyword.menace` belongs to `SimpleKeyword.all`. -/
theorem menace_mem_all : SimpleKeyword.menace ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.111a: `SimpleKeyword.ofName?` parses `"menace"` to `some .menace`. -/
theorem menace_ofName? : SimpleKeyword.ofName? "menace" = some .menace := by
  unfold SimpleKeyword.ofName?
  have htr : "menace".trimAscii.copy = "menace" :=
    trimAscii_copy_eq_self_of_no_ws_menace "menace" (by decide)
  have hlow : "menace".map Char.toLower = "menace" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.111a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Menace"` to
`some .menace`. -/
theorem menace_ofName?_title : SimpleKeyword.ofName? "Menace" = some .menace := by
  unfold SimpleKeyword.ofName?
  have htr : "Menace".trimAscii.copy = "Menace" :=
    trimAscii_copy_eq_self_of_no_ws_menace "Menace" (by decide)
  have hlow : "Menace".map Char.toLower = "menace" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.111c: Multiple instances of menace on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem menace_not_cumulative : SimpleKeyword.menace.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.111a: Layer-3 text-changing effects leave `Keyword.menace`
unchanged. -/
theorem applyTextChanges_menace (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.menace = Keyword.menace := by
  change (if tcs.isEmpty then Keyword.menace else _) = Keyword.menace
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.111a: `KeywordAbility.ofSimpleName?` parses `"menace"` to `some Keyword.menace`. -/
theorem ofSimpleName?_menace : KeywordAbility.ofSimpleName? "menace" = some Keyword.menace := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "menace".trimAscii.copy = "menace" :=
    trimAscii_copy_eq_self_of_no_ws_menace "menace" (by decide)
  have hlow : "menace".map Char.toLower = "menace" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.menace_ofName?]
  rfl

/-- CR 702.111a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Menace"` to
`some Keyword.menace`. -/
theorem ofSimpleName?_menace_title :
    KeywordAbility.ofSimpleName? "Menace" = some Keyword.menace := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Menace".trimAscii.copy = "Menace" :=
    trimAscii_copy_eq_self_of_no_ws_menace "Menace" (by decide)
  have hlow : "Menace".map Char.toLower = "menace" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.menace_ofName?]
  rfl

/-- CR 702.111a: `Keyword.menace` matches the simple keyword tag `.simple sk` if and only if
`sk = .menace`. -/
theorem matchesTag_menace_simple_iff (sk : SimpleKeyword) :
    Keyword.menace.matchesTag (.simple sk) = true ↔ sk = .menace := by
  change (SimpleKeyword.menace == sk) = true ↔ sk = .menace
  exact menace_beq_simpleKeyword_iff sk

/-- CR 702.111a: `Keyword.menace` never matches any parameterized keyword tag. -/
theorem matchesTag_menace_param (pt : ParamKeywordTag) :
    Keyword.menace.matchesTag (.param pt) = false := rfl

/-- CR 702.111a: Menace is a direct evasion ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_menace_empty :
    KeywordAbility.expand Keyword.menace = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.111a: Layer-3 text-changing effects neither add nor remove menace
from any keyword array. -/
theorem hasMenace_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasMenace (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasMenace ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.menace) = (k == Keyword.menace) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.menace) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasMenace
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasMenace ks
  split
  · rfl
  · rw [hasMenace_eq_any_list, hasMenace_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.menace) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.menace) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.111a: Layer-3 text-changing effects preserve the exact number of
menace instances in any keyword array. -/
theorem countSimple_applyTextChanges_menace (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .menace =
      KeywordAbility.countSimple ks .menace := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.menace) = (k == Keyword.menace) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.menace) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .menace =
    KeywordAbility.countSimple ks .menace
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.menace) = true then n + 1 else n) =
        (if (k == Keyword.menace) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.menace) = true then n + 1 else n) =
        (fun n k => if (k == Keyword.menace) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.111c — Redundancy & Deduplication of Multiple Menace Instances -/

/-- CR 702.111c: Multiple instances of menace on the same creature are redundant. -/
theorem menace_not_cumulative : Keyword.menace.isCumulative = false := rfl

/-- `KeywordAbility.hasMenace ks = true` if and only if `Keyword.menace ∈ ks`. -/
theorem hasMenace_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasMenace ks = true ↔ Keyword.menace ∈ ks := by
  rw [hasMenace_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_menace_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.menace, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .menace` if and only if `KeywordAbility.hasMenace ks = true`. -/
theorem countSimple_menace_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .menace ↔ KeywordAbility.hasMenace ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasMenace ks with
    | true => rfl
    | false =>
      have hz := countSimple_menace_eq_zero_of_not_hasMenace h
      omega
  · exact countSimple_menace_pos_of_hasMenace

/-- CR 702.111c: Adding `Keyword.menace` to a keyword array that already has menace is a no-op. -/
theorem add_menace_of_hasMenace {ks : Array KeywordAbility}
    (h : KeywordAbility.hasMenace ks = true) :
    KeywordAbility.add ks Keyword.menace = ks := by
  unfold add
  have hcont : ks.contains Keyword.menace = true := h
  simp [menace_not_cumulative, hcont]

/-- Adding `Keyword.menace` guarantees `hasMenace = true`. -/
theorem add_menace_hasMenace (ks : Array KeywordAbility) :
    KeywordAbility.hasMenace (KeywordAbility.add ks Keyword.menace) = true := by
  by_cases h : KeywordAbility.hasMenace ks = true
  · rw [add_menace_of_hasMenace h]; exact h
  · have hfalse : ks.contains Keyword.menace = false := Bool.eq_false_iff.mpr h
    rw [hasMenace_iff_mem]
    unfold add
    simp only [menace_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasMenace = true` iff `ks` already had menace or
`k = Keyword.menace`. -/
theorem add_hasMenace_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasMenace (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasMenace ks = true ∨ k = Keyword.menace := by
  rw [hasMenace_iff_mem, hasMenace_iff_mem]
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
      · exact (hasMenace_iff_mem ks).mp hcont

/-- CR 702.111c: Merging two menace instances deduplicates to a single instance. -/
theorem merge_menace_dup :
    KeywordAbility.merge #[Keyword.menace] #[Keyword.menace] = #[Keyword.menace] := by
  have hmen : KeywordAbility.hasMenace #[Keyword.menace] = true :=
    (hasMenace_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_menace_of_hasMenace hmen]

/-- CR 702.111c: Merging `#[Keyword.menace]` into an array that already has menace is a no-op. -/
theorem merge_menace_of_hasMenace {ks : Array KeywordAbility}
    (h : KeywordAbility.hasMenace ks = true) :
    KeywordAbility.merge ks #[Keyword.menace] = ks := by
  unfold merge
  simp [add_menace_of_hasMenace h]

private theorem foldl_add_hasMenace_iff (xs : List KeywordAbility) (a : Array KeywordAbility) :
    KeywordAbility.hasMenace (xs.foldl add a) = true ↔
      KeywordAbility.hasMenace a = true ∨ Keyword.menace ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasMenace_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has menace iff either input array has menace. -/
theorem merge_hasMenace_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasMenace (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasMenace a = true ∨ KeywordAbility.hasMenace b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasMenace_iff, Array.mem_toList_iff, ← hasMenace_iff_mem]

/-- CR 702.111c: Adding `Keyword.menace` to an array with at most one menace instance produces
exactly one menace instance (never two). -/
theorem countSimple_add_menace_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .menace ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.menace) .menace = 1 := by
  by_cases h : KeywordAbility.hasMenace ks = true
  · rw [add_menace_of_hasMenace h]
    have hpos := countSimple_menace_pos_of_hasMenace h
    omega
  · have hfalse : KeywordAbility.hasMenace ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_menace_eq_zero_of_not_hasMenace hfalse
    have hcont : ks.contains Keyword.menace = false := hfalse
    unfold add
    simp only [menace_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_menace_push, hz]
    have hbeq : (Keyword.menace == Keyword.menace) = true := rfl
    simp [hbeq]

/-- CR 702.111c: Adding any keyword `k` to an array with at most one menace instance preserves
`countSimple ... .menace ≤ 1`. -/
theorem countSimple_add_menace_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .menace ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .menace ≤ 1 := by
  by_cases hk : (k == Keyword.menace) = true
  · have heq : k = Keyword.menace := (keyword_beq_menace_iff k).mp hk
    subst heq
    rw [countSimple_add_menace_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_menace_push]
      have hkF : (k == Keyword.menace) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.111c: Merging any keyword array `b` (even containing repeated menace entries) into an
array `a` with at most one menace instance never exceeds one menace instance. -/
theorem countSimple_merge_menace_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .menace ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .menace ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_menace_le_one a k hle)

private theorem foldl_merge_hasMenace_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasMenace (xss.foldl merge acc) = true ↔
      KeywordAbility.hasMenace acc = true ∨ ∃ ks ∈ xss, KeywordAbility.hasMenace ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasMenace_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hmen⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hmen⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hmen⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hmen)
      · exact Or.inr ⟨ys, hys, hmen⟩

/-- `KeywordAbility.mergeAll kss` has menace iff some input array in `kss` has menace. -/
theorem mergeAll_hasMenace_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasMenace (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasMenace ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasMenace_iff]
  have hempty : KeywordAbility.hasMenace #[] = false := by
    simp [KeywordAbility.hasMenace, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.111c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.menace` instance, regardless of how many menace entries appear across `kss`. -/
theorem countSimple_mergeAll_menace_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .menace ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .menace ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .menace ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_menace_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.111a / 113.7a: `EventObject.hasSimpleKeyword o .menace` agrees with
`KeywordAbility.hasMenace` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_menace_eq_hasMenace (o : EventObject) :
    o.hasSimpleKeyword .menace = KeywordAbility.hasMenace o.keywords := rfl

/-- CR 702.111a / 113.7a: `EventObject.hasSimpleKeyword o .menace = true` if and only if
`Keyword.menace ∈ o.keywords`. -/
theorem hasSimpleKeyword_menace_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .menace = true ↔ Keyword.menace ∈ o.keywords :=
  KeywordAbility.hasMenace_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Menace Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.111a: A menace counter grants `Keyword.menace`. -/
theorem menace_grantedKeyword? :
    CounterKind.menace.grantedKeyword? = some Keyword.menace := rfl

/-- CR 122.1b: Only `CounterKind.menace` grants `Keyword.menace` among all counter kinds. -/
theorem grantedKeyword?_eq_menace_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.menace ↔ k = .menace := by
  cases k <;> simp [grantedKeyword?, Keyword.menace]

/-- CR 122.1b: `(.menace, Keyword.menace)` is present in `CounterKind.keywordCounters`. -/
theorem menace_mem_keywordCounters :
    (CounterKind.menace, Keyword.menace) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?, Keyword.menace]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_menace {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasMenace (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.menace ↔ p.1 = .menace) :
    KeywordAbility.hasMenace
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasMenace acc = true ∨
        ((.menace, Keyword.menace) ∈ entries ∧ 0 < o.status.counterCount .menace) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.menace ↔ q.1 = .menace :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.menace ↔ k = .menace := huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasMenace_iff]
      by_cases hk : k = .menace
      · subst hk
        have hkw : kw = Keyword.menace := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasMenace #[Keyword.menace] = true :=
          (KeywordAbility.hasMenace_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.menace_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.menace := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.menace, Keyword.menace) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoMen : KeywordAbility.hasMenace
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hmen
          rw [KeywordAbility.hasMenace_iff_mem] at hmen
          split at hmen
          · exact hkw (Array.eq_of_mem_replicate hmen).symm
          · rw [← Array.mem_toList_iff] at hmen
            simp only [List.mem_singleton] at hmen
            exact hkw hmen.symm
        simp only [hnoMen, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .menace
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .menace) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.menace, Keyword.menace) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.111a: `keywordCounterAbilities o` grants `Keyword.menace` if and only if
`o` has at least one menace counter. -/
theorem keywordCounterAbilities_hasMenace_iff (o : GameObject) :
    KeywordAbility.hasMenace (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .menace := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .menace = 0 :=
      counterBag_count_eq_zero_of_isEmpty_menace hemp .menace
    simp [KeywordAbility.hasMenace, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 = Keyword.menace ↔ p.1 = .menace := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.menace])
    rw [foldl_keywordCounters_hasMenace o CounterKind.keywordCounters.toList #[] huniq]
    have hmem : (CounterKind.menace, Keyword.menace) ∈ CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.menace_mem_keywordCounters
    simp [KeywordAbility.hasMenace, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.111c: Regardless of how many menace counters are on `o`,
`keywordCounterAbilities o` contains `1` menace instance when `o` has at least one menace
counter and `0` otherwise. -/
theorem keywordCounterAbilities_menace_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .menace =
      if 0 < o.status.counterCount .menace then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .menace ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .menace ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .menace ≤ 1 by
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
        · exact KeywordAbility.countSimple_merge_menace_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .menace
  · simp only [hpos, ↓reduceIte]
    have hmen : KeywordAbility.hasMenace (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasMenace_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .menace :=
      (KeywordAbility.countSimple_menace_pos_iff _).mpr hmen
    omega
  · simp only [hpos, ↓reduceIte]
    have hmen : KeywordAbility.hasMenace (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr (fun h => hpos ((keywordCounterAbilities_hasMenace_iff o).mp h))
    exact countSimple_menace_eq_zero_of_not_hasMenace hmen

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 701.60c Suspected, CR 708.2a & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.111a: Menace functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_menace (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.menace = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.111a: Any multiplicity of `Keyword.menace` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_menace_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.menace) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepMenace (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem hasMenace_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasMenace (a.push k) =
      (KeywordAbility.hasMenace a || (k == Keyword.menace)) := by
  rw [hasMenace_eq_any_list, hasMenace_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepMenace_hasMenace (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasMenace (resolveProtStepMenace src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasMenace acc || (k == Keyword.menace)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasMenace
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasMenace a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasMenace_push]
        change (KeywordAbility.hasMenace a || false) = KeywordAbility.hasMenace a
        exact Bool.or_false _
  unfold resolveProtStepMenace
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.menace) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasMenace_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasMenace_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasMenace_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasMenace_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.menace) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasMenace_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasMenace_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasMenace_push]; exact Bool.or_false _
  | _ => exact hasMenace_push acc _

private theorem resolveProtectionKeywords_foldl_hasMenace (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasMenace (ks.foldl (resolveProtStepMenace src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasMenace acc || ks.any (· == Keyword.menace)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepMenace_hasMenace, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.menace`. -/
theorem resolveProtectionKeywords_hasMenace (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasMenace (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasMenace ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepMenace src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasMenace, hasMenace_eq_any_list ks]
  have hempty : KeywordAbility.hasMenace #[] = false := by
    simp [KeywordAbility.hasMenace, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepMenace_countSimple_menace (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (resolveProtStepMenace src cmdId? dropUnchosen acc k) .menace =
      KeywordAbility.countSimple acc .menace +
        if (k == Keyword.menace) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) .menace =
        KeywordAbility.countSimple a .menace := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_menace_push]
        change KeywordAbility.countSimple a .menace + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepMenace
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.menace) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_menace_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_menace_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_menace_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_menace_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.menace) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_menace_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_menace_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_menace_push]; exact Nat.add_zero _
  | _ => exact countSimple_menace_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_menace (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepMenace src cmdId? dropUnchosen) acc) .menace =
      KeywordAbility.countSimple acc .menace +
        ks.foldl (fun n k => if k == Keyword.menace then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepMenace_countSimple_menace]
    by_cases hk : (k == Keyword.menace) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countMenace_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.menace`. -/
theorem resolveProtectionKeywords_countSimple_menace (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .menace =
      KeywordAbility.countSimple ks .menace := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepMenace src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_menace]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.111a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded menace status. -/
theorem baseKeywordsWithCounters_lki_hasMenace (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasMenace (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasMenace o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasMenace o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.111a: A face-down masked non-LKI object has no printed menace in
`baseKeywordsWithCounters`; it has menace there iff it has a menace counter. -/
theorem baseKeywordsWithCounters_faceDown_hasMenace_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasMenace (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .menace := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasMenace_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.111a: A face-up non-LKI object has menace in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has menace or it has a
menace counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasMenace_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasMenace (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasMenace (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .menace := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasMenace_iff, resolveProtectionKeywords_hasMenace,
    keywordCounterAbilities_hasMenace_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.hasMenace_applyTextChanges]

/-- CR 113.7a / 702.111a: On an LKI snapshot, `Game.hasMenace` evaluates directly to
`KeywordAbility.hasMenace o.printed.keywords`. -/
theorem hasMenace_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasMenace o = KeywordAbility.hasMenace o.printed.keywords := by
  unfold hasMenace hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasMenace o o.printed.keywords false

/-- CR 613.1f / 702.111a: `"loses all abilities"` (`AbilityRemoval.all`) removes menace. -/
theorem applyLayer6Removal_all_hasMenace (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasMenace (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasMenace, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.111a: `"loses indestructible"` leaves menace untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasMenace (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasMenace (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasMenace st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasMenace_iff_mem, KeywordAbility.hasMenace_iff_mem, Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.111a: `"loses [keywords]"` removes menace when `Keyword.menace ∈ ks`. -/
theorem applyLayer6Removal_loseMenace_hasMenace (isOnBf : Bool) (ks : Array KeywordAbility)
    (st : Layer6State) (hmem : Keyword.menace ∈ ks) :
    KeywordAbility.hasMenace (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hmen
  rw [KeywordAbility.hasMenace_iff_mem, Array.mem_filter] at hmen
  rcases hmen with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.menace (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.111a: `"loses [keywords]"` leaves menace untouched when
`Keyword.menace ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_menace (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.menace ∉ ks) :
    KeywordAbility.hasMenace (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasMenace st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasMenace_iff_mem, KeywordAbility.hasMenace_iff_mem, Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk =>
        have hsk : sk = .menace := (simpleKeyword_beq_menace_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.111c: Layer-6 ability removals never increase the count of menace instances. -/
theorem applyLayer6Removal_countSimple_menace_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .menace ≤
      KeywordAbility.countSimple st.kw .menace := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_menace_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_menace_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .menace ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.111a: Any Layer-6 entry whose `addKw` contains menace grants menace to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasMenace_of_addMenace (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasMenace e.addKw = true) :
    KeywordAbility.hasMenace (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasMenace_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasMenace_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasMenace_iff _ _).mpr (Or.inr hadd)

/-- CR 701.60c / 613.1f / 702.111a: Applying the Layer-6 suspected-designation entry
(`addKw := #[Keyword.menace]`, `addStaticsRaw := ...`) grants menace in `.keywords`, `.statics`,
and `.full` modes when `trackKw = true` (subject to any later-timestamp Layer-6 ability removal
or `cantHaveKeywords` filter in `evalLayer6Aux`). -/
theorem applyLayer6Entry_suspected_hasMenace (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (idx : Nat) (oid : ObjectId) (addStaticsRaw : Array StaticAbility) :
    KeywordAbility.hasMenace
      (applyLayer6Entry mode true isOnBf tsOf cur {
        idx := idx
        scope := .objects #[oid]
        addKw := #[Keyword.menace]
        addStaticsRaw := addStaticsRaw
      }).kw = true := by
  apply applyLayer6Entry_hasMenace_of_addMenace
  exact (KeywordAbility.hasMenace_iff_mem _).mpr (by simp)

/-- CR 613.1f / 702.111c: Applying any Layer-6 entry preserves the single-instance menace bound
`countSimple ... .menace ≤ 1`. -/
theorem applyLayer6Entry_countSimple_menace_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .menace ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .menace ≤
      1 := by
  have hbase : KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf e.rem cur).kw .menace ≤
      1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_menace_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_menace_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_menace_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_menace_le_one _ _ hbase

/-- CR 613.1f / 702.111a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasMenace`. -/
theorem evalLayer6Fast_hasMenace_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasMenace (g.evalLayer6Fast o).kw =
      KeywordAbility.hasMenace (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasMenace (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed menace. -/
theorem mkLayer6InitState_masked_hasMenace (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasMenace
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasMenace, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.111c: `mkLayer6InitState` produces at most as many menace instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_menace_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .menace ≤
      KeywordAbility.countSimple bc.keywords .menace := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_menace]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_menace]
        exact Nat.le_refl _

/-- CR 613.1f / 101.2 / 702.111c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of menace instances. -/
theorem finalizeLayer6State_countSimple_menace_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw .menace ≤
      KeywordAbility.countSimple st.kw .menace := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_menace_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_menace_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_menace_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.111c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .menace ≤ 1` across arbitrary numbers of grants, counters,
suspected entries, and removals. -/
theorem evalLayer6Loop_countSimple_menace_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .menace ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .menace ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_menace_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.111c: `runLayer6Entries` preserves `countSimple ... .menace ≤ 1` whenever
`initState` has at most one menace instance and `finalize` does not increase menace count. -/
theorem runLayer6Entries_countSimple_menace_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .menace ≤
      KeywordAbility.countSimple s.kw .menace)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .menace ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .menace ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_menace_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_menace_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.111c / 701.60c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most
one menace instance on any object whose base card (or LKI snapshot) has at most one printed
menace instance (`hle`), regardless of menace counters, suspected designation, Auras, Equipment,
static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_menace_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .menace ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .menace ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .menace ≤
        1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_menace]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc : (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
          g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_menace_le_one
      · intro s
        exact finalizeLayer6State_countSimple_menace_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_menace_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.111c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.menace`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed menace instance
(`hle`). -/
theorem evalLayer6Fast_menace_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .menace ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .menace ≤ 1 :=
  evalLayer6Aux_countSimple_menace_le_one g false .full 2 o hle

/-- CR 702.111c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.menace` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed menace instance (`hle`). -/
theorem evalLayer6_menace_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .menace ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .menace ≤ 1 :=
  evalLayer6Aux_countSimple_menace_le_one g true .full 2 o hle

/-- CR 702.111c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.menace`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed menace instance
(`hle`). -/
theorem currentKeywords_menace_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .menace ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .menace ≤ 1 :=
  evalLayer6Aux_countSimple_menace_le_one g false .keywords 2 o hle

/-- CR 702.111c / 613.1f: Exact menace-instance count in `Game.currentKeywords g o` (`1` if
`g.hasMenace o = true` and `0` if `g.hasMenace o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed menace instance (`hle`). -/
theorem currentKeywords_menace_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .menace ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .menace =
      if g.hasMenace o then 1 else 0 := by
  have hbound := currentKeywords_menace_count_le_one g o hle
  cases hmen : g.hasMenace o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .menace :=
      (KeywordAbility.countSimple_menace_pos_iff _).mpr hmen
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_menace_eq_zero_of_not_hasMenace hmen

/-! ### 5. CR 702.111b & CR 509.1b — Blocker-Count Evasion (`minBlockersRequired` / `legalBlockerCount`) -/

private theorem foldl_nat_ge_init {α : Type} (f : Nat → α → Nat)
    (hinc : ∀ a x, a ≤ f a x) (xs : List α) (init : Nat) :
    init ≤ xs.foldl f init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl init
  | cons x rest ih =>
    exact Nat.le_trans (hinc init x) (ih (f init x))

private theorem foldl_nat_mono {α : Type} (f : Nat → α → Nat)
    (hmono : ∀ a b x, a ≤ b → f a x ≤ f b x) (xs : List α) {a b : Nat} (hab : a ≤ b) :
    xs.foldl f a ≤ xs.foldl f b := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons x rest ih => exact ih (hmono a b x hab)

private theorem foldl_nat_ge_of_mem {α : Type} (f : Nat → α → Nat)
    (hinc : ∀ a x, a ≤ f a x) (hmono : ∀ a b x, a ≤ b → f a x ≤ f b x)
    (xs : List α) (init : Nat) {x : α} (hx : x ∈ xs) :
    f 0 x ≤ xs.foldl f init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hx with
    | inl hxy =>
      subst hxy
      exact Nat.le_trans (hmono 0 init x (Nat.zero_le init)) (foldl_nat_ge_init f hinc rest (f init x))
    | inr hmem =>
      exact ih (f init y) hmem

private def optNatLe (a b : Option Nat) : Prop :=
  match a, b with
  | none, none => True
  | some _, none => True
  | none, some _ => False
  | some x, some y => x ≤ y

private theorem optNatLe_refl (a : Option Nat) : optNatLe a a := by
  cases a <;> simp [optNatLe]

private theorem optNatLe_trans {a b c : Option Nat}
    (hab : optNatLe a b) (hbc : optNatLe b c) : optNatLe a c := by
  cases a <;> cases b <;> cases c <;> simp [optNatLe] at hab hbc ⊢
  omega

private theorem optNatLe_min_left (a : Option Nat) (n : Nat) :
    optNatLe (some (match a with | some m => min m n | none => n)) a := by
  cases a with
  | none => trivial
  | some m => exact Nat.min_le_left m n

private theorem optNatLe_min_mono (a b : Option Nat) (n : Nat) :
    optNatLe a b →
    optNatLe (some (match a with | some m => min m n | none => n))
      (some (match b with | some m => min m n | none => n)) := by
  intro hab
  cases a <;> cases b <;> simp [optNatLe] at hab ⊢
  · exact Nat.min_le_right _ _
  · omega

private theorem foldl_optNat_le_init {α : Type} (f : Option Nat → α → Option Nat)
    (hdec : ∀ a x, optNatLe (f a x) a) (xs : List α) (init : Option Nat) :
    optNatLe (xs.foldl f init) init := by
  induction xs generalizing init with
  | nil => exact optNatLe_refl init
  | cons x rest ih =>
    exact optNatLe_trans (ih (f init x)) (hdec init x)

private theorem foldl_optNat_mono {α : Type} (f : Option Nat → α → Option Nat)
    (hmono : ∀ a b x, optNatLe a b → optNatLe (f a x) (f b x))
    (xs : List α) {a b : Option Nat} (hab : optNatLe a b) :
    optNatLe (xs.foldl f a) (xs.foldl f b) := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons x rest ih => exact ih (hmono a b x hab)

private theorem foldl_optNat_le_of_mem {α : Type} (f : Option Nat → α → Option Nat)
    (hdec : ∀ a x, optNatLe (f a x) a)
    (hmono : ∀ a b x, optNatLe a b → optNatLe (f a x) (f b x))
    (xs : List α) (init : Option Nat) {x : α} (hx : x ∈ xs) :
    optNatLe (xs.foldl f init) (f none x) := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hx with
    | inl hxy =>
      subst hxy
      have htop : optNatLe init none := by cases init <;> trivial
      exact optNatLe_trans (foldl_optNat_le_init f hdec rest (f init x)) (hmono init none x htop)
    | inr hmem =>
      exact ih (f init y) hmem

/-- CR 702.111b / 509.1b: Whenever `g.hasMenace o = true`, `Game.minBlockersRequired g o ≥ 2`. -/
theorem minBlockersRequired_ge_two_of_menace (g : Game) (o : GameObject)
    (hmen : g.hasMenace o = true) :
    2 ≤ g.minBlockersRequired o := by
  unfold minBlockersRequired
  simp only [hmen, ↓reduceIte]
  exact Nat.le_max_right _ 2

/-- CR 702.111b / 509.1b: When the battlefield is empty, no static `.combat (.minBlockers ...)`
rules apply, so `Game.minBlockersRequired g o` is `2` if `o` has menace and `0` otherwise. -/
theorem minBlockersRequired_of_empty_battlefield (g : Game) (o : GameObject)
    (hemp : g.battlefield.isEmpty = true) :
    g.minBlockersRequired o = if g.hasMenace o then 2 else 0 := by
  have hsz : g.battlefield.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : g.battlefield = #[] := Array.eq_empty_of_size_eq_zero hsz
  unfold minBlockersRequired
  rw [hnil]
  simp

/-- CR 702.111b / 509.1b: On an empty battlefield (no static `.minBlockers` overrides), menace
sets `Game.minBlockersRequired g o` to exact `2`. -/
theorem minBlockersRequired_menace_of_empty_battlefield (g : Game) (o : GameObject)
    (hemp : g.battlefield.isEmpty = true)
    (hmen : g.hasMenace o = true) :
    g.minBlockersRequired o = 2 := by
  rw [minBlockersRequired_of_empty_battlefield g o hemp, hmen]
  rfl

/-- CR 702.111b / 509.1b: On an empty battlefield without menace, `Game.minBlockersRequired g o`
is `0` (no minimum blocker-count restriction). -/
theorem minBlockersRequired_no_menace_of_empty_battlefield (g : Game) (o : GameObject)
    (hemp : g.battlefield.isEmpty = true)
    (hno : g.hasMenace o = false) :
    g.minBlockersRequired o = 0 := by
  rw [minBlockersRequired_of_empty_battlefield g o hemp, hno]
  rfl

/-- CR 509.1b: When the battlefield is empty, no static `.combat (.maxBlockers ...)` rules
apply, so `Game.maxBlockersAllowed g o = none`. -/
theorem maxBlockersAllowed_none_of_empty_battlefield (g : Game) (o : GameObject)
    (hemp : g.battlefield.isEmpty = true) :
    g.maxBlockersAllowed o = none := by
  have hsz : g.battlefield.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : g.battlefield = #[] := Array.eq_empty_of_size_eq_zero hsz
  unfold maxBlockersAllowed
  rw [hnil]
  rfl

private theorem minBlockersRequired_ge_of_rule (g : Game) (o src : GameObject)
    (cond? : Option Condition) (rs : StaticSubject) (n : Nat)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.minBlockers rs n)) ∈ g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hscope : g.ruleScopeMatches src ((g.controllerOf src).getD src.owner) o none rs = true) :
    n ≤ g.minBlockersRequired o := by
  let stepFlat (src : GameObject) (srcCtrl : PlayerId) (outerScope? : Option ObjectFilter)
      (a : Nat) (r : RuleModification) : Nat :=
    match r with
    | .combat (.minBlockers rs' m) =>
      if g.ruleScopeMatches src srcCtrl o outerScope? rs' then max a m else a
    | _ => a
  have hFlatInc : ∀ src srcCtrl os a r, a ≤ stepFlat src srcCtrl os a r := by
    intro src' srcCtrl' os a r
    dsimp only [stepFlat]
    cases r with
    | combat cr =>
      cases cr with
      | minBlockers rs' m =>
        dsimp only
        split
        · exact Nat.le_max_left a m
        · exact Nat.le_refl a
      | _ =>
        dsimp only
        exact Nat.le_refl a
    | _ =>
      dsimp only
      exact Nat.le_refl a
  have hFlatMono : ∀ src srcCtrl os a b r, a ≤ b →
      stepFlat src srcCtrl os a r ≤ stepFlat src srcCtrl os b r := by
    intro src' srcCtrl' os a b r hab'
    dsimp only [stepFlat]
    cases r with
    | combat cr =>
      cases cr with
      | minBlockers rs' m =>
        dsimp only
        split
        · omega
        · exact hab'
      | _ =>
        dsimp only
        exact hab'
    | _ =>
      dsimp only
      exact hab'
  let stepRules (src : GameObject) (srcCtrl : PlayerId) (acc : Nat)
      (cond? : Option Condition) (outerScope? : Option ObjectFilter)
      (rule : RuleModification) : Nat :=
    if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
      rule.flatten.foldl (stepFlat src srcCtrl outerScope?) acc
    else acc
  have hRulesInc : ∀ src srcCtrl c? os rule a, a ≤ stepRules src srcCtrl a c? os rule := by
    intro src' srcCtrl' c? os rule a
    dsimp only [stepRules]
    split
    · rw [← Array.foldl_toList]
      exact foldl_nat_ge_init _ (hFlatInc src' srcCtrl' os) _ a
    · exact Nat.le_refl a
  have hRulesMono : ∀ src srcCtrl c? os rule a b, a ≤ b →
      stepRules src srcCtrl a c? os rule ≤ stepRules src srcCtrl b c? os rule := by
    intro src' srcCtrl' c? os rule a b hab'
    dsimp only [stepRules]
    split
    · rw [← Array.foldl_toList, ← Array.foldl_toList]
      exact foldl_nat_mono _ (hFlatMono src' srcCtrl' os) _ hab'
    · exact hab'
  let stepAb (src : GameObject) (srcCtrl : PlayerId) (acc : Nat) (ab : StaticAbility) : Nat :=
    match ab with
    | .ruleModifying c? rule => stepRules src srcCtrl acc c? none rule
    | .continuous c? outerSc mod =>
      mod.flatten.foldl (fun a m =>
        match m with
        | .applyRule rule => stepRules src srcCtrl a c? (some outerSc) rule
        | _ => a) acc
    | _ => acc
  have hAbInc : ∀ src srcCtrl a ab, a ≤ stepAb src srcCtrl a ab := by
    intro src' srcCtrl' a ab
    cases ab with
    | ruleModifying c? rule =>
      dsimp only [stepAb]
      exact hRulesInc src' srcCtrl' c? none rule a
    | continuous c? outerSc mod =>
      dsimp only [stepAb]
      rw [← Array.foldl_toList]
      apply foldl_nat_ge_init
      intro a' m
      cases m with
      | applyRule rule => exact hRulesInc src' srcCtrl' c? (some outerSc) rule a'
      | _ => exact Nat.le_refl a'
    | _ =>
      dsimp only [stepAb]
      exact Nat.le_refl a
  have hAbMono : ∀ src srcCtrl a b ab, a ≤ b →
      stepAb src srcCtrl a ab ≤ stepAb src srcCtrl b ab := by
    intro src' srcCtrl' a b ab hab'
    cases ab with
    | ruleModifying c? rule =>
      dsimp only [stepAb]
      exact hRulesMono src' srcCtrl' c? none rule a b hab'
    | continuous c? outerSc mod =>
      dsimp only [stepAb]
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      apply foldl_nat_mono
      · intro a' b' m hle'
        cases m with
        | applyRule rule => exact hRulesMono src' srcCtrl' c? (some outerSc) rule a' b' hle'
        | _ => exact hle'
      · exact hab'
    | _ =>
      dsimp only [stepAb]
      exact hab'
  let stepSrc (acc : Nat) (src : GameObject) : Nat :=
    (g.staticAbilities src).foldl (stepAb src ((g.controllerOf src).getD src.owner)) acc
  have hSrcInc : ∀ a s, a ≤ stepSrc a s := by
    intro a s
    dsimp only [stepSrc]
    rw [← Array.foldl_toList]
    exact foldl_nat_ge_init _ (hAbInc s _) _ a
  have hSrcMono : ∀ a b s, a ≤ b → stepSrc a s ≤ stepSrc b s := by
    intro a b s hab'
    dsimp only [stepSrc]
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact foldl_nat_mono _ (hAbMono s _) _ hab'
  have hfrom : n ≤ g.battlefield.foldl stepSrc 0 := by
    rw [← Array.foldl_toList]
    have h1 := foldl_nat_ge_of_mem stepSrc hSrcInc hSrcMono g.battlefield.toList 0
      (Array.mem_toList_iff.mpr hbf)
    have h2 : stepAb src ((g.controllerOf src).getD src.owner) 0
        (.ruleModifying cond? (.combat (.minBlockers rs n))) ≤ stepSrc 0 src := by
      dsimp only [stepSrc]
      rw [← Array.foldl_toList]
      exact foldl_nat_ge_of_mem _ (hAbInc src _) (hAbMono src _) _ 0
        (Array.mem_toList_iff.mpr hab)
    have h3 : n ≤ stepAb src ((g.controllerOf src).getD src.owner) 0
        (.ruleModifying cond? (.combat (.minBlockers rs n))) := by
      dsimp only [stepAb, stepRules]
      rw [hcond, RuleModification.flatten.eq_def]
      simp [stepFlat, hscope]
    exact Nat.le_trans h3 (Nat.le_trans h2 h1)
  unfold minBlockersRequired
  exact Nat.le_trans hfrom (Nat.le_max_left _ _)

/-- CR 509.1b: An active self-scoped static `.combat (.minBlockers .self n)` rule
(e.g., `"can't be blocked except by three or more creatures"`) enforces
`n ≤ Game.minBlockersRequired g o`. -/
theorem minBlockersRequired_ge_of_self_static (g : Game) (o src : GameObject)
    (cond? : Option Condition) (n : Nat)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.minBlockers .self n)) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hid : o.id = src.id) :
    n ≤ g.minBlockersRequired o := by
  apply minBlockersRequired_ge_of_rule g o src cond? .self n hbf hab hcond
  dsimp only [ruleScopeMatches]
  rw [hid, objectId_beq_self_menace]

/-- CR 509.1b: An active scope-matching static `.combat (.minBlockers (.matching sc) n)`
rule enforces `n ≤ Game.minBlockersRequired g o`. -/
theorem minBlockersRequired_ge_of_matching_static (g : Game) (o src : GameObject)
    (cond? : Option Condition) (sc : ObjectFilter) (n : Nat)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.minBlockers (.matching sc) n)) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hmatch : g.matchesStaticScopeFull src ((g.controllerOf src).getD src.owner) o sc = true) :
    n ≤ g.minBlockersRequired o :=
  minBlockersRequired_ge_of_rule g o src cond? (.matching sc) n hbf hab hcond hmatch

/-- CR 509.1b / 702.111b: When both menace and an active self-scoped static `.minBlockers .self n`
rule apply, `Game.minBlockersRequired` enforces `max n 2`. -/
theorem minBlockersRequired_ge_max_of_menace_and_self_static (g : Game) (o src : GameObject)
    (cond? : Option Condition) (n : Nat)
    (hmen : g.hasMenace o = true)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.minBlockers .self n)) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hid : o.id = src.id) :
    max n 2 ≤ g.minBlockersRequired o :=
  Nat.max_le.mpr ⟨minBlockersRequired_ge_of_self_static g o src cond? n hbf hab hcond hid,
    minBlockersRequired_ge_two_of_menace g o hmen⟩

private theorem maxBlockersAllowed_le_of_rule (g : Game) (o src : GameObject)
    (cond? : Option Condition) (rs : StaticSubject) (cap : Nat)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.maxBlockers rs cap)) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hscope : g.ruleScopeMatches src ((g.controllerOf src).getD src.owner) o none rs = true) :
    ∃ m, g.maxBlockersAllowed o = some m ∧ m ≤ cap := by
  let stepFlat (src : GameObject) (srcCtrl : PlayerId) (outerScope? : Option ObjectFilter)
      (a : Option Nat) (r : RuleModification) : Option Nat :=
    match r with
    | .combat (.maxBlockers rs' n) =>
      if g.ruleScopeMatches src srcCtrl o outerScope? rs' then
        some (match a with | some m => min m n | none => n)
      else a
    | _ => a
  have hFlatDec : ∀ src srcCtrl os a r, optNatLe (stepFlat src srcCtrl os a r) a := by
    intro src' srcCtrl' os a r
    dsimp only [stepFlat]
    cases r with
    | combat cr =>
      cases cr with
      | maxBlockers rs' n =>
        dsimp only
        split
        · exact optNatLe_min_left a n
        · exact optNatLe_refl a
      | _ =>
        dsimp only
        exact optNatLe_refl a
    | _ =>
      dsimp only
      exact optNatLe_refl a
  have hFlatMono : ∀ src srcCtrl os a b r, optNatLe a b →
      optNatLe (stepFlat src srcCtrl os a r) (stepFlat src srcCtrl os b r) := by
    intro src' srcCtrl' os a b r hab'
    dsimp only [stepFlat]
    cases r with
    | combat cr =>
      cases cr with
      | maxBlockers rs' n =>
        dsimp only
        split
        · exact optNatLe_min_mono a b n hab'
        · exact hab'
      | _ =>
        dsimp only
        exact hab'
    | _ =>
      dsimp only
      exact hab'
  let stepRules (src : GameObject) (srcCtrl : PlayerId) (acc : Option Nat)
      (cond? : Option Condition) (outerScope? : Option ObjectFilter)
      (rule : RuleModification) : Option Nat :=
    if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
      rule.flatten.foldl (stepFlat src srcCtrl outerScope?) acc
    else acc
  have hRulesDec : ∀ src srcCtrl c? os rule a, optNatLe (stepRules src srcCtrl a c? os rule) a := by
    intro src' srcCtrl' c? os rule a
    dsimp only [stepRules]
    split
    · rw [← Array.foldl_toList]
      exact foldl_optNat_le_init _ (hFlatDec src' srcCtrl' os) _ a
    · exact optNatLe_refl a
  have hRulesMono : ∀ src srcCtrl c? os rule a b, optNatLe a b →
      optNatLe (stepRules src srcCtrl a c? os rule) (stepRules src srcCtrl b c? os rule) := by
    intro src' srcCtrl' c? os rule a b hab'
    dsimp only [stepRules]
    split
    · rw [← Array.foldl_toList, ← Array.foldl_toList]
      exact foldl_optNat_mono _ (hFlatMono src' srcCtrl' os) _ hab'
    · exact hab'
  let stepAb (src : GameObject) (srcCtrl : PlayerId) (acc : Option Nat)
      (ab : StaticAbility) : Option Nat :=
    match ab with
    | .ruleModifying c? rule => stepRules src srcCtrl acc c? none rule
    | .continuous c? outerSc mod =>
      mod.flatten.foldl (fun a m =>
        match m with
        | .applyRule rule => stepRules src srcCtrl a c? (some outerSc) rule
        | _ => a) acc
    | _ => acc
  have hAbDec : ∀ src srcCtrl a ab, optNatLe (stepAb src srcCtrl a ab) a := by
    intro src' srcCtrl' a ab
    cases ab with
    | ruleModifying c? rule =>
      dsimp only [stepAb]
      exact hRulesDec src' srcCtrl' c? none rule a
    | continuous c? outerSc mod =>
      dsimp only [stepAb]
      rw [← Array.foldl_toList]
      apply foldl_optNat_le_init
      intro a' m
      cases m with
      | applyRule rule => exact hRulesDec src' srcCtrl' c? (some outerSc) rule a'
      | _ => exact optNatLe_refl a'
    | _ =>
      dsimp only [stepAb]
      exact optNatLe_refl a
  have hAbMono : ∀ src srcCtrl a b ab, optNatLe a b →
      optNatLe (stepAb src srcCtrl a ab) (stepAb src srcCtrl b ab) := by
    intro src' srcCtrl' a b ab hab'
    cases ab with
    | ruleModifying c? rule =>
      dsimp only [stepAb]
      exact hRulesMono src' srcCtrl' c? none rule a b hab'
    | continuous c? outerSc mod =>
      dsimp only [stepAb]
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      apply foldl_optNat_mono
      · intro a' b' m hle'
        cases m with
        | applyRule rule => exact hRulesMono src' srcCtrl' c? (some outerSc) rule a' b' hle'
        | _ => exact hle'
      · exact hab'
    | _ =>
      dsimp only [stepAb]
      exact hab'
  let stepSrc (acc : Option Nat) (src : GameObject) : Option Nat :=
    (g.staticAbilities src).foldl (stepAb src ((g.controllerOf src).getD src.owner)) acc
  have hSrcDec : ∀ a s, optNatLe (stepSrc a s) a := by
    intro a s
    dsimp only [stepSrc]
    rw [← Array.foldl_toList]
    exact foldl_optNat_le_init _ (hAbDec s _) _ a
  have hSrcMono : ∀ a b s, optNatLe a b → optNatLe (stepSrc a s) (stepSrc b s) := by
    intro a b s hab'
    dsimp only [stepSrc]
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact foldl_optNat_mono _ (hAbMono s _) _ hab'
  have hopt : optNatLe (g.maxBlockersAllowed o) (some cap) := by
    have h1 : optNatLe (g.battlefield.foldl stepSrc none) (stepSrc none src) := by
      rw [← Array.foldl_toList]
      exact foldl_optNat_le_of_mem stepSrc hSrcDec hSrcMono g.battlefield.toList none
        (Array.mem_toList_iff.mpr hbf)
    have h2 : optNatLe (stepSrc none src)
        (stepAb src ((g.controllerOf src).getD src.owner) none
          (.ruleModifying cond? (.combat (.maxBlockers rs cap)))) := by
      dsimp only [stepSrc]
      rw [← Array.foldl_toList]
      exact foldl_optNat_le_of_mem _ (hAbDec src _) (hAbMono src _) _ none
        (Array.mem_toList_iff.mpr hab)
    have h3 : stepAb src ((g.controllerOf src).getD src.owner) none
        (.ruleModifying cond? (.combat (.maxBlockers rs cap))) = some cap := by
      dsimp only [stepAb, stepRules]
      rw [hcond, RuleModification.flatten.eq_def]
      simp [stepFlat, hscope]
    rw [h3] at h2
    unfold maxBlockersAllowed
    exact optNatLe_trans h1 h2
  cases hmax : g.maxBlockersAllowed o with
  | none =>
    rw [hmax] at hopt
    exact False.elim hopt
  | some m =>
    rw [hmax] at hopt
    exact ⟨m, rfl, hopt⟩

/-- CR 509.1b: An active self-scoped static `.combat (.maxBlockers .self cap)` rule
(e.g., `"can't be blocked by more than one creature"`) caps `Game.maxBlockersAllowed g o` at
`some m` with `m ≤ cap`. -/
theorem maxBlockersAllowed_le_of_self_static (g : Game) (o src : GameObject)
    (cond? : Option Condition) (cap : Nat)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.maxBlockers .self cap)) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hid : o.id = src.id) :
    ∃ m, g.maxBlockersAllowed o = some m ∧ m ≤ cap := by
  apply maxBlockersAllowed_le_of_rule g o src cond? .self cap hbf hab hcond
  dsimp only [ruleScopeMatches]
  rw [hid, objectId_beq_self_menace]

/-- CR 509.1b: An active scope-matching static `.combat (.maxBlockers (.matching sc) cap)` rule
caps `Game.maxBlockersAllowed g o` at `some m` with `m ≤ cap`. -/
theorem maxBlockersAllowed_le_of_matching_static (g : Game) (o src : GameObject)
    (cond? : Option Condition) (sc : ObjectFilter) (cap : Nat)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.maxBlockers (.matching sc) cap)) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hmatch : g.matchesStaticScopeFull src ((g.controllerOf src).getD src.owner) o sc = true) :
    ∃ m, g.maxBlockersAllowed o = some m ∧ m ≤ cap :=
  maxBlockersAllowed_le_of_rule g o src cond? (.matching sc) cap hbf hab hcond hmatch

/-- CR 509.1b: Zero blockers (leaving `attacker` unblocked) always satisfies
`Game.legalBlockerCount`, including when `attacker` has menace (CR 702.111b) or any
`minBlockersRequired` / `maxBlockersAllowed` restrictions. (CR 509.1c blocking requirements
such as `mustBeBlockedIfAble` are enforced separately in `declareBlockersWith`.) -/
theorem legalBlockerCount_zero (g : Game) (attacker : GameObject) :
    g.legalBlockerCount attacker 0 = true := by
  unfold legalBlockerCount
  cases g.maxBlockersAllowed attacker <;> simp

/-- CR 509.1b (exact characterization): `Game.legalBlockerCount g attacker n = true`
if and only if `n` satisfies both the lower bound (`n = 0`, `minBlockersRequired ≤ 1`, or
`minBlockersRequired ≤ n`, where `minBlockersRequired` incorporates CR 702.111b menace) and any
active `maxBlockersAllowed` upper bound. (Pairwise blocking legality `Game.canBlock`,
per-player/global blocker caps, and CR 509.1c blocking requirements are checked separately in
`declareBlockersWith`.) -/
theorem legalBlockerCount_iff (g : Game) (attacker : GameObject) (n : Nat) :
    g.legalBlockerCount attacker n = true ↔
      (n = 0 ∨ g.minBlockersRequired attacker ≤ 1 ∨ g.minBlockersRequired attacker ≤ n) ∧
        (∀ m, g.maxBlockersAllowed attacker = some m → n ≤ m) := by
  unfold legalBlockerCount
  cases hmax : g.maxBlockersAllowed attacker with
  | none =>
    simp [Bool.or_eq_true, Nat.le_iff_lt_or_eq]
    omega
  | some m =>
    simp [Bool.and_eq_true, Bool.or_eq_true]
    omega

/-- CR 702.111b / 509.1b: A creature with menace can't be blocked by a single creature (`n = 1`
is always rejected by `Game.legalBlockerCount`). -/
theorem legalBlockerCount_one_false_of_menace (g : Game) (attacker : GameObject)
    (hmen : g.hasMenace attacker = true) :
    g.legalBlockerCount attacker 1 = false := by
  have hge := minBlockersRequired_ge_two_of_menace g attacker hmen
  apply Bool.eq_false_iff.mpr
  intro h
  have hiff := (legalBlockerCount_iff g attacker 1).mp h
  omega

/-- CR 702.111b / 509.1b (necessity): Any blocker count `n` permitted by `Game.legalBlockerCount`
for an attacker with menace must be `0` (unblocked) or at least `2`. -/
theorem legalBlockerCount_menace_requires_zero_or_ge_two (g : Game)
    (attacker : GameObject) (n : Nat)
    (h : g.legalBlockerCount attacker n = true)
    (hmen : g.hasMenace attacker = true) :
    n = 0 ∨ 2 ≤ n := by
  have hge := minBlockersRequired_ge_two_of_menace g attacker hmen
  have hiff := (legalBlockerCount_iff g attacker n).mp h
  rcases hiff.1 with rfl | hle1 | hgeNeed
  · exact Or.inl rfl
  · omega
  · exact Or.inr (Nat.le_trans hge hgeNeed)

/-- CR 702.111b / 509.1b: Any positive blocker count (`0 < n`) permitted by
`Game.legalBlockerCount` for an attacker with menace consists of two or more creatures
(`2 ≤ n`). -/
theorem legalBlockerCount_pos_ge_two_of_menace (g : Game)
    (attacker : GameObject) (n : Nat)
    (h : g.legalBlockerCount attacker n = true)
    (hmen : g.hasMenace attacker = true)
    (hpos : 0 < n) :
    2 ≤ n := by
  rcases legalBlockerCount_menace_requires_zero_or_ge_two g attacker n h hmen with rfl | hge
  · omega
  · exact hge

/-- CR 702.111b / 509.1b: Exact characterization of `Game.legalBlockerCount` for an attacker
with menace (eliminating the `minBlockersRequired ≤ 1` disjunct). -/
theorem legalBlockerCount_of_menace_iff (g : Game) (attacker : GameObject) (n : Nat)
    (hmen : g.hasMenace attacker = true) :
    g.legalBlockerCount attacker n = true ↔
      (n = 0 ∨ g.minBlockersRequired attacker ≤ n) ∧
        (∀ m, g.maxBlockersAllowed attacker = some m → n ≤ m) := by
  have hge := minBlockersRequired_ge_two_of_menace g attacker hmen
  rw [legalBlockerCount_iff]
  constructor
  · rintro ⟨hlow, hup⟩
    refine ⟨?_, hup⟩
    rcases hlow with rfl | hle1 | hgeNeed
    · exact Or.inl rfl
    · omega
    · exact Or.inr hgeNeed
  · rintro ⟨hlow, hup⟩
    refine ⟨?_, hup⟩
    rcases hlow with rfl | hgeNeed
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hgeNeed)

/-- CR 509.1b / 702.111b: When an attacker requires at least 2 blockers (`minBlockersRequired = 2`,
in particular when it has menace and no stricter static minimum) and has no maximum-blocker cap
(`maxBlockersAllowed = none`), `Game.legalBlockerCount g attacker n = true` if and only if
`n = 0 ∨ 2 ≤ n`. (Pairwise `Game.canBlock`, player/global caps, and CR 509.1c blocking
requirements are checked separately in `declareBlockersWith`.) -/
theorem legalBlockerCount_of_minBlockers_two_iff (g : Game)
    (attacker : GameObject) (n : Nat)
    (hmin : g.minBlockersRequired attacker = 2)
    (hmax : g.maxBlockersAllowed attacker = none) :
    g.legalBlockerCount attacker n = true ↔ n = 0 ∨ 2 ≤ n := by
  rw [legalBlockerCount_iff, hmin, hmax]
  constructor
  · rintro ⟨hlow, _⟩
    omega
  · intro h
    exact ⟨by omega, fun m hm => nomatch hm⟩

/-- CR 702.111b / 509.1b: On an empty battlefield (no static `.minBlockers`/`.maxBlockers`
rules), `Game.legalBlockerCount g attacker n = true` for an attacker with menace if and only if
`n = 0 ∨ 2 ≤ n`. -/
theorem legalBlockerCount_of_menace_empty_battlefield_iff (g : Game)
    (attacker : GameObject) (n : Nat)
    (hemp : g.battlefield.isEmpty = true)
    (hmen : g.hasMenace attacker = true) :
    g.legalBlockerCount attacker n = true ↔ n = 0 ∨ 2 ≤ n :=
  legalBlockerCount_of_minBlockers_two_iff g attacker n
    (minBlockersRequired_menace_of_empty_battlefield g attacker hemp hmen)
    (maxBlockersAllowed_none_of_empty_battlefield g attacker hemp)

/-- CR 509.1b / 702.111b (sufficiency for two or more blockers): When `minBlockersRequired = 2`
and `maxBlockersAllowed = none`, any blocker count `n ≥ 2` satisfies `Game.legalBlockerCount`. -/
theorem legalBlockerCount_ge_two_of_minBlockers_two (g : Game)
    (attacker : GameObject) (n : Nat)
    (hmin : g.minBlockersRequired attacker = 2)
    (hmax : g.maxBlockersAllowed attacker = none)
    (hn : 2 ≤ n) :
    g.legalBlockerCount attacker n = true :=
  (legalBlockerCount_of_minBlockers_two_iff g attacker n hmin hmax).mpr (Or.inr hn)

/-- CR 702.111b / 509.1b (sufficiency on an empty battlefield): For an attacker with menace on an
empty battlefield (no static `.minBlockers`/`.maxBlockers` rules), any blocker count `n ≥ 2`
satisfies `Game.legalBlockerCount`. -/
theorem legalBlockerCount_ge_two_of_menace_empty_battlefield (g : Game)
    (attacker : GameObject) (n : Nat)
    (hemp : g.battlefield.isEmpty = true)
    (hmen : g.hasMenace attacker = true)
    (hn : 2 ≤ n) :
    g.legalBlockerCount attacker n = true :=
  (legalBlockerCount_of_menace_empty_battlefield_iff g attacker n hemp hmen).mpr (Or.inr hn)

/-- CR 702.111b / 509.1b: If an attacker with menace also has a maximum-blocker cap of at most
`1` (e.g., `"This creature can't be blocked by more than one creature"`), both blocking
restrictions cannot be satisfied simultaneously by any positive blocker count, so
`Game.legalBlockerCount` rejects every `n > 0`. -/
theorem legalBlockerCount_pos_false_of_menace_and_maxBlockers_le_one (g : Game)
    (attacker : GameObject) (m n : Nat)
    (hmen : g.hasMenace attacker = true)
    (hmax : g.maxBlockersAllowed attacker = some m)
    (hm : m ≤ 1)
    (hpos : 0 < n) :
    g.legalBlockerCount attacker n = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hge2 := legalBlockerCount_pos_ge_two_of_menace g attacker n h hmen hpos
  have hleM := ((legalBlockerCount_iff g attacker n).mp h).2 m hmax
  omega

/-- CR 702.111b / 509.1b: Under menace plus a `≤ 1` maximum-blocker cap,
`Game.legalBlockerCount g attacker n = true` if and only if `n = 0`. -/
theorem legalBlockerCount_iff_zero_of_menace_and_maxBlockers_le_one (g : Game)
    (attacker : GameObject) (m n : Nat)
    (hmen : g.hasMenace attacker = true)
    (hmax : g.maxBlockersAllowed attacker = some m)
    (hm : m ≤ 1) :
    g.legalBlockerCount attacker n = true ↔ n = 0 := by
  constructor
  · intro h
    cases n with
    | zero => rfl
    | succ k =>
      have hfalse :=
        legalBlockerCount_pos_false_of_menace_and_maxBlockers_le_one g attacker m (k + 1)
          hmen hmax hm (Nat.succ_pos k)
      exact absurd (hfalse ▸ h) Bool.noConfusion
  · rintro rfl
    exact legalBlockerCount_zero g attacker

/-- CR 702.111b / 509.1b: Composing menace with an active self-scoped static
`"can't be blocked by more than one creature"` ability (`.combat (.maxBlockers .self 1)`)
makes `n = 0` the unique count accepted by `Game.legalBlockerCount`. -/
theorem legalBlockerCount_iff_zero_of_menace_and_self_maxBlockers_one (g : Game)
    (attacker src : GameObject) (cond? : Option Condition) (n : Nat)
    (hmen : g.hasMenace attacker = true)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.maxBlockers .self 1)) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hid : attacker.id = src.id) :
    g.legalBlockerCount attacker n = true ↔ n = 0 := by
  rcases maxBlockersAllowed_le_of_self_static g attacker src cond? 1 hbf hab hcond hid with
    ⟨m, hmax, hm⟩
  exact legalBlockerCount_iff_zero_of_menace_and_maxBlockers_le_one g attacker m n hmen hmax hm

/-- CR 702.111b (pure menace count clause): The menace-only blocker-count condition holds if and
only if whenever `attacker` has menace, `n = 0 ∨ 2 ≤ n`. (Other blocker-count restrictions such
as higher static `.minBlockers` or `.maxBlockers`, pairwise `Game.canBlock` checks, player/global
blocker caps, and CR 509.1c blocking requirements still apply.) -/
theorem legalBlockerCount_menace_clause_iff (g : Game) (attacker : GameObject) (n : Nat) :
    (n == 0 || !g.hasMenace attacker || decide (2 ≤ n)) = true ↔
      (g.hasMenace attacker = true → n = 0 ∨ 2 ≤ n) := by
  cases hmen : g.hasMenace attacker with
  | false =>
    simp
  | true =>
    simp only [Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      true_implies]

/-- CR 702.111b / 509.1b: Every blocker count accepted by `Game.legalBlockerCount` satisfies
the pure CR 702.111b menace count clause. -/
theorem legalBlockerCount_true_implies_menace_clause (g : Game) (attacker : GameObject) (n : Nat)
    (h : g.legalBlockerCount attacker n = true) :
    (n == 0 || !g.hasMenace attacker || decide (2 ≤ n)) = true :=
  (legalBlockerCount_menace_clause_iff g attacker n).mpr
    (legalBlockerCount_menace_requires_zero_or_ge_two g attacker n h)

end Game
end Mtg.Engine
