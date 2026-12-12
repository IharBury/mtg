import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.3 Defender Rule Proofs (`Mtg.Engine.Proofs.RulesDefender`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.3 (Defender)** and its interactions with CR 113.6, CR 113.7a,
CR 122.1b, CR 302.6, CR 305.7, CR 506.3, CR 508.1a, CR 508.1c, CR 609.4,
CR 612.2 / 613.1c, CR 613.1f, and CR 708.2a:

- **CR 702.3a** (static ability, AST / canonical name / `ofName?` / tag
  matching / direct empty `KeywordAbility.expand` / zero expanded triggers /
  Layer-3 text-change invariance)
- **CR 702.3c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .defender ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_defender_count_le_one` / `currentKeywords_defender_count`
  whenever the base card or LKI snapshot has at most one printed defender
  instance)
- **CR 122.1b** (no keyword counter grants defender:
  `CounterKind.grantedKeyword?_ne_defender`,
  `keywordCounterAbilities_hasDefender_false`, and
  `keywordCounterAbilities_defender_count_zero`)
- **CR 113.6 / 113.7a / 305.7 / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasDefender_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` defender semantics
  and `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.3b, CR 609.4, CR 506.3 & CR 508.1a/c** (attacking restriction in
  `Game.canAttack` and `"can attack as though it didn't have defender"`
  override in `Game.mayAttackDespiteDefender`: CR 702.3b prohibits a creature
  with defender from attacking — checked as a CR 508.1c restriction — while
  CR 609.4 `"as though"` effects modeled by `Game.mayAttackDespiteDefender`
  treat the creature as not having defender for attacking; covers
  empty-battlefield non-override, soundness of self-scoped and scope-matching
  `.attackDespiteDefender` battlefield statics, prohibition
  `canAttack_false_of_defender`, necessity
  `canAttack_defender_requires_override` and
  `canAttack_defender_requires_creature_and_override`, exact conjunct
  characterization `canAttack_defender_clause_iff`, and sufficiency of lacking
  defender or having an active override for the defender conjunct).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.defender` -/

private theorem simpleKeyword_beq_defender_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.defender) = true ↔ sk = .defender := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem defender_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.defender == sk) = true ↔ sk = .defender := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_defender_iff (k : KeywordAbility) :
    (k == Keyword.defender) = true ↔ k = Keyword.defender := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.defender) = true ↔
      KeywordAbility.simple sk = .simple .defender
    rw [simpleKeyword_beq_defender_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem defender_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.defender == k) = true ↔ k = Keyword.defender := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.defender == sk) = true ↔
      KeywordAbility.simple sk = .simple .defender
    rw [defender_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_defender_symm (k : KeywordAbility) :
    (Keyword.defender == k) = (k == Keyword.defender) :=
  Bool.eq_iff_iff.mpr ((defender_beq_keyword_iff k).trans (keyword_beq_defender_iff k).symm)

private theorem list_countDefender_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.defender then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.defender then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.defender) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_defender_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .defender =
      KeywordAbility.countSimple ks .defender +
        if (k == Keyword.defender) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.defender) = true
  · simp [Keyword.defender] at hk ⊢
    simp [hk]
  · simp [Keyword.defender] at hk ⊢
    simp [hk]

private theorem hasDefender_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasDefender ks = ks.toList.any (· == Keyword.defender) := by
  unfold KeywordAbility.hasDefender KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.defender == x) =
      (fun x : KeywordAbility => x == Keyword.defender) := by
    funext x
    exact keyword_beq_defender_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countDefender_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.defender) = false) :
    xs.foldl (fun n k => if k == Keyword.defender then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_defender_eq_zero_of_not_hasDefender {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDefender ks = false) :
    KeywordAbility.countSimple ks .defender = 0 := by
  rw [hasDefender_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDefender_eq_zero_of_any_false h

private theorem list_countDefender_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.defender) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.defender then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.defender) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDefender_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.defender) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_defender_pos_of_hasDefender {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDefender ks = true) :
    0 < KeywordAbility.countSimple ks .defender := by
  rw [hasDefender_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDefender_pos_of_any_true h

private theorem list_filter_countDefender_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.defender then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.defender then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.defender) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDefender_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.defender) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDefender_foldl (rest.filter p) 1, list_countDefender_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_defender_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .defender ≤
      KeywordAbility.countSimple ks .defender := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countDefender_le ks.toList p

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

private theorem objectId_beq_self (id : ObjectId) : (id == id) = true := by
  cases id with
  | mk r => exact beq_self_eq_true r

/-! ### 1. CR 702.3a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.3a: Canonical Oracle text name of `SimpleKeyword.defender`. -/
theorem defender_oracleName : SimpleKeyword.defender.oracleName = "defender" := rfl

/-- CR 702.3a: `SimpleKeyword.defender` belongs to `SimpleKeyword.all`. -/
theorem defender_mem_all : SimpleKeyword.defender ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.3a: `SimpleKeyword.ofName?` parses `"defender"` to `some .defender`. -/
theorem defender_ofName? : SimpleKeyword.ofName? "defender" = some .defender := by
  unfold SimpleKeyword.ofName?
  have htr : "defender".trimAscii.copy = "defender" :=
    trimAscii_copy_eq_self_of_no_ws "defender" (by decide)
  have hlow : "defender".map Char.toLower = "defender" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.3a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Defender"` to
`some .defender`. -/
theorem defender_ofName?_title : SimpleKeyword.ofName? "Defender" = some .defender := by
  unfold SimpleKeyword.ofName?
  have htr : "Defender".trimAscii.copy = "Defender" :=
    trimAscii_copy_eq_self_of_no_ws "Defender" (by decide)
  have hlow : "Defender".map Char.toLower = "defender" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.3c: Multiple instances of defender on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem defender_not_cumulative : SimpleKeyword.defender.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.3a: Layer-3 text-changing effects leave `Keyword.defender`
unchanged. -/
theorem applyTextChanges_defender (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.defender = Keyword.defender := by
  change (if tcs.isEmpty then Keyword.defender else _) = Keyword.defender
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.3a: `Keyword.defender` matches the simple keyword tag `.simple sk` if and only if
`sk = .defender`. -/
theorem matchesTag_defender_simple_iff (sk : SimpleKeyword) :
    Keyword.defender.matchesTag (.simple sk) = true ↔ sk = .defender := by
  change (SimpleKeyword.defender == sk) = true ↔ sk = .defender
  exact defender_beq_simpleKeyword_iff sk

/-- CR 702.3a: `Keyword.defender` never matches any parameterized keyword tag. -/
theorem matchesTag_defender_param (pt : ParamKeywordTag) :
    Keyword.defender.matchesTag (.param pt) = false := rfl

/-- CR 702.3a: Defender is a direct static ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_defender_empty :
    KeywordAbility.expand Keyword.defender = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.3a: Layer-3 text-changing effects neither add nor remove defender
from any keyword array. -/
theorem hasDefender_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasDefender (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasDefender ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.defender) =
        (k == Keyword.defender) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.defender) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasDefender
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasDefender ks
  split
  · rfl
  · rw [hasDefender_eq_any_list, hasDefender_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.defender) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.defender) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.3a: Layer-3 text-changing effects preserve the exact number of
defender instances in any keyword array. -/
theorem countSimple_applyTextChanges_defender (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .defender =
      KeywordAbility.countSimple ks .defender := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.defender) =
        (k == Keyword.defender) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.defender) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .defender =
    KeywordAbility.countSimple ks .defender
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.defender) = true then n + 1 else n) =
        (if (k == Keyword.defender) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.defender) = true then n + 1 else n) =
        (fun n k =>
          if (k == Keyword.defender) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.3c — Redundancy & Deduplication of Multiple Defender Instances -/

/-- CR 702.3c: Multiple instances of defender on the same creature are redundant. -/
theorem defender_not_cumulative : Keyword.defender.isCumulative = false := rfl

/-- `KeywordAbility.hasDefender ks = true` if and only if `Keyword.defender ∈ ks`. -/
theorem hasDefender_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasDefender ks = true ↔ Keyword.defender ∈ ks := by
  rw [hasDefender_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_defender_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.defender, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .defender` if and only if
`KeywordAbility.hasDefender ks = true`. -/
theorem countSimple_defender_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .defender ↔ KeywordAbility.hasDefender ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasDefender ks with
    | true => rfl
    | false =>
      have hz := countSimple_defender_eq_zero_of_not_hasDefender h
      omega
  · exact countSimple_defender_pos_of_hasDefender

/-- CR 702.3c: Adding `Keyword.defender` to a keyword array that already has defender is a
no-op. -/
theorem add_defender_of_hasDefender {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDefender ks = true) :
    KeywordAbility.add ks Keyword.defender = ks := by
  unfold add
  have hcont : ks.contains Keyword.defender = true := h
  simp [defender_not_cumulative, hcont]

/-- Adding `Keyword.defender` guarantees `hasDefender = true`. -/
theorem add_defender_hasDefender (ks : Array KeywordAbility) :
    KeywordAbility.hasDefender (KeywordAbility.add ks Keyword.defender) = true := by
  by_cases h : KeywordAbility.hasDefender ks = true
  · rw [add_defender_of_hasDefender h]; exact h
  · have hfalse : ks.contains Keyword.defender = false := Bool.eq_false_iff.mpr h
    rw [hasDefender_iff_mem]
    unfold add
    simp only [defender_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasDefender = true` iff `ks` already had defender or
`k = Keyword.defender`. -/
theorem add_hasDefender_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDefender (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasDefender ks = true ∨ k = Keyword.defender := by
  rw [hasDefender_iff_mem, hasDefender_iff_mem]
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
      · exact (hasDefender_iff_mem ks).mp hcont

/-- CR 702.3c: Merging two defender instances deduplicates to a single instance. -/
theorem merge_defender_dup :
    KeywordAbility.merge #[Keyword.defender] #[Keyword.defender] = #[Keyword.defender] := by
  have hdef : KeywordAbility.hasDefender #[Keyword.defender] = true :=
    (hasDefender_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_defender_of_hasDefender hdef]

/-- CR 702.3c: Merging `#[Keyword.defender]` into an array that already has defender is a
no-op. -/
theorem merge_defender_of_hasDefender {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDefender ks = true) :
    KeywordAbility.merge ks #[Keyword.defender] = ks := by
  unfold merge
  simp [add_defender_of_hasDefender h]

private theorem foldl_add_hasDefender_iff (xs : List KeywordAbility) (a : Array KeywordAbility) :
    KeywordAbility.hasDefender (xs.foldl add a) = true ↔
      KeywordAbility.hasDefender a = true ∨ Keyword.defender ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasDefender_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has defender iff either input array has defender. -/
theorem merge_hasDefender_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasDefender (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasDefender a = true ∨ KeywordAbility.hasDefender b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasDefender_iff, Array.mem_toList_iff,
    ← hasDefender_iff_mem]

/-- CR 702.3c: Adding `Keyword.defender` to an array with at most one defender instance produces
exactly one defender instance (never two). -/
theorem countSimple_add_defender_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .defender ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.defender) .defender = 1 := by
  by_cases h : KeywordAbility.hasDefender ks = true
  · rw [add_defender_of_hasDefender h]
    have hpos := countSimple_defender_pos_of_hasDefender h
    omega
  · have hfalse : KeywordAbility.hasDefender ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_defender_eq_zero_of_not_hasDefender hfalse
    have hcont : ks.contains Keyword.defender = false := hfalse
    unfold add
    simp only [defender_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_defender_push, hz]
    have hbeq : (Keyword.defender == Keyword.defender) = true := rfl
    simp [hbeq]

/-- CR 702.3c: Adding any keyword `k` to an array with at most one defender instance preserves
`countSimple ... .defender ≤ 1`. -/
theorem countSimple_add_defender_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .defender ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .defender ≤ 1 := by
  by_cases hk : (k == Keyword.defender) = true
  · have heq : k = Keyword.defender := (keyword_beq_defender_iff k).mp hk
    subst heq
    rw [countSimple_add_defender_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_defender_push]
      have hkF : (k == Keyword.defender) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.3c: Merging any keyword array `b` (even containing repeated defender entries) into an
array `a` with at most one defender instance never exceeds one defender instance. -/
theorem countSimple_merge_defender_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .defender ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .defender ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_defender_le_one a k hle)

private theorem foldl_merge_hasDefender_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasDefender (xss.foldl merge acc) = true ↔
      KeywordAbility.hasDefender acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasDefender ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasDefender_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hdef⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hdef⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hdef⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hdef)
      · exact Or.inr ⟨ys, hys, hdef⟩

/-- `KeywordAbility.mergeAll kss` has defender iff some input array in `kss` has defender. -/
theorem mergeAll_hasDefender_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasDefender (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasDefender ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasDefender_iff]
  have hempty : KeywordAbility.hasDefender #[] = false := by
    simp [KeywordAbility.hasDefender, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.3c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.defender` instance, regardless of how many defender entries appear across `kss`. -/
theorem countSimple_mergeAll_defender_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .defender ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .defender ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .defender ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_defender_le_one acc ks hacc)

end KeywordAbility

/-! ### 3. CR 122.1b — No Defender Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.defender`. -/
theorem grantedKeyword?_ne_defender (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.defender := by
  cases k <;> simp [grantedKeyword?, Keyword.defender]

end CounterKind

namespace Game

private theorem foldl_keywordCounters_hasDefender_false (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (hnone : ∀ p ∈ entries, p.2 ≠ Keyword.defender)
    (hacc : KeywordAbility.hasDefender acc = false) :
    KeywordAbility.hasDefender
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
    have hrest : ∀ q ∈ rest, q.2 ≠ Keyword.defender :=
      fun q hq => hnone q (List.mem_cons_of_mem _ hq)
    have hkw : kw ≠ Keyword.defender := hnone (k, kw) List.mem_cons_self
    simp only [List.foldl_cons]
    apply ih _ hrest
    split
    · apply Bool.eq_false_iff.mpr
      intro hmem
      rw [KeywordAbility.merge_hasDefender_iff] at hmem
      rcases hmem with haccT | hkwArr
      · exact Bool.noConfusion (hacc.symm.trans haccT)
      · rw [KeywordAbility.hasDefender_iff_mem] at hkwArr
        split at hkwArr
        · exact hkw (Array.eq_of_mem_replicate hkwArr).symm
        · rw [← Array.mem_toList_iff] at hkwArr
          simp only [List.mem_singleton] at hkwArr
          exact hkw hkwArr.symm
    · exact hacc

/-- CR 122.1b / 702.3a: Keyword counters on `o` never grant `Keyword.defender`. -/
theorem keywordCounterAbilities_hasDefender_false (o : GameObject) :
    KeywordAbility.hasDefender (keywordCounterAbilities o) = false := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.hasDefender, KeywordAbility.hasSimple]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnone : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.defender := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp [hgk] at hmap
        subst hmap
        intro heq
        exact CounterKind.grantedKeyword?_ne_defender k (hgk.trans (congrArg some heq))
    exact foldl_keywordCounters_hasDefender_false o CounterKind.keywordCounters.toList #[]
      hnone (by simp [KeywordAbility.hasDefender, KeywordAbility.hasSimple])

/-- CR 122.1b / 702.3c: `keywordCounterAbilities o` always contains zero `Keyword.defender`
instances. -/
theorem keywordCounterAbilities_defender_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .defender = 0 :=
  countSimple_defender_eq_zero_of_not_hasDefender (keywordCounterAbilities_hasDefender_false o)

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.3a / 702.178b: Defender functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_defender (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.defender = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.3a: Any multiplicity of `Keyword.defender` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_defender_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.defender) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepDefender (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem hasDefender_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDefender (a.push k) =
      (KeywordAbility.hasDefender a || (k == Keyword.defender)) := by
  rw [hasDefender_eq_any_list, hasDefender_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepDefender_hasDefender (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasDefender (resolveProtStepDefender src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasDefender acc || (k == Keyword.defender)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasDefender
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasDefender a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasDefender_push]
        change (KeywordAbility.hasDefender a || false) = KeywordAbility.hasDefender a
        exact Bool.or_false _
  unfold resolveProtStepDefender
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.defender) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasDefender_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasDefender_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasDefender_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasDefender_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.defender) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasDefender_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasDefender_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasDefender_push]; exact Bool.or_false _
  | _ => exact hasDefender_push acc _

private theorem resolveProtectionKeywords_foldl_hasDefender (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasDefender
      (ks.foldl (resolveProtStepDefender src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasDefender acc || ks.any (· == Keyword.defender)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepDefender_hasDefender, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.defender`. -/
theorem resolveProtectionKeywords_hasDefender (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasDefender (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasDefender ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDefender src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasDefender, hasDefender_eq_any_list ks]
  have hempty : KeywordAbility.hasDefender #[] = false := by
    simp [KeywordAbility.hasDefender, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepDefender_countSimple_defender (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
      (resolveProtStepDefender src cmdId? dropUnchosen acc k) .defender =
      KeywordAbility.countSimple acc .defender +
        if (k == Keyword.defender) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .defender =
        KeywordAbility.countSimple a .defender := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_defender_push]
        change KeywordAbility.countSimple a .defender + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepDefender
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.defender) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_defender_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_defender_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_defender_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_defender_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.defender) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_defender_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_defender_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_defender_push]; exact Nat.add_zero _
  | _ => exact countSimple_defender_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_defender (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
      (ks.foldl (resolveProtStepDefender src cmdId? dropUnchosen) acc) .defender =
      KeywordAbility.countSimple acc .defender +
        ks.foldl (fun n k => if k == Keyword.defender then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepDefender_countSimple_defender]
    by_cases hk : (k == Keyword.defender) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDefender_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.defender`. -/
theorem resolveProtectionKeywords_countSimple_defender (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .defender =
      KeywordAbility.countSimple ks .defender := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDefender src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_defender]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.3a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the snapshot's
recorded defender status. -/
theorem baseKeywordsWithCounters_lki_hasDefender (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasDefender (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDefender o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasDefender o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.3a: A face-down masked non-LKI object has no defender in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
defender). -/
theorem baseKeywordsWithCounters_faceDown_hasDefender (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasDefender (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasDefender_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.3a: A face-up non-LKI object has defender in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has defender (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasDefender (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasDefender (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDefender (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasDefender_iff, resolveProtectionKeywords_hasDefender,
    keywordCounterAbilities_hasDefender_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasDefender_applyTextChanges, or_false]

/-- CR 113.7a / 702.3a: On an LKI snapshot, `Game.hasDefender` evaluates directly to
`KeywordAbility.hasDefender o.printed.keywords`. -/
theorem hasDefender_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasDefender o = KeywordAbility.hasDefender o.printed.keywords := by
  unfold hasDefender hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasDefender o o.printed.keywords false

/-- CR 613.1f / 702.3a: `"loses all abilities"` (`AbilityRemoval.all`) removes defender. -/
theorem applyLayer6Removal_all_hasDefender (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasDefender (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasDefender, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.3a: `"loses indestructible"` leaves defender untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasDefender (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasDefender (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasDefender st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDefender_iff_mem, KeywordAbility.hasDefender_iff_mem, Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.3a: `"loses [keywords]"` removes defender when `Keyword.defender ∈ ks`. -/
theorem applyLayer6Removal_loseDefender_hasDefender (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.defender ∈ ks) :
    KeywordAbility.hasDefender (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hdef
  rw [KeywordAbility.hasDefender_iff_mem, Array.mem_filter] at hdef
  rcases hdef with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.defender (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.3a: `"loses [keywords]"` leaves defender untouched when
`Keyword.defender ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_defender (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.defender ∉ ks) :
    KeywordAbility.hasDefender (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasDefender st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDefender_iff_mem, KeywordAbility.hasDefender_iff_mem, Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk =>
        have hsk : sk = .defender := (simpleKeyword_beq_defender_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.3c: Layer-6 ability removals never increase the count of defender
instances. -/
theorem applyLayer6Removal_countSimple_defender_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .defender ≤
      KeywordAbility.countSimple st.kw .defender := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_defender_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_defender_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .defender ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.3a: Any Layer-6 entry whose `addKw` contains defender grants defender to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasDefender_of_addDefender (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasDefender e.addKw = true) :
    KeywordAbility.hasDefender (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDefender_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDefender_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDefender_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.3c: Applying any Layer-6 entry preserves the single-instance defender bound
`countSimple ... .defender ≤ 1`. -/
theorem applyLayer6Entry_countSimple_defender_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .defender ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .defender ≤
      1 := by
  have hbase :
      KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf e.rem cur).kw .defender ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_defender_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_defender_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_defender_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_defender_le_one _ _ hbase

/-- CR 613.1f / 702.3a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasDefender`. -/
theorem evalLayer6Fast_hasDefender_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasDefender (g.evalLayer6Fast o).kw =
      KeywordAbility.hasDefender (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasDefender (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed defender. -/
theorem mkLayer6InitState_masked_hasDefender (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDefender
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasDefender, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.3c: `mkLayer6InitState` produces at most as many defender instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_defender_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .defender ≤
      KeywordAbility.countSimple bc.keywords .defender := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_defender]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_defender]
        exact Nat.le_refl _

/-- CR 613.1f / 702.3c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords` filtering)
never increases the count of defender instances. -/
theorem finalizeLayer6State_countSimple_defender_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      .defender ≤
      KeywordAbility.countSimple st.kw .defender := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_defender_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_defender_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_defender_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.3c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .defender ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_defender_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .defender ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .defender ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_defender_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.3c: `runLayer6Entries` preserves `countSimple ... .defender ≤ 1` whenever
`initState` has at most one defender instance and `finalize` does not increase defender
count. -/
theorem runLayer6Entries_countSimple_defender_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .defender ≤
      KeywordAbility.countSimple s.kw .defender)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .defender ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .defender ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_defender_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_defender_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.3c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one defender
instance on any object whose base card (or LKI snapshot) has at most one printed defender
instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous effects in
`g`. -/
theorem evalLayer6Aux_countSimple_defender_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .defender ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .defender ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .defender ≤
        1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_defender]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc : (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
          g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_defender_le_one
      · intro s
        exact finalizeLayer6State_countSimple_defender_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_defender_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.3c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.defender`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed defender instance
(`hle`). -/
theorem evalLayer6Fast_defender_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .defender ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .defender ≤ 1 :=
  evalLayer6Aux_countSimple_defender_le_one g false .full 2 o hle

/-- CR 702.3c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.defender` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed defender instance (`hle`). -/
theorem evalLayer6_defender_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .defender ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .defender ≤ 1 :=
  evalLayer6Aux_countSimple_defender_le_one g true .full 2 o hle

/-- CR 702.3c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.defender`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed defender instance
(`hle`). -/
theorem currentKeywords_defender_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .defender ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .defender ≤ 1 :=
  evalLayer6Aux_countSimple_defender_le_one g false .keywords 2 o hle

/-- CR 702.3c / 613.1f: Exact defender-instance count in `Game.currentKeywords g o` (`1` if
`g.hasDefender o = true` and `0` if `g.hasDefender o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed defender instance (`hle`). -/
theorem currentKeywords_defender_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .defender ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .defender =
      if g.hasDefender o then 1 else 0 := by
  have hbound := currentKeywords_defender_count_le_one g o hle
  cases hdef : g.hasDefender o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .defender :=
      (KeywordAbility.countSimple_defender_pos_iff _).mpr hdef
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_defender_eq_zero_of_not_hasDefender hdef

/-! ### 5. CR 702.3b, CR 609.4, CR 506.3 & CR 508.1a/c — Attacking Restriction & Override (`Game.canAttack`) -/

/-- CR 609.4 / 702.3b: When the battlefield is empty, no static `.attackDespiteDefender` rule is
active in `Game.mayAttackDespiteDefender`, so it returns `false`. -/
theorem mayAttackDespiteDefender_false_of_empty_battlefield (g : Game) (o : GameObject)
    (hemp : g.battlefield.isEmpty = true) :
    g.mayAttackDespiteDefender o = false := by
  have hsz : g.battlefield.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : g.battlefield = #[] := Array.eq_empty_of_size_eq_zero hsz
  unfold mayAttackDespiteDefender anyBattlefieldStaticRule
  rw [hnil]
  simp

/-- CR 609.4 / 702.3b: If battlefield permanent `src` with `o.id = src.id` has an active
self-scoped `"can attack as though it didn't have defender"` static ability
(`.ruleModifying cond? (.combat (.attackDespiteDefender .self))`), then
`Game.mayAttackDespiteDefender g o = true`. -/
theorem mayAttackDespiteDefender_of_self_static (g : Game) (o src : GameObject)
    (cond? : Option Condition)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.attackDespiteDefender .self)) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hid : o.id = src.id) :
    g.mayAttackDespiteDefender o = true := by
  unfold mayAttackDespiteDefender anyBattlefieldStaticRule
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨src, Array.mem_toList_iff.mpr hbf, ?_⟩
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨StaticAbility.ruleModifying cond? (.combat (.attackDespiteDefender .self)),
    Array.mem_toList_iff.mpr hab, ?_⟩
  dsimp only [StaticAbility.anyRuleWithScope]
  rw [RuleModification.flatten.eq_def]
  dsimp only
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨.combat (.attackDespiteDefender .self), by simp, ?_⟩
  dsimp only [ruleScopeMatches]
  rw [hcond, hid, objectId_beq_self]
  rfl

/-- CR 609.4 / 702.3b: If any battlefield permanent `src` has an active scope-matching
`"can attack as though they didn't have defender"` static ability
(`.ruleModifying cond? (.combat (.attackDespiteDefender (.matching sc)))`) whose scope matches
`o`, then `Game.mayAttackDespiteDefender g o = true`. -/
theorem mayAttackDespiteDefender_of_matching_static (g : Game) (o src : GameObject)
    (cond? : Option Condition) (sc : ObjectFilter)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.attackDespiteDefender (.matching sc))) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hmatch : g.matchesStaticScopeFull src ((g.controllerOf src).getD src.owner) o sc = true) :
    g.mayAttackDespiteDefender o = true := by
  unfold mayAttackDespiteDefender anyBattlefieldStaticRule
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨src, Array.mem_toList_iff.mpr hbf, ?_⟩
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨StaticAbility.ruleModifying cond? (.combat (.attackDespiteDefender (.matching sc))),
    Array.mem_toList_iff.mpr hab, ?_⟩
  dsimp only [StaticAbility.anyRuleWithScope]
  rw [RuleModification.flatten.eq_def]
  dsimp only
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨.combat (.attackDespiteDefender (.matching sc)), by simp, ?_⟩
  dsimp only [ruleScopeMatches]
  rw [hcond, hmatch]
  rfl

/-- CR 702.3b / 508.1c: A creature with defender can't attack; in `Game.canAttack`, when
`g.hasDefender o = true` and no CR 609.4 `Game.mayAttackDespiteDefender` override applies,
`g.canAttack o = false`. -/
theorem canAttack_false_of_defender (g : Game) (o : GameObject)
    (hdef : g.hasDefender o = true)
    (hno : g.mayAttackDespiteDefender o = false) :
    g.canAttack o = false := by
  unfold canAttack
  simp [hdef, hno]

/-- CR 702.3b / 609.4 (necessity): Any permanent with defender that `Game.canAttack` permits to
attack must have an active CR 609.4 `Game.mayAttackDespiteDefender` override. -/
theorem canAttack_defender_requires_override (g : Game) (o : GameObject)
    (h : g.canAttack o = true)
    (hdef : g.hasDefender o = true) :
    g.mayAttackDespiteDefender o = true := by
  cases hov : g.mayAttackDespiteDefender o with
  | true => rfl
  | false =>
    exact absurd ((canAttack_false_of_defender g o hdef hov) ▸ h) Bool.noConfusion

/-- CR 506.3 / 508.1a / 302.6 / 508.1c / 609.4 / 702.3b: Any permanent with defender that
`Game.canAttack` permits to attack must be a creature (CR 506.3), on the battlefield, controlled
by the active player, untapped, and free of summoning sickness (CR 508.1a / 302.6), and must have
an active CR 609.4 `Game.mayAttackDespiteDefender` override bypassing the CR 702.3b / 508.1c
defender restriction. (Other `Game.canAttack` checks such as `activeCombatAttackerPred?` and
static `.cantAttack` / `.cantAttackUnless` rules still apply.) -/
theorem canAttack_defender_requires_creature_and_override (g : Game) (o : GameObject)
    (h : g.canAttack o = true)
    (hdef : g.hasDefender o = true) :
    o.isOnBattlefield = true ∧
      g.isCreature o = true ∧
      g.controlledBy o g.activePlayer = true ∧
      o.status.tapped = false ∧
      g.hasSummoningSickness o = false ∧
      g.mayAttackDespiteDefender o = true := by
  have hbf : o.isOnBattlefield = true := by
    cases h1 : o.isOnBattlefield with
    | true => rfl
    | false =>
      have hf : g.canAttack o = false := by unfold canAttack; simp [h1]
      exact absurd (hf ▸ h) Bool.noConfusion
  have hcr : g.isCreature o = true := by
    cases h1 : g.isCreature o with
    | true => rfl
    | false =>
      have hf : g.canAttack o = false := by unfold canAttack; simp [h1]
      exact absurd (hf ▸ h) Bool.noConfusion
  have hctrl : g.controlledBy o g.activePlayer = true := by
    cases h1 : g.controlledBy o g.activePlayer with
    | true => rfl
    | false =>
      have hf : g.canAttack o = false := by unfold canAttack; simp [h1]
      exact absurd (hf ▸ h) Bool.noConfusion
  have huntap : o.status.tapped = false := by
    cases h1 : o.status.tapped with
    | false => rfl
    | true =>
      have hf : g.canAttack o = false := by unfold canAttack; simp [h1]
      exact absurd (hf ▸ h) Bool.noConfusion
  have hnosick : g.hasSummoningSickness o = false := by
    cases h1 : g.hasSummoningSickness o with
    | false => rfl
    | true =>
      have hf : g.canAttack o = false := by unfold canAttack; simp [h1]
      exact absurd (hf ▸ h) Bool.noConfusion
  exact ⟨hbf, hcr, hctrl, huntap, hnosick, canAttack_defender_requires_override g o h hdef⟩

/-- CR 702.3b / 609.4 (exact conjunct characterization): The defender conjunct in `Game.canAttack`
holds if and only if whenever `o` has defender, `Game.mayAttackDespiteDefender` permits `o` to
attack as though it didn't have defender (CR 609.4). (This characterizes only the defender
conjunct; other attacking legality conditions in `Game.canAttack` — CR 506.3 creature type,
CR 508.1a battlefield presence, active-player control, untapped status, and summoning sickness,
and other CR 508.1c static attack restrictions — still apply.) -/
theorem canAttack_defender_clause_iff (g : Game) (o : GameObject) :
    (!g.hasDefender o || g.mayAttackDespiteDefender o) = true ↔
      (g.hasDefender o = true → g.mayAttackDespiteDefender o = true) := by
  cases g.hasDefender o <;> cases g.mayAttackDespiteDefender o <;> decide

/-- CR 702.3b: When `o` does not have defender, the defender conjunct in `Game.canAttack` holds
vacuously (regardless of `Game.mayAttackDespiteDefender`). -/
theorem canAttack_defender_clause_of_no_defender (g : Game) (o : GameObject)
    (hdef : g.hasDefender o = false) :
    (!g.hasDefender o || g.mayAttackDespiteDefender o) = true := by
  simp [hdef]

/-- CR 609.4 / 702.3b: When an active CR 609.4 `"as though"` effect causes
`Game.mayAttackDespiteDefender g o = true`, the defender conjunct in `Game.canAttack` holds even
when `g.hasDefender o = true`. -/
theorem canAttack_defender_clause_of_override (g : Game) (o : GameObject)
    (hov : g.mayAttackDespiteDefender o = true) :
    (!g.hasDefender o || g.mayAttackDespiteDefender o) = true := by
  simp [hov]

end Game
end Mtg.Engine
