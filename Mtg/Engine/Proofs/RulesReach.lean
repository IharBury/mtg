import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.17 Reach Rule Proofs (`Mtg.Engine.Proofs.RulesReach`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.17 (Reach)** and its interactions with CR 101.2, CR 113.6,
CR 113.7a, CR 122.1b, CR 305.7, CR 506.3, CR 509.1b, CR 612.2 / 613.1c,
CR 613.1a,f, CR 702.9a–b, and CR 708.2a:

- **CR 702.17a** (static ability, AST / canonical name / `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?` / tag matching / direct empty
  `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance / `EventObject.hasSimpleKeyword ... .reach` LKI consistency)
- **CR 702.17c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .reach ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_reach_count_le_one` / `currentKeywords_reach_count`
  whenever the base card or LKI snapshot has at most one printed reach
  instance)
- **CR 122.1b** (reach keyword counters: `CounterKind.reach.oracleName`,
  `CounterKind.reach.grantedKeyword?`,
  `CounterKind.grantedKeyword?_eq_reach_iff`,
  `CounterKind.reach_mem_keywordCounters`,
  `keywordCounterAbilities_hasReach_iff`, and single-instance deduplication
  across arbitrary positive reach-counter counts in
  `keywordCounterAbilities_reach_count`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a** (battlefield-only
  zone scope, `resolveProtectionKeywords` and `baseKeywordsWithCounters`
  characterizations for LKI snapshots, face-down permanents, and face-up
  permanents, `hasReach_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` reach semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.17a–b, CR 702.9a–b, CR 506.3 & CR 509.1b** (combat blocking with
  reach and distinction from flying in `Game.canBlock`: a blocker with reach
  satisfies the CR 702.9b / 702.17b flying evasion conjunct even without flying;
  when the attacker has flying and the blocker lacks flying, that conjunct holds
  iff `g.hasReach blocker = true`; a creature with neither flying nor reach
  cannot block a flying attacker, and every legal non-flying blocker of a flying
  attacker is a creature (CR 506.3) with reach (CR 702.17b / 702.9b / 509.1b);
  because reach is a static ability rather than an evasion ability (CR 702.17a),
  the flying/reach conjunct imposes no restriction when the attacker lacks
  flying even if the attacker has reach; and reach does not grant flying under
  flying-specific blocking restrictions such as `creaturesWithoutFlyingCantBlock`
  or `leftoverFlyingRestriction`).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.reach` -/

private theorem simpleKeyword_beq_reach_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.reach) = true ↔ sk = .reach := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem reach_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.reach == sk) = true ↔ sk = .reach := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_reach_iff (k : KeywordAbility) :
    (k == Keyword.reach) = true ↔ k = Keyword.reach := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.reach) = true ↔
      KeywordAbility.simple sk = .simple .reach
    rw [simpleKeyword_beq_reach_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem reach_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.reach == k) = true ↔ k = Keyword.reach := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.reach == sk) = true ↔
      KeywordAbility.simple sk = .simple .reach
    rw [reach_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_reach_symm (k : KeywordAbility) :
    (Keyword.reach == k) = (k == Keyword.reach) :=
  Bool.eq_iff_iff.mpr ((reach_beq_keyword_iff k).trans (keyword_beq_reach_iff k).symm)

private theorem list_countReach_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.reach then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.reach then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.reach) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_reach_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .reach =
      KeywordAbility.countSimple ks .reach +
        if (k == Keyword.reach) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.reach) = true
  · simp [Keyword.reach] at hk ⊢
    simp [hk]
  · simp [Keyword.reach] at hk ⊢
    simp [hk]

private theorem hasReach_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasReach ks = ks.toList.any (· == Keyword.reach) := by
  unfold KeywordAbility.hasReach KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.reach == x) =
      (fun x : KeywordAbility => x == Keyword.reach) := by
    funext x
    exact keyword_beq_reach_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countReach_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.reach) = false) :
    xs.foldl (fun n k => if k == Keyword.reach then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_reach_eq_zero_of_not_hasReach {ks : Array KeywordAbility}
    (h : KeywordAbility.hasReach ks = false) :
    KeywordAbility.countSimple ks .reach = 0 := by
  rw [hasReach_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countReach_eq_zero_of_any_false h

private theorem list_countReach_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.reach) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.reach then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.reach) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countReach_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.reach) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_reach_pos_of_hasReach {ks : Array KeywordAbility}
    (h : KeywordAbility.hasReach ks = true) :
    0 < KeywordAbility.countSimple ks .reach := by
  rw [hasReach_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countReach_pos_of_any_true h

private theorem list_filter_countReach_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.reach then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.reach then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.reach) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countReach_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.reach) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countReach_foldl (rest.filter p) 1, list_countReach_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_reach_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .reach ≤
      KeywordAbility.countSimple ks .reach := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countReach_le ks.toList p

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

/-! ### 1. CR 702.17a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.17a: Canonical Oracle text name of `SimpleKeyword.reach`. -/
theorem reach_oracleName : SimpleKeyword.reach.oracleName = "reach" := rfl

/-- CR 702.17a: `SimpleKeyword.reach` belongs to `SimpleKeyword.all`. -/
theorem reach_mem_all : SimpleKeyword.reach ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.17a: `SimpleKeyword.ofName?` parses `"reach"` to `some .reach`. -/
theorem reach_ofName? : SimpleKeyword.ofName? "reach" = some .reach := by
  unfold SimpleKeyword.ofName?
  have htr : "reach".trimAscii.copy = "reach" :=
    trimAscii_copy_eq_self_of_no_ws "reach" (by decide)
  have hlow : "reach".map Char.toLower = "reach" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.17a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Reach"` to
`some .reach`. -/
theorem reach_ofName?_title : SimpleKeyword.ofName? "Reach" = some .reach := by
  unfold SimpleKeyword.ofName?
  have htr : "Reach".trimAscii.copy = "Reach" :=
    trimAscii_copy_eq_self_of_no_ws "Reach" (by decide)
  have hlow : "Reach".map Char.toLower = "reach" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.17c: Multiple instances of reach on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem reach_not_cumulative : SimpleKeyword.reach.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.17a: Layer-3 text-changing effects leave `Keyword.reach`
unchanged. -/
theorem applyTextChanges_reach (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.reach = Keyword.reach := by
  change (if tcs.isEmpty then Keyword.reach else _) = Keyword.reach
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.17a: `KeywordAbility.ofSimpleName?` parses `"reach"` to `some Keyword.reach`. -/
theorem ofSimpleName?_reach : KeywordAbility.ofSimpleName? "reach" = some Keyword.reach := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "reach".trimAscii.copy = "reach" :=
    trimAscii_copy_eq_self_of_no_ws "reach" (by decide)
  have hlow : "reach".map Char.toLower = "reach" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.reach_ofName?]
  rfl

/-- CR 702.17a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Reach"` to
`some Keyword.reach`. -/
theorem ofSimpleName?_reach_title :
    KeywordAbility.ofSimpleName? "Reach" = some Keyword.reach := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Reach".trimAscii.copy = "Reach" :=
    trimAscii_copy_eq_self_of_no_ws "Reach" (by decide)
  have hlow : "Reach".map Char.toLower = "reach" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.reach_ofName?]
  rfl

/-- CR 702.17a: `Keyword.reach` matches the simple keyword tag `.simple sk` if and only if
`sk = .reach`. -/
theorem matchesTag_reach_simple_iff (sk : SimpleKeyword) :
    Keyword.reach.matchesTag (.simple sk) = true ↔ sk = .reach := by
  change (SimpleKeyword.reach == sk) = true ↔ sk = .reach
  exact reach_beq_simpleKeyword_iff sk

/-- CR 702.17a: `Keyword.reach` never matches any parameterized keyword tag. -/
theorem matchesTag_reach_param (pt : ParamKeywordTag) :
    Keyword.reach.matchesTag (.param pt) = false := rfl

/-- CR 702.17a: Reach is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_reach_empty :
    KeywordAbility.expand Keyword.reach = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.17a: Layer-3 text-changing effects neither add nor remove reach
from any keyword array. -/
theorem hasReach_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasReach (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasReach ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.reach) = (k == Keyword.reach) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.reach) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasReach
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasReach ks
  split
  · rfl
  · rw [hasReach_eq_any_list, hasReach_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.reach) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.reach) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.17a: Layer-3 text-changing effects preserve the exact number of
reach instances in any keyword array. -/
theorem countSimple_applyTextChanges_reach (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .reach =
      KeywordAbility.countSimple ks .reach := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.reach) = (k == Keyword.reach) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.reach) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .reach =
    KeywordAbility.countSimple ks .reach
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.reach) = true then n + 1 else n) =
        (if (k == Keyword.reach) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.reach) = true then n + 1 else n) =
        (fun n k => if (k == Keyword.reach) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.17c — Redundancy & Deduplication of Multiple Reach Instances -/

/-- CR 702.17c: Multiple instances of reach on the same creature are redundant. -/
theorem reach_not_cumulative : Keyword.reach.isCumulative = false := rfl

/-- `KeywordAbility.hasReach ks = true` if and only if `Keyword.reach ∈ ks`. -/
theorem hasReach_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasReach ks = true ↔ Keyword.reach ∈ ks := by
  rw [hasReach_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_reach_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.reach, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .reach` if and only if `KeywordAbility.hasReach ks = true`. -/
theorem countSimple_reach_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .reach ↔ KeywordAbility.hasReach ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasReach ks with
    | true => rfl
    | false =>
      have hz := countSimple_reach_eq_zero_of_not_hasReach h
      omega
  · exact countSimple_reach_pos_of_hasReach

/-- CR 702.17c: Adding `Keyword.reach` to a keyword array that already has reach is a no-op. -/
theorem add_reach_of_hasReach {ks : Array KeywordAbility}
    (h : KeywordAbility.hasReach ks = true) :
    KeywordAbility.add ks Keyword.reach = ks := by
  unfold add
  have hcont : ks.contains Keyword.reach = true := h
  simp [reach_not_cumulative, hcont]

/-- Adding `Keyword.reach` guarantees `hasReach = true`. -/
theorem add_reach_hasReach (ks : Array KeywordAbility) :
    KeywordAbility.hasReach (KeywordAbility.add ks Keyword.reach) = true := by
  by_cases h : KeywordAbility.hasReach ks = true
  · rw [add_reach_of_hasReach h]; exact h
  · have hfalse : ks.contains Keyword.reach = false := Bool.eq_false_iff.mpr h
    rw [hasReach_iff_mem]
    unfold add
    simp only [reach_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasReach = true` iff `ks` already had reach or
`k = Keyword.reach`. -/
theorem add_hasReach_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasReach (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasReach ks = true ∨ k = Keyword.reach := by
  rw [hasReach_iff_mem, hasReach_iff_mem]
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
      · exact (hasReach_iff_mem ks).mp hcont

/-- CR 702.17c: Merging two reach instances deduplicates to a single instance. -/
theorem merge_reach_dup :
    KeywordAbility.merge #[Keyword.reach] #[Keyword.reach] = #[Keyword.reach] := by
  have hreach : KeywordAbility.hasReach #[Keyword.reach] = true :=
    (hasReach_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_reach_of_hasReach hreach]

/-- CR 702.17c: Merging `#[Keyword.reach]` into an array that already has reach is a no-op. -/
theorem merge_reach_of_hasReach {ks : Array KeywordAbility}
    (h : KeywordAbility.hasReach ks = true) :
    KeywordAbility.merge ks #[Keyword.reach] = ks := by
  unfold merge
  simp [add_reach_of_hasReach h]

private theorem foldl_add_hasReach_iff (xs : List KeywordAbility) (a : Array KeywordAbility) :
    KeywordAbility.hasReach (xs.foldl add a) = true ↔
      KeywordAbility.hasReach a = true ∨ Keyword.reach ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasReach_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has reach iff either input array has reach. -/
theorem merge_hasReach_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasReach (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasReach a = true ∨ KeywordAbility.hasReach b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasReach_iff, Array.mem_toList_iff, ← hasReach_iff_mem]

/-- CR 702.17c: Adding `Keyword.reach` to an array with at most one reach instance produces
exactly one reach instance (never two). -/
theorem countSimple_add_reach_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .reach ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.reach) .reach = 1 := by
  by_cases h : KeywordAbility.hasReach ks = true
  · rw [add_reach_of_hasReach h]
    have hpos := countSimple_reach_pos_of_hasReach h
    omega
  · have hfalse : KeywordAbility.hasReach ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_reach_eq_zero_of_not_hasReach hfalse
    have hcont : ks.contains Keyword.reach = false := hfalse
    unfold add
    simp only [reach_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_reach_push, hz]
    have hbeq : (Keyword.reach == Keyword.reach) = true := rfl
    simp [hbeq]

/-- CR 702.17c: Adding any keyword `k` to an array with at most one reach instance preserves
`countSimple ... .reach ≤ 1`. -/
theorem countSimple_add_reach_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .reach ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .reach ≤ 1 := by
  by_cases hk : (k == Keyword.reach) = true
  · have heq : k = Keyword.reach := (keyword_beq_reach_iff k).mp hk
    subst heq
    rw [countSimple_add_reach_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_reach_push]
      have hkF : (k == Keyword.reach) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.17c: Merging any keyword array `b` (even containing repeated reach entries) into an
array `a` with at most one reach instance never exceeds one reach instance. -/
theorem countSimple_merge_reach_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .reach ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .reach ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_reach_le_one a k hle)

private theorem foldl_merge_hasReach_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasReach (xss.foldl merge acc) = true ↔
      KeywordAbility.hasReach acc = true ∨ ∃ ks ∈ xss, KeywordAbility.hasReach ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasReach_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hreach⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hreach⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hreach⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hreach)
      · exact Or.inr ⟨ys, hys, hreach⟩

/-- `KeywordAbility.mergeAll kss` has reach iff some input array in `kss` has reach. -/
theorem mergeAll_hasReach_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasReach (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasReach ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasReach_iff]
  have hempty : KeywordAbility.hasReach #[] = false := by
    simp [KeywordAbility.hasReach, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.17c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.reach` instance, regardless of how many reach entries appear across `kss`. -/
theorem countSimple_mergeAll_reach_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .reach ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .reach ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .reach ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_reach_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.17a / 113.7a: `EventObject.hasSimpleKeyword o .reach` agrees with
`KeywordAbility.hasReach` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_reach_eq_hasReach (o : EventObject) :
    o.hasSimpleKeyword .reach = KeywordAbility.hasReach o.keywords := rfl

/-- CR 702.17a / 113.7a: `EventObject.hasSimpleKeyword o .reach = true` if and only if
`Keyword.reach ∈ o.keywords`. -/
theorem hasSimpleKeyword_reach_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .reach = true ↔ Keyword.reach ∈ o.keywords :=
  KeywordAbility.hasReach_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Reach Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.17a: Canonical Oracle name of `CounterKind.reach`. -/
theorem reach_oracleName : CounterKind.reach.oracleName = "reach" := rfl

/-- CR 122.1b / 702.17a: A reach counter grants `Keyword.reach`. -/
theorem reach_grantedKeyword? :
    CounterKind.reach.grantedKeyword? = some Keyword.reach := rfl

/-- CR 122.1b: Only `CounterKind.reach` grants `Keyword.reach` among all counter kinds. -/
theorem grantedKeyword?_eq_reach_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.reach ↔ k = .reach := by
  cases k <;> simp [grantedKeyword?, Keyword.reach]

/-- CR 122.1b: `(.reach, Keyword.reach)` is present in `CounterKind.keywordCounters`. -/
theorem reach_mem_keywordCounters :
    (CounterKind.reach, Keyword.reach) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?, Keyword.reach]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_reach {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasReach (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.reach ↔ p.1 = .reach) :
    KeywordAbility.hasReach
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasReach acc = true ∨
        ((.reach, Keyword.reach) ∈ entries ∧ 0 < o.status.counterCount .reach) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.reach ↔ q.1 = .reach :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.reach ↔ k = .reach := huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasReach_iff]
      by_cases hk : k = .reach
      · subst hk
        have hkw : kw = Keyword.reach := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasReach #[Keyword.reach] = true :=
          (KeywordAbility.hasReach_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.reach_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.reach := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.reach, Keyword.reach) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoReach : KeywordAbility.hasReach
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hreach
          rw [KeywordAbility.hasReach_iff_mem] at hreach
          split at hreach
          · exact hkw (Array.eq_of_mem_replicate hreach).symm
          · rw [← Array.mem_toList_iff] at hreach
            simp only [List.mem_singleton] at hreach
            exact hkw hreach.symm
        simp only [hnoReach, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .reach
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .reach) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.reach, Keyword.reach) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.17a: `keywordCounterAbilities o` grants `Keyword.reach` if and only if
`o` has at least one reach counter. -/
theorem keywordCounterAbilities_hasReach_iff (o : GameObject) :
    KeywordAbility.hasReach (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .reach := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .reach = 0 :=
      counterBag_count_eq_zero_of_isEmpty_reach hemp .reach
    simp [KeywordAbility.hasReach, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 = Keyword.reach ↔ p.1 = .reach := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.reach])
    rw [foldl_keywordCounters_hasReach o CounterKind.keywordCounters.toList #[] huniq]
    have hmem : (CounterKind.reach, Keyword.reach) ∈ CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.reach_mem_keywordCounters
    simp [KeywordAbility.hasReach, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.17c: Regardless of how many reach counters are on `o`,
`keywordCounterAbilities o` contains `1` reach instance when `o` has at least one reach
counter and `0` otherwise. -/
theorem keywordCounterAbilities_reach_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .reach =
      if 0 < o.status.counterCount .reach then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .reach ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .reach ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .reach ≤ 1 by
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
        · exact KeywordAbility.countSimple_merge_reach_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .reach
  · simp only [hpos, ↓reduceIte]
    have hreach : KeywordAbility.hasReach (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasReach_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .reach :=
      (KeywordAbility.countSimple_reach_pos_iff _).mpr hreach
    omega
  · simp only [hpos, ↓reduceIte]
    have hreach : KeywordAbility.hasReach (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr (fun h => hpos ((keywordCounterAbilities_hasReach_iff o).mp h))
    exact countSimple_reach_eq_zero_of_not_hasReach hreach

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.17a: Reach functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_reach (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.reach = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.17a: Any multiplicity of `Keyword.reach` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_reach_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.reach) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepReach (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem hasReach_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasReach (a.push k) =
      (KeywordAbility.hasReach a || (k == Keyword.reach)) := by
  rw [hasReach_eq_any_list, hasReach_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepReach_hasReach (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasReach (resolveProtStepReach src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasReach acc || (k == Keyword.reach)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasReach
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasReach a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasReach_push]
        change (KeywordAbility.hasReach a || false) = KeywordAbility.hasReach a
        exact Bool.or_false _
  unfold resolveProtStepReach
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.reach) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasReach_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasReach_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasReach_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasReach_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasReach_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasReach_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasReach_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasReach_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasReach_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasReach_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.reach) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasReach_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasReach_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasReach_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasReach_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasReach_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasReach_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasReach_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasReach_push]; exact Bool.or_false _
  | _ => exact hasReach_push acc _

private theorem resolveProtectionKeywords_foldl_hasReach (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasReach (ks.foldl (resolveProtStepReach src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasReach acc || ks.any (· == Keyword.reach)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepReach_hasReach, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.reach`. -/
theorem resolveProtectionKeywords_hasReach (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasReach (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasReach ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepReach src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasReach, hasReach_eq_any_list ks]
  have hempty : KeywordAbility.hasReach #[] = false := by
    simp [KeywordAbility.hasReach, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepReach_countSimple_reach (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (resolveProtStepReach src cmdId? dropUnchosen acc k) .reach =
      KeywordAbility.countSimple acc .reach +
        if (k == Keyword.reach) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) .reach =
        KeywordAbility.countSimple a .reach := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_reach_push]
        change KeywordAbility.countSimple a .reach + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepReach
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.reach) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_reach_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_reach_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_reach_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_reach_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.reach) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_reach_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_reach_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_reach_push]; exact Nat.add_zero _
  | _ => exact countSimple_reach_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_reach (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepReach src cmdId? dropUnchosen) acc) .reach =
      KeywordAbility.countSimple acc .reach +
        ks.foldl (fun n k => if k == Keyword.reach then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepReach_countSimple_reach]
    by_cases hk : (k == Keyword.reach) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countReach_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.reach`. -/
theorem resolveProtectionKeywords_countSimple_reach (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .reach =
      KeywordAbility.countSimple ks .reach := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepReach src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_reach]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.17a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded reach status. -/
theorem baseKeywordsWithCounters_lki_hasReach (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasReach (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasReach o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasReach o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.17a: A face-down masked non-LKI object has no printed reach in
`baseKeywordsWithCounters`; it has reach there iff it has a reach counter. -/
theorem baseKeywordsWithCounters_faceDown_hasReach_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasReach (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .reach := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasReach_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.17a: A face-up non-LKI object has reach in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has reach or it has a
reach counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasReach_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasReach (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasReach (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .reach := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasReach_iff, resolveProtectionKeywords_hasReach,
    keywordCounterAbilities_hasReach_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.hasReach_applyTextChanges]

/-- CR 113.7a / 702.17a: On an LKI snapshot, `Game.hasReach` evaluates directly to
`KeywordAbility.hasReach o.printed.keywords`. -/
theorem hasReach_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasReach o = KeywordAbility.hasReach o.printed.keywords := by
  unfold hasReach hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasReach o o.printed.keywords false

/-- CR 613.1f / 702.17a: `"loses all abilities"` (`AbilityRemoval.all`) removes reach. -/
theorem applyLayer6Removal_all_hasReach (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasReach (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasReach, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.17a: `"loses indestructible"` leaves reach untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasReach (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasReach (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasReach st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasReach_iff_mem, KeywordAbility.hasReach_iff_mem, Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.17a: `"loses [keywords]"` removes reach when `Keyword.reach ∈ ks`. -/
theorem applyLayer6Removal_loseReach_hasReach (isOnBf : Bool) (ks : Array KeywordAbility)
    (st : Layer6State) (hmem : Keyword.reach ∈ ks) :
    KeywordAbility.hasReach (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hreach
  rw [KeywordAbility.hasReach_iff_mem, Array.mem_filter] at hreach
  rcases hreach with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.reach (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.17a: `"loses [keywords]"` leaves reach untouched when
`Keyword.reach ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_reach (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.reach ∉ ks) :
    KeywordAbility.hasReach (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasReach st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasReach_iff_mem, KeywordAbility.hasReach_iff_mem, Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk =>
        have hsk : sk = .reach := (simpleKeyword_beq_reach_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.17c: Layer-6 ability removals never increase the count of reach instances. -/
theorem applyLayer6Removal_countSimple_reach_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .reach ≤
      KeywordAbility.countSimple st.kw .reach := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_reach_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_reach_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .reach ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.17a: Any Layer-6 entry whose `addKw` contains reach grants reach to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasReach_of_addReach (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasReach e.addKw = true) :
    KeywordAbility.hasReach (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasReach_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasReach_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasReach_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.17c: Applying any Layer-6 entry preserves the single-instance reach bound
`countSimple ... .reach ≤ 1`. -/
theorem applyLayer6Entry_countSimple_reach_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .reach ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .reach ≤
      1 := by
  have hbase : KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf e.rem cur).kw .reach ≤
      1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_reach_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_reach_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_reach_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_reach_le_one _ _ hbase

/-- CR 613.1f / 702.17a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasReach`. -/
theorem evalLayer6Fast_hasReach_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasReach (g.evalLayer6Fast o).kw =
      KeywordAbility.hasReach (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasReach (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed reach. -/
theorem mkLayer6InitState_masked_hasReach (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasReach
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasReach, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.17c: `mkLayer6InitState` produces at most as many reach instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_reach_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .reach ≤
      KeywordAbility.countSimple bc.keywords .reach := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_reach]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_reach]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.17c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of reach instances. -/
theorem finalizeLayer6State_countSimple_reach_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw .reach ≤
      KeywordAbility.countSimple st.kw .reach := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_reach_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_reach_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_reach_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.17c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .reach ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_reach_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .reach ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .reach ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_reach_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.17c: `runLayer6Entries` preserves `countSimple ... .reach ≤ 1` whenever
`initState` has at most one reach instance and `finalize` does not increase reach count. -/
theorem runLayer6Entries_countSimple_reach_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .reach ≤
      KeywordAbility.countSimple s.kw .reach)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .reach ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .reach ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_reach_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_reach_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.17c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one reach
instance on any object whose base card (or LKI snapshot) has at most one printed reach
instance (`hle`), regardless of reach counters, Auras, Equipment, static abilities, or
continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_reach_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .reach ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .reach ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .reach ≤
        1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_reach]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc : (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
          g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_reach_le_one
      · intro s
        exact finalizeLayer6State_countSimple_reach_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_reach_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.17c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.reach`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed reach instance
(`hle`). -/
theorem evalLayer6Fast_reach_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .reach ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .reach ≤ 1 :=
  evalLayer6Aux_countSimple_reach_le_one g false .full 2 o hle

/-- CR 702.17c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.reach` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed reach instance (`hle`). -/
theorem evalLayer6_reach_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .reach ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .reach ≤ 1 :=
  evalLayer6Aux_countSimple_reach_le_one g true .full 2 o hle

/-- CR 702.17c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.reach`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed reach instance
(`hle`). -/
theorem currentKeywords_reach_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .reach ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .reach ≤ 1 :=
  evalLayer6Aux_countSimple_reach_le_one g false .keywords 2 o hle

/-- CR 702.17c / 613.1f: Exact reach-instance count in `Game.currentKeywords g o` (`1` if
`g.hasReach o = true` and `0` if `g.hasReach o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed reach instance (`hle`). -/
theorem currentKeywords_reach_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .reach ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .reach =
      if g.hasReach o then 1 else 0 := by
  have hbound := currentKeywords_reach_count_le_one g o hle
  cases hreach : g.hasReach o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .reach :=
      (KeywordAbility.countSimple_reach_pos_iff _).mpr hreach
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_reach_eq_zero_of_not_hasReach hreach

/-! ### 5. CR 702.17a–b, CR 702.9a–b, CR 506.3 & CR 509.1b — Combat Blocking & Non-Flying Distinction (`Game.canBlock`) -/

/-- CR 702.17b / 702.9b: Any blocker with reach satisfies the CR 702.9b / 702.17b flying evasion
conjunct in `Game.canBlock`, regardless of whether `attacker` or `blocker` has flying. (Other
`Game.canBlock` checks — such as battlefield presence, defending-team control, untapped/unblocked
status, card-specific `creaturesWithoutFlyingCantBlock`, and other blocking restrictions/evasions —
still apply.) -/
theorem canBlock_reach_satisfies_flying_clause (g : Game) (blocker attacker : GameObject)
    (hreach : g.hasReach blocker = true) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hreach]

/-- CR 702.17b / 702.9b: A non-flying blocker with reach satisfies the flying evasion conjunct in
`Game.canBlock` against an attacking creature with flying. (Other `Game.canBlock` checks — such as
`creaturesWithoutFlyingCantBlock` and other blocking restrictions/evasions — still apply.) -/
theorem canBlock_reach_without_flying_satisfies_flying_clause (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false)
    (hreach : g.hasReach blocker = true) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hatk, hblkFly, hreach]

/-- CR 702.17b / 702.9b (exact characterization of reach's contribution): When `attacker` has
flying and `blocker` does not have flying, the CR 702.9b / 702.17b flying evasion conjunct in
`Game.canBlock` holds if and only if `blocker` has reach. (Other `Game.canBlock` checks —
including `creaturesWithoutFlyingCantBlock` and other blocking restrictions/evasions — still
apply.) -/
theorem canBlock_reach_clause_iff_of_flying_attacker_non_flying_blocker (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true ↔
      g.hasReach blocker = true := by
  simp [hatk, hblkFly]

/-- CR 702.17b / 702.9b / 509.1b: An attacking creature with flying can't be blocked by a creature
with neither flying nor reach. -/
theorem canBlock_false_of_flying_attacker_without_reach_and_flying (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false)
    (hblkReach : g.hasReach blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hblkFly, hblkReach]

/-- CR 702.17b / 702.9b / 509.1b (necessity): Every legal non-flying blocker of an attacking
creature with flying under `Game.canBlock` must have reach. -/
theorem canBlock_non_flying_blocker_of_flying_requires_reach (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false) :
    g.hasReach blocker = true := by
  cases hreach : g.hasReach blocker with
  | true => rfl
  | false =>
    exact absurd
      ((canBlock_false_of_flying_attacker_without_reach_and_flying g blocker attacker hatk hblkFly
        hreach) ▸ h)
      Bool.noConfusion

/-- CR 506.3 / 509.1b / 702.17b / 702.9b: Every legal non-flying blocker of an attacking creature
with flying under `Game.canBlock` is a creature (CR 506.3) with reach
(CR 702.17b / 702.9b / 509.1b). (Other `Game.canBlock` checks — such as battlefield presence,
defending-team control, untapped/unblocked status, card-specific `creaturesWithoutFlyingCantBlock`,
and other blocking restrictions/evasions — still apply.) -/
theorem canBlock_non_flying_blocker_of_flying_requires_creature_and_reach (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false) :
    g.isCreature blocker = true ∧ g.hasReach blocker = true := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  exact ⟨hcr,
    canBlock_non_flying_blocker_of_flying_requires_reach g blocker attacker h hatk hblkFly⟩

/-- CR 702.17a–b / 702.9b (reach is a static ability, not an evasion ability): When `attacker`
does not have flying, the CR 702.9b / 702.17b flying/reach conjunct in `Game.canBlock` holds
vacuously regardless of whether `attacker` or `blocker` has reach. (Other `Game.canBlock` checks —
such as other evasion abilities and card-specific static blocking restrictions — still apply.) -/
theorem canBlock_reach_clause_of_no_attacker_flying (g : Game) (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = false) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hatk]

/-- CR 702.17a / 702.9a / 509.1b (reach does not grant flying): Under an active
`"creatures without flying can't block"` restriction (`g.creaturesWithoutFlyingCantBlock = true`),
a blocker without flying cannot block (`g.canBlock blocker attacker = false`), even if it has
reach (`g.hasReach blocker` is unconstrained). -/
theorem canBlock_false_of_creaturesWithoutFlyingCantBlock_without_flying (g : Game)
    (blocker attacker : GameObject)
    (hrule : g.creaturesWithoutFlyingCantBlock = true)
    (hblkFly : g.hasFlying blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hrule, hblkFly]

/-- CR 702.17a / 702.9a / 509.1b (reach is distinct from flying): A blocker without flying
satisfies the `"creatures with flying can't ... block"` restriction conjunct in `Game.canBlock`
even if it has reach (`g.hasReach blocker` is unconstrained). (Other `Game.canBlock` checks —
such as other blocking restrictions and evasions — still apply.) -/
theorem canBlock_leftoverFlyingRestriction_clause_of_no_flying_blocker (g : Game)
    (blocker attacker : GameObject)
    (hblkFly : g.hasFlying blocker = false) :
    (!(g.hasFlying blocker &&
      match g.controllerOf attacker with
      | some p => g.leftoverFlyingRestriction p
      | none => false)) = true := by
  simp [hblkFly]

end Game
end Mtg.Engine
