import Mtg.Engine.Game.Activation
import Mtg.Engine.Game.CastSpell
import Mtg.Engine.Proofs.LayersLayer6

/-!
# CR 702.61 Split Second Rule Proofs (`Mtg.Engine.Proofs.RulesSplitSecond`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.61 (Split second)** and its interactions with CR 101.2, CR 113.6,
CR 113.7a, CR 116.2b/f/h, CR 122.1b, CR 305.7, CR 601.3, CR 602.5, CR 605.1a,
CR 605.3a, CR 608.2g, CR 612.2 / 613.1c, CR 613.1a,f, CR 701.40b, CR 702.37e,
CR 702.62a, CR 702.143a, and CR 708.2a:

- **CR 702.61a** (static ability AST / canonical name / `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?` / tag matching / direct empty
  `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance / `EventObject.hasSimpleKeyword ... .splitSecond` LKI consistency)
- **CR 702.61c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .splitSecond ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_splitSecond_count_le_one` / `currentKeywords_splitSecond_count`
  whenever the base card or LKI snapshot has at most one printed split second
  instance)
- **CR 122.1b** (no keyword counter grants split second:
  `CounterKind.grantedKeyword?_ne_splitSecond`,
  `keywordCounterAbilities_hasSplitSecond_false`, and
  `keywordCounterAbilities_splitSecond_count_zero`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a** (zone-scope
  characterization in `keywordFunctionsInZone`, `resolveProtectionKeywords` and
  `baseKeywordsWithCounters` characterizations for LKI snapshots, face-down
  permanents, and face-up permanents, `hasSplitSecond_lkiSnapshot`,
  `mkLayer6InitState` masked/count bounds, `applyLayer6Removal` /
  `applyLayer6Entry` / `finalizeLayer6State` / `evalLayer6Loop` /
  `runLayer6Entries` / `evalLayer6Aux` split second semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.61a** (stack-only spell activation in `Game.splitSecondOnStack`,
  prohibition of spell casting across `canCastFrontFace`,
  `canCastMorphFaceDown`, `canCast`, `canCastBackFace`, `canCastSplitRight`,
  `canCastFused`, `canCastAdventure`, `castSpell`, and
  `mayCastFromLookedError`, prohibition of non-mana ability activation in
  `validateActivation`, `canActivate`, and `activateAbility`, and prohibition
  of CR 702.62a `suspendCard` because a player cannot begin casting the card)
- **CR 702.61b** (permitted exceptions while a spell with split second is on
  the stack: mana abilities remain activatable under `canActivateManaAbility`
  [CR 605.3a], turning a face-down Morph or manifested creature face up remains
  legal under `canActivate` and `activateAbility` [CR 116.2b / 702.37e /
  701.40b], foretelling a card from hand remains legal under `foretellCard`
  [CR 116.2h / 702.143a], and APNAP trigger stacking proceeds normally in
  `nextTriggerStackingPlayer?` [CR 603.3b / 101.4]).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.splitSecond` -/

private theorem simpleKeyword_beq_splitSecond_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.splitSecond) = true ↔ sk = .splitSecond := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem splitSecond_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.splitSecond == sk) = true ↔ sk = .splitSecond := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_splitSecond_iff (k : KeywordAbility) :
    (k == Keyword.splitSecond) = true ↔ k = Keyword.splitSecond := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.splitSecond) = true ↔
      KeywordAbility.simple sk = .simple .splitSecond
    rw [simpleKeyword_beq_splitSecond_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem splitSecond_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.splitSecond == k) = true ↔ k = Keyword.splitSecond := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.splitSecond == sk) = true ↔
      KeywordAbility.simple sk = .simple .splitSecond
    rw [splitSecond_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_splitSecond_symm (k : KeywordAbility) :
    (Keyword.splitSecond == k) = (k == Keyword.splitSecond) :=
  Bool.eq_iff_iff.mpr
    ((splitSecond_beq_keyword_iff k).trans (keyword_beq_splitSecond_iff k).symm)

private theorem list_countSplitSecond_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.splitSecond then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.splitSecond then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.splitSecond) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_splitSecond_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .splitSecond =
      KeywordAbility.countSimple ks .splitSecond +
        if (k == Keyword.splitSecond) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.splitSecond) = true
  · simp [Keyword.splitSecond] at hk ⊢
    simp [hk]
  · simp [Keyword.splitSecond] at hk ⊢
    simp [hk]

private theorem hasSplitSecond_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond ks = ks.toList.any (· == Keyword.splitSecond) := by
  unfold KeywordAbility.hasSplitSecond KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.splitSecond == x) =
      (fun x : KeywordAbility => x == Keyword.splitSecond) := by
    funext x
    exact keyword_beq_splitSecond_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countSplitSecond_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.splitSecond) = false) :
    xs.foldl (fun n k => if k == Keyword.splitSecond then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_splitSecond_eq_zero_of_not_hasSplitSecond
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSplitSecond ks = false) :
    KeywordAbility.countSimple ks .splitSecond = 0 := by
  rw [hasSplitSecond_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countSplitSecond_eq_zero_of_any_false h

private theorem list_countSplitSecond_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.splitSecond) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.splitSecond then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.splitSecond) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countSplitSecond_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.splitSecond) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_splitSecond_pos_of_hasSplitSecond {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSplitSecond ks = true) :
    0 < KeywordAbility.countSimple ks .splitSecond := by
  rw [hasSplitSecond_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countSplitSecond_pos_of_any_true h

private theorem list_filter_countSplitSecond_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.splitSecond then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.splitSecond then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.splitSecond) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countSplitSecond_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.splitSecond) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countSplitSecond_foldl (rest.filter p) 1, list_countSplitSecond_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_splitSecond_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .splitSecond ≤
      KeywordAbility.countSimple ks .splitSecond := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countSplitSecond_le ks.toList p

private theorem trimAscii_copy_eq_self_of_ends_non_ws (s : String)
    (hhead : ∀ c, s.toList.head? = some c → c.isWhitespace = false)
    (hlast : ∀ c, s.toList.getLast? = some c → c.isWhitespace = false) :
    s.trimAscii.copy = s := by
  have hstart : s.startsWith Char.isWhitespace = false := by
    rw [String.startsWith_bool_eq_head?]
    cases hl : s.toList.head? with
    | none => rfl
    | some c => simp [hhead c hl]
  have hend : s.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    cases hl : s.toList.getLast? with
    | none => rfl
    | some c => simp [hlast c hl]
  change (s.toSlice.trimAsciiStart.trimAsciiEnd).copy = s
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice, String.dropWhile_eq_toSlice hstart,
    String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

private theorem zone_beq_self_splitSecond (z : Zone) : (z == z) = true := by
  cases z with
  | battlefield | stack | exile | command | ante => rfl
  | library p | hand p | graveyard p | outside p =>
    cases p with
    | mk idx => exact beq_self_eq_true idx

private theorem ite_bool_false {α : Type} (a b : α) :
    (if false = true then a else b) = b := rfl

private theorem ite_bool_true {α : Type} (a b : α) :
    (if true = true then a else b) = a := rfl

/-! ### 1. CR 702.61a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.61a: Canonical Oracle text name of `SimpleKeyword.splitSecond`. -/
theorem splitSecond_oracleName : SimpleKeyword.splitSecond.oracleName = "split second" := rfl

/-- CR 702.61a: `SimpleKeyword.splitSecond` belongs to `SimpleKeyword.all`. -/
theorem splitSecond_mem_all : SimpleKeyword.splitSecond ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.61a: `SimpleKeyword.ofName?` parses `"split second"` to `some .splitSecond`. -/
theorem splitSecond_ofName? : SimpleKeyword.ofName? "split second" = some .splitSecond := by
  unfold SimpleKeyword.ofName?
  have htr : "split second".trimAscii.copy = "split second" :=
    trimAscii_copy_eq_self_of_ends_non_ws "split second" (by decide) (by decide)
  have hlow : "split second".map Char.toLower = "split second" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.61a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Split second"` to
`some .splitSecond`. -/
theorem splitSecond_ofName?_title :
    SimpleKeyword.ofName? "Split second" = some .splitSecond := by
  unfold SimpleKeyword.ofName?
  have htr : "Split second".trimAscii.copy = "Split second" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Split second" (by decide) (by decide)
  have hlow : "Split second".map Char.toLower = "split second" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.61c: Multiple instances of split second on the same spell are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem splitSecond_not_cumulative : SimpleKeyword.splitSecond.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.61a: Layer-3 text-changing effects leave `Keyword.splitSecond`
unchanged. -/
theorem applyTextChanges_splitSecond (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.splitSecond = Keyword.splitSecond := by
  change (if tcs.isEmpty then Keyword.splitSecond else _) = Keyword.splitSecond
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.61a: `KeywordAbility.ofSimpleName?` parses `"split second"` to
`some Keyword.splitSecond`. -/
theorem ofSimpleName?_splitSecond :
    KeywordAbility.ofSimpleName? "split second" = some Keyword.splitSecond := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "split second".trimAscii.copy = "split second" :=
    trimAscii_copy_eq_self_of_ends_non_ws "split second" (by decide) (by decide)
  have hlow : "split second".map Char.toLower = "split second" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.splitSecond_ofName?]
  rfl

/-- CR 702.61a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Split second"`
to `some Keyword.splitSecond`. -/
theorem ofSimpleName?_splitSecond_title :
    KeywordAbility.ofSimpleName? "Split second" = some Keyword.splitSecond := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Split second".trimAscii.copy = "Split second" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Split second" (by decide) (by decide)
  have hlow : "Split second".map Char.toLower = "split second" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.splitSecond_ofName?]
  rfl

/-- CR 702.61a: `Keyword.splitSecond` matches the simple keyword tag `.simple sk` if and only
if `sk = .splitSecond`. -/
theorem matchesTag_splitSecond_simple_iff (sk : SimpleKeyword) :
    Keyword.splitSecond.matchesTag (.simple sk) = true ↔ sk = .splitSecond := by
  change (SimpleKeyword.splitSecond == sk) = true ↔ sk = .splitSecond
  exact splitSecond_beq_simpleKeyword_iff sk

/-- CR 702.61a: `Keyword.splitSecond` never matches any parameterized keyword tag. -/
theorem matchesTag_splitSecond_param (pt : ParamKeywordTag) :
    Keyword.splitSecond.matchesTag (.param pt) = false := rfl

/-- CR 702.61a: Split second is a direct static ability with an empty `KeywordAbility.expand`
(no expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_splitSecond_empty :
    KeywordAbility.expand Keyword.splitSecond = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.61a: Layer-3 text-changing effects neither add nor remove split
second from any keyword array. -/
theorem hasSplitSecond_applyTextChanges (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasSplitSecond ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.splitSecond) =
        (k == Keyword.splitSecond) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.splitSecond) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasSplitSecond
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasSplitSecond ks
  split
  · rfl
  · rw [hasSplitSecond_eq_any_list, hasSplitSecond_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.splitSecond) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.splitSecond) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.61a: Layer-3 text-changing effects preserve the exact number of
split second instances in any keyword array. -/
theorem countSimple_applyTextChanges_splitSecond (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .splitSecond =
      KeywordAbility.countSimple ks .splitSecond := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.splitSecond) =
        (k == Keyword.splitSecond) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.splitSecond) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .splitSecond =
    KeywordAbility.countSimple ks .splitSecond
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.splitSecond) = true then n + 1 else n) =
        (if (k == Keyword.splitSecond) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.splitSecond) = true then n + 1 else n) =
        (fun n k =>
          if (k == Keyword.splitSecond) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.61c — Redundancy & Deduplication of Multiple Split Second Instances -/

/-- CR 702.61c: Multiple instances of split second on the same spell are redundant. -/
theorem splitSecond_not_cumulative : Keyword.splitSecond.isCumulative = false := rfl

/-- `KeywordAbility.hasSplitSecond ks = true` if and only if `Keyword.splitSecond ∈ ks`. -/
theorem hasSplitSecond_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond ks = true ↔ Keyword.splitSecond ∈ ks := by
  rw [hasSplitSecond_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_splitSecond_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.splitSecond, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .splitSecond` if and only if
`KeywordAbility.hasSplitSecond ks = true`. -/
theorem countSimple_splitSecond_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .splitSecond ↔ KeywordAbility.hasSplitSecond ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasSplitSecond ks with
    | true => rfl
    | false =>
      have hz := countSimple_splitSecond_eq_zero_of_not_hasSplitSecond h
      omega
  · exact countSimple_splitSecond_pos_of_hasSplitSecond

/-- CR 702.61c: Adding `Keyword.splitSecond` to a keyword array that already has split second
is a no-op. -/
theorem add_splitSecond_of_hasSplitSecond {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSplitSecond ks = true) :
    KeywordAbility.add ks Keyword.splitSecond = ks := by
  unfold add
  have hcont : ks.contains Keyword.splitSecond = true := h
  simp [splitSecond_not_cumulative, hcont]

/-- Adding `Keyword.splitSecond` guarantees `hasSplitSecond = true`. -/
theorem add_splitSecond_hasSplitSecond (ks : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond (KeywordAbility.add ks Keyword.splitSecond) = true := by
  by_cases h : KeywordAbility.hasSplitSecond ks = true
  · rw [add_splitSecond_of_hasSplitSecond h]; exact h
  · have hfalse : ks.contains Keyword.splitSecond = false := Bool.eq_false_iff.mpr h
    rw [hasSplitSecond_iff_mem]
    unfold add
    simp only [splitSecond_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasSplitSecond = true` iff `ks` already had split second or
`k = Keyword.splitSecond`. -/
theorem add_hasSplitSecond_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasSplitSecond (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasSplitSecond ks = true ∨ k = Keyword.splitSecond := by
  rw [hasSplitSecond_iff_mem, hasSplitSecond_iff_mem]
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
      · exact (hasSplitSecond_iff_mem ks).mp hcont

/-- CR 702.61c: Merging two split second instances deduplicates to a single instance. -/
theorem merge_splitSecond_dup :
    KeywordAbility.merge #[Keyword.splitSecond] #[Keyword.splitSecond] =
      #[Keyword.splitSecond] := by
  have hss : KeywordAbility.hasSplitSecond #[Keyword.splitSecond] = true :=
    (hasSplitSecond_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_splitSecond_of_hasSplitSecond hss]

/-- CR 702.61c: Merging `#[Keyword.splitSecond]` into an array that already has split second is
a no-op. -/
theorem merge_splitSecond_of_hasSplitSecond {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSplitSecond ks = true) :
    KeywordAbility.merge ks #[Keyword.splitSecond] = ks := by
  unfold merge
  simp [add_splitSecond_of_hasSplitSecond h]

private theorem foldl_add_hasSplitSecond_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond (xs.foldl add a) = true ↔
      KeywordAbility.hasSplitSecond a = true ∨ Keyword.splitSecond ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasSplitSecond_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has split second iff either input array has split second. -/
theorem merge_hasSplitSecond_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasSplitSecond a = true ∨ KeywordAbility.hasSplitSecond b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasSplitSecond_iff, Array.mem_toList_iff,
    ← hasSplitSecond_iff_mem]

/-- CR 702.61c: Adding `Keyword.splitSecond` to an array with at most one split second instance
produces exactly one split second instance (never two). -/
theorem countSimple_add_splitSecond_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .splitSecond ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.splitSecond) .splitSecond = 1 := by
  by_cases h : KeywordAbility.hasSplitSecond ks = true
  · rw [add_splitSecond_of_hasSplitSecond h]
    have hpos := countSimple_splitSecond_pos_of_hasSplitSecond h
    omega
  · have hfalse : KeywordAbility.hasSplitSecond ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_splitSecond_eq_zero_of_not_hasSplitSecond hfalse
    have hcont : ks.contains Keyword.splitSecond = false := hfalse
    unfold add
    simp only [splitSecond_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_splitSecond_push, hz]
    have hbeq : (Keyword.splitSecond == Keyword.splitSecond) = true := rfl
    simp [hbeq]

/-- CR 702.61c: Adding any keyword `k` to an array with at most one split second instance
preserves `countSimple ... .splitSecond ≤ 1`. -/
theorem countSimple_add_splitSecond_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .splitSecond ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .splitSecond ≤ 1 := by
  by_cases hk : (k == Keyword.splitSecond) = true
  · have heq : k = Keyword.splitSecond := (keyword_beq_splitSecond_iff k).mp hk
    subst heq
    rw [countSimple_add_splitSecond_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_splitSecond_push]
      have hkF : (k == Keyword.splitSecond) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.61c: Merging any keyword array `b` (even containing repeated split second entries)
into an array `a` with at most one split second instance never exceeds one split second
instance. -/
theorem countSimple_merge_splitSecond_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .splitSecond ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .splitSecond ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_splitSecond_le_one a k hle)

private theorem foldl_merge_hasSplitSecond_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond (xss.foldl merge acc) = true ↔
      KeywordAbility.hasSplitSecond acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasSplitSecond ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasSplitSecond_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hss⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hss⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hss⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hss)
      · exact Or.inr ⟨ys, hys, hss⟩

/-- `KeywordAbility.mergeAll kss` has split second iff some input array in `kss` has split
second. -/
theorem mergeAll_hasSplitSecond_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasSplitSecond (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasSplitSecond ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasSplitSecond_iff]
  have hempty : KeywordAbility.hasSplitSecond #[] = false := by
    simp [KeywordAbility.hasSplitSecond, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.61c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.splitSecond` instance, regardless of how many split second entries appear across
`kss`. -/
theorem countSimple_mergeAll_splitSecond_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .splitSecond ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .splitSecond ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .splitSecond ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_splitSecond_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.61a / 113.7a: `EventObject.hasSimpleKeyword o .splitSecond` agrees with
`KeywordAbility.hasSplitSecond` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_splitSecond_eq_hasSplitSecond (o : EventObject) :
    o.hasSimpleKeyword .splitSecond = KeywordAbility.hasSplitSecond o.keywords := rfl

/-- CR 702.61a / 113.7a: `EventObject.hasSimpleKeyword o .splitSecond = true` if and only if
`Keyword.splitSecond ∈ o.keywords`. -/
theorem hasSimpleKeyword_splitSecond_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .splitSecond = true ↔ Keyword.splitSecond ∈ o.keywords :=
  KeywordAbility.hasSplitSecond_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — No Split Second Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.splitSecond`. -/
theorem grantedKeyword?_ne_splitSecond (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.splitSecond := by
  cases k <;> simp [grantedKeyword?, Keyword.splitSecond]

end CounterKind

namespace Game

private theorem foldl_keywordCounters_hasSplitSecond_false (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (hnone : ∀ p ∈ entries, p.2 ≠ Keyword.splitSecond)
    (hacc : KeywordAbility.hasSplitSecond acc = false) :
    KeywordAbility.hasSplitSecond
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
    have hrest : ∀ q ∈ rest, q.2 ≠ Keyword.splitSecond :=
      fun q hq => hnone q (List.mem_cons_of_mem _ hq)
    have hkw : kw ≠ Keyword.splitSecond := hnone (k, kw) List.mem_cons_self
    simp only [List.foldl_cons]
    apply ih _ hrest
    split
    · apply Bool.eq_false_iff.mpr
      intro hmem
      rw [KeywordAbility.merge_hasSplitSecond_iff] at hmem
      rcases hmem with haccT | hkwArr
      · exact Bool.noConfusion (hacc.symm.trans haccT)
      · rw [KeywordAbility.hasSplitSecond_iff_mem] at hkwArr
        split at hkwArr
        · exact hkw (Array.eq_of_mem_replicate hkwArr).symm
        · rw [← Array.mem_toList_iff] at hkwArr
          simp only [List.mem_singleton] at hkwArr
          exact hkw hkwArr.symm
    · exact hacc

/-- CR 122.1b / 702.61a: Keyword counters on `o` never grant `Keyword.splitSecond`. -/
theorem keywordCounterAbilities_hasSplitSecond_false (o : GameObject) :
    KeywordAbility.hasSplitSecond (keywordCounterAbilities o) = false := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.hasSplitSecond, KeywordAbility.hasSimple]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnone : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.splitSecond := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp [hgk] at hmap
        subst hmap
        intro heq
        exact CounterKind.grantedKeyword?_ne_splitSecond k (hgk.trans (congrArg some heq))
    exact foldl_keywordCounters_hasSplitSecond_false o CounterKind.keywordCounters.toList #[]
      hnone (by simp [KeywordAbility.hasSplitSecond, KeywordAbility.hasSimple])

/-- CR 122.1b / 702.61c: `keywordCounterAbilities o` always contains zero `Keyword.splitSecond`
instances. -/
theorem keywordCounterAbilities_splitSecond_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .splitSecond = 0 :=
  countSimple_splitSecond_eq_zero_of_not_hasSplitSecond
    (keywordCounterAbilities_hasSplitSecond_false o)

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.61a / 702.178b: Among non-battlefield zones, `keywordFunctionsInZone`
enables `Keyword.splitSecond` strictly on the stack (`zk = .stack`), while returning `true` for
`.battlefield` as the general battlefield-zone default. Runtime Split Second enforcement in
`Game.splitSecondOnStack` restricts the lock strictly to spells on `g.stack` per CR 702.61a. -/
theorem keywordFunctionsInZone_splitSecond_iff (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.splitSecond = true ↔
      zk = .battlefield ∨ zk = .stack := by
  cases zk <;> decide

/-- CR 113.6 / 702.61a / 702.178b: `Keyword.splitSecond` functions on the stack in
`keywordFunctionsInZone`. -/
theorem keywordFunctionsInZone_splitSecond_stack :
    keywordFunctionsInZone .stack Keyword.splitSecond = true := rfl

/-- CR 113.6 / 702.61a / 702.178b: `Keyword.splitSecond` does not function in non-stack
off-battlefield zones (`hand`, `graveyard`, `library`, `exile`, `command`, `ante`, `outside`). -/
theorem keywordFunctionsInZone_splitSecond_offStack_offBattlefield (zk : ZoneKind)
    (hbf : zk ≠ .battlefield) (hst : zk ≠ .stack) :
    keywordFunctionsInZone zk Keyword.splitSecond = false := by
  cases zk with
  | battlefield => exact absurd rfl hbf
  | stack => exact absurd rfl hst
  | hand | graveyard | library | exile | command | ante | outside => rfl

/-- CR 702.61a: Any multiplicity of `Keyword.splitSecond` expands to zero triggered abilities
in `expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_splitSecond_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.splitSecond) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepSplitSecond (src : GameObject) (cmdId? : Option ColorSet)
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
    | none =>
      if dropUnchosen then acc else acc.push (.hexproof (some (.subtype .chosenOnSource)))
  | other => acc.push other

private theorem hasSplitSecond_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasSplitSecond (a.push k) =
      (KeywordAbility.hasSplitSecond a || (k == Keyword.splitSecond)) := by
  rw [hasSplitSecond_eq_any_list, hasSplitSecond_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepSplitSecond_hasSplitSecond (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasSplitSecond (resolveProtStepSplitSecond src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasSplitSecond acc || (k == Keyword.splitSecond)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasSplitSecond
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasSplitSecond a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasSplitSecond_push]
        change (KeywordAbility.hasSplitSecond a || false) = KeywordAbility.hasSplitSecond a
        exact Bool.or_false _
  unfold resolveProtStepSplitSecond
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.splitSecond) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasSplitSecond_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasSplitSecond_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasSplitSecond_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasSplitSecond_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.splitSecond) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasSplitSecond_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasSplitSecond_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasSplitSecond_push]; exact Bool.or_false _
  | _ => exact hasSplitSecond_push acc _

private theorem resolveProtectionKeywords_foldl_hasSplitSecond (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond
      (ks.foldl (resolveProtStepSplitSecond src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasSplitSecond acc || ks.any (· == Keyword.splitSecond)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepSplitSecond_hasSplitSecond, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.splitSecond`. -/
theorem resolveProtectionKeywords_hasSplitSecond (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasSplitSecond (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasSplitSecond ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepSplitSecond src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasSplitSecond, hasSplitSecond_eq_any_list ks]
  have hempty : KeywordAbility.hasSplitSecond #[] = false := by
    simp [KeywordAbility.hasSplitSecond, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepSplitSecond_countSimple_splitSecond (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
      (resolveProtStepSplitSecond src cmdId? dropUnchosen acc k) .splitSecond =
      KeywordAbility.countSimple acc .splitSecond +
        if (k == Keyword.splitSecond) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .splitSecond =
        KeywordAbility.countSimple a .splitSecond := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_splitSecond_push]
        change KeywordAbility.countSimple a .splitSecond + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepSplitSecond
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.splitSecond) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_splitSecond_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_splitSecond_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_splitSecond_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_splitSecond_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.splitSecond) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_splitSecond_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_splitSecond_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_splitSecond_push]; exact Nat.add_zero _
  | _ => exact countSimple_splitSecond_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_splitSecond (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
      (ks.foldl (resolveProtStepSplitSecond src cmdId? dropUnchosen) acc) .splitSecond =
      KeywordAbility.countSimple acc .splitSecond +
        ks.foldl (fun n k => if k == Keyword.splitSecond then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepSplitSecond_countSimple_splitSecond]
    by_cases hk : (k == Keyword.splitSecond) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countSplitSecond_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.splitSecond`. -/
theorem resolveProtectionKeywords_countSimple_splitSecond (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
        .splitSecond =
      KeywordAbility.countSimple ks .splitSecond := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepSplitSecond src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_splitSecond]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.61a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded split second status. -/
theorem baseKeywordsWithCounters_lki_hasSplitSecond (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasSplitSecond (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasSplitSecond o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasSplitSecond o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.61a: A face-down masked non-LKI object has no split second in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants split
second). -/
theorem baseKeywordsWithCounters_faceDown_hasSplitSecond (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasSplitSecond (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasSplitSecond_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.61a: A face-up non-LKI object has split second in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has split second
(regardless of Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasSplitSecond (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasSplitSecond (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasSplitSecond (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasSplitSecond_iff, resolveProtectionKeywords_hasSplitSecond,
    keywordCounterAbilities_hasSplitSecond_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasSplitSecond_applyTextChanges, or_false]

/-- CR 113.7a / 702.61a: On an LKI snapshot, `Game.hasSplitSecond` evaluates directly to
`KeywordAbility.hasSplitSecond o.printed.keywords`. -/
theorem hasSplitSecond_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasSplitSecond o = KeywordAbility.hasSplitSecond o.printed.keywords := by
  unfold hasSplitSecond hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasSplitSecond o o.printed.keywords false

/-- CR 613.1f / 702.61a: `"loses all abilities"` (`AbilityRemoval.all`) removes split
second. -/
theorem applyLayer6Removal_all_hasSplitSecond (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasSplitSecond (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasSplitSecond, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.61a: `"loses indestructible"` leaves split second untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasSplitSecond (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasSplitSecond (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasSplitSecond st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasSplitSecond_iff_mem, KeywordAbility.hasSplitSecond_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.61a: `"loses [keywords]"` removes split second when
`Keyword.splitSecond ∈ ks`. -/
theorem applyLayer6Removal_loseSplitSecond_hasSplitSecond (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.splitSecond ∈ ks) :
    KeywordAbility.hasSplitSecond
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hss
  rw [KeywordAbility.hasSplitSecond_iff_mem, Array.mem_filter] at hss
  rcases hss with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.splitSecond (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.61a: `"loses [keywords]"` leaves split second untouched when
`Keyword.splitSecond ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_splitSecond (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.splitSecond ∉ ks) :
    KeywordAbility.hasSplitSecond
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasSplitSecond st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasSplitSecond_iff_mem, KeywordAbility.hasSplitSecond_iff_mem,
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
        have hsk : sk = .splitSecond := (simpleKeyword_beq_splitSecond_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.61c: Layer-6 ability removals never increase the count of split second
instances. -/
theorem applyLayer6Removal_countSimple_splitSecond_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .splitSecond ≤
      KeywordAbility.countSimple st.kw .splitSecond := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_splitSecond_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_splitSecond_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .splitSecond ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.61a: Any Layer-6 entry whose `addKw` contains split second grants split
second to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasSplitSecond_of_addSplitSecond (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasSplitSecond e.addKw = true) :
    KeywordAbility.hasSplitSecond (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasSplitSecond_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasSplitSecond_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasSplitSecond_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.61c: Applying any Layer-6 entry preserves the single-instance split second
bound `countSimple ... .splitSecond ≤ 1`. -/
theorem applyLayer6Entry_countSimple_splitSecond_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .splitSecond ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw
        .splitSecond ≤ 1 := by
  have hbase :
      KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf e.rem cur).kw
        .splitSecond ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_splitSecond_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_splitSecond_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_splitSecond_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_splitSecond_le_one _ _ hbase

/-- CR 613.1f / 702.61a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasSplitSecond`. -/
theorem evalLayer6Fast_hasSplitSecond_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasSplitSecond (g.evalLayer6Fast o).kw =
      KeywordAbility.hasSplitSecond (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasSplitSecond (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed split second. -/
theorem mkLayer6InitState_masked_hasSplitSecond (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasSplitSecond
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasSplitSecond, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.61c: `mkLayer6InitState` produces at most as many split second instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_splitSecond_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .splitSecond ≤
      KeywordAbility.countSimple bc.keywords .splitSecond := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_splitSecond]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_splitSecond]
        exact Nat.le_refl _

/-- CR 613.1f / 702.61c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of split second instances. -/
theorem finalizeLayer6State_countSimple_splitSecond_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      .splitSecond ≤
      KeywordAbility.countSimple st.kw .splitSecond := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_splitSecond_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_splitSecond_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_splitSecond_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.61c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .splitSecond ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_splitSecond_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .splitSecond ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .splitSecond ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_splitSecond_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.61c: `runLayer6Entries` preserves `countSimple ... .splitSecond ≤ 1`
whenever `initState` has at most one split second instance and `finalize` does not increase
split second count. -/
theorem runLayer6Entries_countSimple_splitSecond_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .splitSecond ≤
      KeywordAbility.countSimple s.kw .splitSecond)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .splitSecond ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .splitSecond ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_splitSecond_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_splitSecond_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.61c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one split
second instance on any object whose base card (or LKI snapshot) has at most one printed split
second instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous
effects in `g`. -/
theorem evalLayer6Aux_countSimple_splitSecond_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .splitSecond ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .splitSecond ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .splitSecond ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_splitSecond]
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
      apply runLayer6Entries_countSimple_splitSecond_le_one
      · intro s
        exact finalizeLayer6State_countSimple_splitSecond_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_splitSecond_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.61c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.splitSecond`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed split second
instance (`hle`). -/
theorem evalLayer6Fast_splitSecond_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .splitSecond ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .splitSecond ≤ 1 :=
  evalLayer6Aux_countSimple_splitSecond_le_one g false .full 2 o hle

/-- CR 702.61c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.splitSecond`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed split second
instance (`hle`). -/
theorem evalLayer6_splitSecond_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .splitSecond ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .splitSecond ≤ 1 :=
  evalLayer6Aux_countSimple_splitSecond_le_one g true .full 2 o hle

/-- CR 702.61c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.splitSecond`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed split second
instance (`hle`). -/
theorem currentKeywords_splitSecond_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .splitSecond ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .splitSecond ≤ 1 :=
  evalLayer6Aux_countSimple_splitSecond_le_one g false .keywords 2 o hle

/-- CR 702.61c / 613.1f: Exact split second instance count in `Game.currentKeywords g o` (`1`
if `g.hasSplitSecond o = true` and `0` if `g.hasSplitSecond o = false`) whenever `o`'s base
card (or LKI snapshot) has at most one printed split second instance (`hle`). -/
theorem currentKeywords_splitSecond_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .splitSecond ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .splitSecond =
      if g.hasSplitSecond o then 1 else 0 := by
  have hbound := currentKeywords_splitSecond_count_le_one g o hle
  cases hss : g.hasSplitSecond o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .splitSecond :=
      (KeywordAbility.countSimple_splitSecond_pos_iff _).mpr hss
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_splitSecond_eq_zero_of_not_hasSplitSecond hss

/-! ### 5. CR 702.61a — Stack-Only Spell Detection (`Game.splitSecondOnStack`) -/

/-- CR 702.61a (exact characterization): `Game.splitSecondOnStack g = true` if and only if
there is a stack entry `e ∈ g.stack` whose live object `o` is a spell (`o.abilityEffect = none`
and `o.triggeredAbility = none`) with split second (`g.hasSplitSecond o = true`). -/
theorem splitSecondOnStack_iff (g : Game) :
    g.splitSecondOnStack = true ↔
      ∃ e ∈ g.stack, ∃ o,
        g.findObject? e.objectId = some o ∧
          o.abilityEffect = none ∧
          o.triggeredAbility = none ∧
          g.hasSplitSecond o = true := by
  unfold splitSecondOnStack
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨e, hmem, hcond⟩
    cases hfind : g.findObject? e.objectId with
    | none => simp [hfind] at hcond
    | some o =>
      simp only [hfind, Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
      exact ⟨e, Array.mem_toList_iff.mp hmem, o, hfind, hcond.1.1, hcond.1.2, hcond.2⟩
  · rintro ⟨e, hmem, o, hfind, hab, htrig, hss⟩
    refine ⟨e, Array.mem_toList_iff.mpr hmem, ?_⟩
    simp [hfind, hab, htrig, hss]

/-- CR 702.61a (sufficiency): Any spell on `g.stack` with `g.hasSplitSecond o = true` makes
`Game.splitSecondOnStack g = true`. -/
theorem splitSecondOnStack_of_spell (g : Game) (e : StackEntry) (o : GameObject)
    (hmem : e ∈ g.stack)
    (hfind : g.findObject? e.objectId = some o)
    (hab : o.abilityEffect = none)
    (htrig : o.triggeredAbility = none)
    (hss : g.hasSplitSecond o = true) :
    g.splitSecondOnStack = true :=
  (splitSecondOnStack_iff g).mpr ⟨e, hmem, o, hfind, hab, htrig, hss⟩

/-- CR 702.61a: Whenever `g.stack` is empty, `Game.splitSecondOnStack g = false` (split second
functions only while a spell with split second is on the stack, not in hand, library, graveyard,
exile, command, or on the battlefield). -/
theorem splitSecondOnStack_false_of_empty_stack (g : Game) (hemp : g.stack.isEmpty = true) :
    g.splitSecondOnStack = false := by
  have hsz : g.stack.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : g.stack = #[] := Array.eq_empty_of_size_eq_zero hsz
  unfold splitSecondOnStack
  rw [hnil]
  simp

/-- CR 702.61a: If `Game.splitSecondOnStack g = true`, then `g.stack` is non-empty. -/
theorem stack_not_empty_of_splitSecondOnStack (g : Game)
    (hss : g.splitSecondOnStack = true) :
    g.stack.isEmpty = false := by
  cases hemp : g.stack.isEmpty with
  | false => rfl
  | true =>
    exact absurd ((splitSecondOnStack_false_of_empty_stack g hemp) ▸ hss) Bool.noConfusion

/-- CR 702.61a: Stack entries that represent activated or triggered abilities (rather than
spells) never activate `Game.splitSecondOnStack`. -/
theorem splitSecondOnStack_false_of_all_abilities (g : Game)
    (h : ∀ e ∈ g.stack, ∀ o, g.findObject? e.objectId = some o →
      o.abilityEffect.isSome = true ∨ o.triggeredAbility.isSome = true) :
    g.splitSecondOnStack = false := by
  apply Bool.eq_false_iff.mpr
  intro hss
  rcases (splitSecondOnStack_iff g).mp hss with ⟨e, hmem, o, hfind, hab, htrig, _⟩
  rcases h e hmem o hfind with h1 | h2
  · rw [hab] at h1; exact Bool.noConfusion h1
  · rw [htrig] at h2; exact Bool.noConfusion h2

/-- CR 702.61a: If no object currently on `g.stack` has split second, then
`Game.splitSecondOnStack g = false`. -/
theorem splitSecondOnStack_false_of_no_splitSecond_on_stack (g : Game)
    (h : ∀ e ∈ g.stack, ∀ o, g.findObject? e.objectId = some o → g.hasSplitSecond o = false) :
    g.splitSecondOnStack = false := by
  apply Bool.eq_false_iff.mpr
  intro hss
  rcases (splitSecondOnStack_iff g).mp hss with ⟨e, hmem, o, hfind, _, _, hhas⟩
  exact Bool.noConfusion ((h e hmem o hfind).symm.trans hhas)

/-! ### 6. CR 702.61a — Blocking Spell Casting & Non-Mana Ability Activation -/

/-- CR 702.61a / 601.3: While a spell with split second is on the stack, `Game.canCastFrontFace`
rejects casting any spell. -/
theorem canCastFrontFace_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (hss : g.splitSecondOnStack = true) :
    g.canCastFrontFace p o = false := by
  unfold canCastFrontFace
  simp [hss]

/-- CR 702.61a / 601.3 / 702.37a: While a spell with split second is on the stack,
`Game.canCastMorphFaceDown` rejects casting a spell face down via Morph. -/
theorem canCastMorphFaceDown_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (hss : g.splitSecondOnStack = true) :
    g.canCastMorphFaceDown p o = false := by
  unfold canCastMorphFaceDown
  simp [hss]

/-- CR 702.61a / 601.3: While a spell with split second is on the stack, `Game.canCast`
rejects casting any spell (front face or face-down Morph). -/
theorem canCast_false_of_splitSecondOnStack (g : Game) (p : PlayerId) (o : GameObject)
    (hss : g.splitSecondOnStack = true) :
    g.canCast p o = false := by
  unfold canCast
  rw [canCastFrontFace_false_of_splitSecondOnStack g p o hss,
    canCastMorphFaceDown_false_of_splitSecondOnStack g p o hss]
  rfl

/-- CR 702.61a / 712.8b: While a spell with split second is on the stack, `Game.canCastBackFace`
rejects casting the back face of a modal double-faced card. -/
theorem canCastBackFace_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (hss : g.splitSecondOnStack = true) :
    g.canCastBackFace p o = false := by
  unfold canCastBackFace
  cases g.modalBackFaceCardDef? o with
  | none => rfl
  | some backFace => exact canCastFrontFace_false_of_splitSecondOnStack g p _ hss

/-- CR 702.61a / 709.3a: While a spell with split second is on the stack,
`Game.canCastSplitRight` rejects casting the right half of a split card. -/
theorem canCastSplitRight_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (hss : g.splitSecondOnStack = true) :
    g.canCastSplitRight p o = false := by
  unfold canCastSplitRight
  cases (g.baseCard o).rightSplitCardDef? with
  | none => rfl
  | some rightFace => exact canCastFrontFace_false_of_splitSecondOnStack g p _ hss

/-- CR 702.61a / 702.102a: While a spell with split second is on the stack, `Game.canCastFused`
rejects casting a fused split card. -/
theorem canCastFused_false_of_splitSecondOnStack (g : Game) (p : PlayerId) (o : GameObject)
    (hss : g.splitSecondOnStack = true) :
    g.canCastFused p o = false := by
  unfold canCastFused
  split
  · rfl
  · cases fusedCardDef? (g.baseCard o) with
    | none => rfl
    | some fusedFace => exact canCastFrontFace_false_of_splitSecondOnStack g p _ hss

/-- CR 702.61a / 716.3: While a spell with split second is on the stack,
`Game.canCastAdventure` rejects casting an Adventure spell. -/
theorem canCastAdventure_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (hss : g.splitSecondOnStack = true) :
    g.canCastAdventure p o = false := by
  unfold canCastAdventure
  cases (g.baseCard o).adventure with
  | none => rfl
  | some adv => simp [hss]

/-- CR 702.61a / 601.2: While a spell with split second is on the stack, `Game.castSpell`
rejects casting any spell across all face/split/alternative-cast modes. -/
theorem castSpell_not_ok_of_splitSecondOnStack (g : Game) (p : PlayerId) (id : ObjectId)
    (asAdventure : Bool := false) (sneakAttacker : Option ObjectId := none)
    (beamMeUpCreature : Option ObjectId := none) (asBackFace : Bool := false)
    (asSplitRight : Bool := false) (asFused : Bool := false)
    (hss : g.splitSecondOnStack = true) :
    (g.castSpell p id asAdventure sneakAttacker beamMeUpCreature asBackFace asSplitRight
      asFused).isOk = false := by
  cases hp : g.hasPriority p with
  | false =>
    delta castSpell
    simp only [hp, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind, Except.isOk, Except.toBool]
  | true =>
    cases hcant : g.cantCastSpellsThisTurn p with
    | true =>
      delta castSpell
      simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcant,
        throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
        Except.isOk, Except.toBool]
    | false =>
      delta castSpell
      simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcant, hss,
        throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
        Except.isOk, Except.toBool]

/-- CR 702.61a / 601.2: When `p` has priority and is not prevented from casting spells this
turn, `Game.castSpell` fails with the CR 702.61a split second error whenever
`g.splitSecondOnStack = true`. -/
theorem castSpell_err_of_splitSecondOnStack (g : Game) (p : PlayerId) (id : ObjectId)
    (asAdventure : Bool := false) (sneakAttacker : Option ObjectId := none)
    (beamMeUpCreature : Option ObjectId := none) (asBackFace : Bool := false)
    (asSplitRight : Bool := false) (asFused : Bool := false)
    (hprio : g.hasPriority p = true)
    (hcan : g.cantCastSpellsThisTurn p = false)
    (hss : g.splitSecondOnStack = true) :
    g.castSpell p id asAdventure sneakAttacker beamMeUpCreature asBackFace asSplitRight
        asFused =
      .error "A spell with split second is on the stack (CR 702.61a)" := by
  delta castSpell
  simp only [hprio, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcan, hss,
    throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- CR 702.61a / 608.2g: While a spell with split second is on the stack,
`Game.mayCastFromLookedError` always returns an error (`isSome = true`), blocking mid-resolution
looked-card casting. -/
theorem mayCastFromLookedError_isSome_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (ids : Array ObjectId) (maxMv : Int) (id : ObjectId)
    (hss : g.splitSecondOnStack = true) :
    (g.mayCastFromLookedError p ids maxMv id).isSome = true := by
  cases hmem : ids.contains id with
  | false =>
    unfold mayCastFromLookedError
    simp only [hmem, Bool.not_false, ↓reduceIte, Option.isSome_some]
  | true =>
    cases hcant : g.cantCastSpellsThisTurn p with
    | true =>
      unfold mayCastFromLookedError
      simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcant, Option.isSome_some]
    | false =>
      cases hzone : g.cantCastFromZoneByRule p .library with
      | true =>
        unfold mayCastFromLookedError
        simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcant, hzone,
          Option.isSome_some]
      | false =>
        unfold mayCastFromLookedError
        simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcant, hzone, hss,
          Option.isSome_some]

/-- CR 702.61a / 608.2g: When `id` is among the looked cards and casting from library is not
otherwise blocked, `Game.mayCastFromLookedError` returns the CR 702.61a split second error
whenever `g.splitSecondOnStack = true`. -/
theorem mayCastFromLookedError_eq_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (ids : Array ObjectId) (maxMv : Int) (id : ObjectId)
    (hmem : ids.contains id = true)
    (hcan : g.cantCastSpellsThisTurn p = false)
    (hzone : g.cantCastFromZoneByRule p .library = false)
    (hss : g.splitSecondOnStack = true) :
    g.mayCastFromLookedError p ids maxMv id =
      some "A spell with split second is on the stack (CR 702.61a)" := by
  unfold mayCastFromLookedError
  simp [hmem, hcan, hzone, hss]

/-- CR 702.61a / 702.62a / 116.2f: Because CR 702.62a permits taking the Suspend special action
only any time you could begin to cast the card, `Game.suspendCard` rejects suspending a card
while a spell with split second is on the stack. -/
theorem suspendCard_not_ok_of_splitSecondOnStack (g : Game) (p : PlayerId) (id : ObjectId)
    (hss : g.splitSecondOnStack = true) :
    (g.suspendCard p id).isOk = false := by
  cases hp : g.hasPriority p with
  | false =>
    delta suspendCard
    simp only [hp, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind, Except.isOk, Except.toBool]
  | true =>
    cases hcant : g.cantCastSpellsThisTurn p with
    | true =>
      delta suspendCard
      simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcant,
        throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
        Except.isOk, Except.toBool]
    | false =>
      delta suspendCard
      simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcant, hss,
        throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
        Except.isOk, Except.toBool]

/-- CR 702.61a / 702.62a: When `p` has priority and is not prevented from casting spells this
turn, `Game.suspendCard` fails with the CR 702.61a split second error whenever
`g.splitSecondOnStack = true`. -/
theorem suspendCard_err_of_splitSecondOnStack (g : Game) (p : PlayerId) (id : ObjectId)
    (hprio : g.hasPriority p = true)
    (hcan : g.cantCastSpellsThisTurn p = false)
    (hss : g.splitSecondOnStack = true) :
    g.suspendCard p id =
      .error "A spell with split second is on the stack (CR 702.61a)" := by
  delta suspendCard
  simp only [hprio, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcan, hss,
    throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- CR 702.61a / 602.5 / 605.1a: When `p` has priority and `ab` is not a mana ability (neither
registered in `g.manaAbilityDefs o` nor satisfying `isManaActivation`), `Game.validateActivation`
fails with the CR 702.61a split second error whenever `g.splitSecondOnStack = true`. -/
theorem validateActivation_err_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hprio : g.hasPriority p = true)
    (hnotDef : (g.manaAbilityDefs o).any (fun d =>
        d.activatedIdx.isSome &&
          d.activatedIdx ==
            idx?.orElse (fun _ => (g.activatedAbilitiesOf o).findIdx? (· == ab))) = false)
    (hss : g.splitSecondOnStack = true)
    (hnonMana : isManaActivation ab = false) :
    g.validateActivation p o ab idx? =
      .error "A spell with split second is on the stack (CR 702.61a)" := by
  delta validateActivation
  simp only [hprio, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
    Except.bind, hnotDef, hss, hnonMana, Bool.not_false, Bool.and_self, throw, throwThe,
    MonadExceptOf.throw]

/-- CR 702.61a / 602.5 / 605.1a: While a spell with split second is on the stack,
`Game.validateActivation` rejects activating any non-mana ability
(`Game.isManaActivation ab = false`). -/
theorem validateActivation_not_ok_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hss : g.splitSecondOnStack = true)
    (hnonMana : isManaActivation ab = false) :
    (g.validateActivation p o ab idx?).isOk = false := by
  cases hp : g.hasPriority p with
  | false =>
    delta validateActivation
    simp only [hp, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind, Except.isOk, Except.toBool]
  | true =>
    cases hm : (g.manaAbilityDefs o).any (fun d =>
        d.activatedIdx.isSome &&
          d.activatedIdx ==
            idx?.orElse (fun _ => (g.activatedAbilitiesOf o).findIdx? (· == ab))) with
    | true =>
      delta validateActivation
      simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm,
        throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
        Except.isOk, Except.toBool]
    | false =>
      rw [validateActivation_err_of_splitSecondOnStack g p o ab idx? hp hm hss hnonMana]
      rfl

/-- CR 702.61a / 602.5: While a spell with split second is on the stack, `Game.canActivate`
returns `false` for any non-mana ability (`isManaActivation ab = false`) that is not a CR 116.2b
face-down turn-face-up special action (`(o.status.faceDown && ab.isTurnFaceUp) = false`). -/
theorem canActivate_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hss : g.splitSecondOnStack = true)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (hnonMana : isManaActivation ab = false) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte]
  exact validateActivation_not_ok_of_splitSecondOnStack g p o ab idx? hss hnonMana

/-- CR 702.61a / 602.5: While a spell with split second is on the stack, `Game.activateAbility`
rejects activating any non-mana ability on `id` that is neither a CR 116.2b face-down
turn-face-up special action nor dispatched as a CR 605 mana ability in `manaAbilityDefs`. -/
theorem activateAbility_not_ok_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (hnotManaDef :
      (g.manaAbilityDefs o).findIdx? (fun d => d.activatedIdx == some abilityIdx) = none)
    (hss : g.splitSecondOnStack = true)
    (hnonMana : isManaActivation ab = false) :
    (g.activateAbility p id abilityIdx).isOk = false := by
  have hne : (g.activatedAbilitiesOf o).isEmpty = false := by
    cases hemp : (g.activatedAbilitiesOf o).isEmpty with
    | false => rfl
    | true =>
      have hsz : (g.activatedAbilitiesOf o).size = 0 := by simpa [Array.isEmpty] using hemp
      have hnone : (g.activatedAbilitiesOf o)[abilityIdx]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [hnone] at hab
      exact nomatch hab
  have hnotAny : (g.manaAbilityDefs o).any (fun d =>
      d.activatedIdx.isSome &&
        d.activatedIdx ==
          (some abilityIdx).orElse (fun _ => (g.activatedAbilitiesOf o).findIdx? (· == ab))) =
      false := by
    cases hany : (g.manaAbilityDefs o).any (fun d =>
        d.activatedIdx.isSome && d.activatedIdx == some abilityIdx) with
    | false => exact hany
    | true =>
      rw [← Array.any_toList, List.any_eq_true] at hany
      rcases hany with ⟨d, hdMem, hdCond⟩
      simp only [Bool.and_eq_true] at hdCond
      have hidxSome :
          ((g.manaAbilityDefs o).findIdx? (fun d => d.activatedIdx == some abilityIdx)).isSome =
            true := by
        rw [Array.findIdx?_isSome, ← Array.any_toList, List.any_eq_true]
        exact ⟨d, hdMem, hdCond.2⟩
      rw [hnotManaDef] at hidxSome
      exact Bool.noConfusion hidxSome
  cases hp : g.hasPriority p with
  | false =>
    delta activateAbility
    rw [hfind]; dsimp only
    rw [hne, ite_bool_false]
    rw [hab]; dsimp only
    rw [hnotTurnUp, ite_bool_false]
    rw [hnotManaDef]; dsimp only
    rw [hp, Bool.not_false, ite_bool_true]
    rfl
  | true =>
    have hverr :=
      validateActivation_err_of_splitSecondOnStack g p o ab (some abilityIdx) hp hnotAny hss
        hnonMana
    delta activateAbility
    rw [hfind]; dsimp only
    rw [hne, ite_bool_false]
    rw [hab]; dsimp only
    rw [hnotTurnUp, ite_bool_false]
    rw [hnotManaDef]; dsimp only
    rw [hp, Bool.not_true, ite_bool_false]
    change (Except.bind (g.validateActivation p o ab (some abilityIdx)) _).isOk = false
    rw [hverr]
    rfl

/-! ### 7. CR 702.61b — Mana Abilities & Special Actions Permitted Under Split Second -/

/-- CR 702.61b / 605.3a: Whenever player `p` has priority, `Game.canActivateManaAbility g p` is
`true` unconditionally — independent of `Game.splitSecondOnStack`. -/
theorem canActivateManaAbility_of_hasPriority (g : Game) (p : PlayerId)
    (hprio : g.hasPriority p = true) :
    g.canActivateManaAbility p = true := by
  have hnotOver : g.over = false := by
    unfold hasPriority at hprio
    cases ho : g.over with
    | false => rfl
    | true => simp [ho] at hprio
  unfold canActivateManaAbility
  simp [hnotOver, hprio]

/-- CR 702.61b / 605.3a: Players may still activate mana abilities while a spell with split
second is on the stack (`g.splitSecondOnStack = true`). -/
theorem canActivateManaAbility_of_hasPriority_and_splitSecondOnStack (g : Game) (p : PlayerId)
    (hprio : g.hasPriority p = true) (_hss : g.splitSecondOnStack = true) :
    g.canActivateManaAbility p = true :=
  canActivateManaAbility_of_hasPriority g p hprio

/-- CR 702.61b / 116.2b / 702.37e / 701.40b (exact characterization): For a face-down
permanent's turn-face-up special action (`o.status.faceDown = true` and
`ab.isTurnFaceUp = true`), `Game.canActivate` checks only priority, battlefield presence,
control, and a legal Morph or manifested-creature unmasked face — completely independent of
`Game.splitSecondOnStack`. -/
theorem canActivate_turnFaceUp_iff (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hfd : o.status.faceDown = true)
    (hturn : ab.isTurnFaceUp = true) :
    g.canActivate p o ab idx? = true ↔
      g.hasPriority p = true ∧
        o.isOnBattlefield = true ∧
        g.controlledBy o p = true ∧
        ((g.unmaskedCopiableValues o).morph.isSome = true ∨
          (o.status.manifested = true ∧
            (g.unmaskedCopiableValues o).types.contains .creature = true ∧
            (g.unmaskedCopiableValues o).manaCost.symbols.isEmpty = false)) := by
  unfold canActivate
  simp only [hfd, hturn, Bool.and_self, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    rcases h4 with hm | ⟨⟨h5, h6⟩, h7⟩
    · exact Or.inl hm
    · exact Or.inr ⟨h5, h6, h7⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
    rcases h4 with hm | ⟨h5, h6, h7⟩
    · exact Or.inl hm
    · exact Or.inr ⟨⟨h5, h6⟩, h7⟩

/-- CR 702.61b / 116.2b / 702.37e: A player with priority may turn a face-down Morph permanent
they control face up as a special action even while a spell with split second is on the stack
(`g.splitSecondOnStack = true`). -/
theorem canActivate_turnFaceUp_morph_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (_hss : g.splitSecondOnStack = true)
    (hfd : o.status.faceDown = true)
    (hturn : ab.isTurnFaceUp = true)
    (hprio : g.hasPriority p = true)
    (hbf : o.isOnBattlefield = true)
    (hctrl : g.controlledBy o p = true)
    (hmorph : (g.unmaskedCopiableValues o).morph.isSome = true) :
    g.canActivate p o ab idx? = true :=
  (canActivate_turnFaceUp_iff g p o ab idx? hfd hturn).mpr
    ⟨hprio, hbf, hctrl, Or.inl hmorph⟩

/-- CR 702.61b / 116.2b / 701.40b: A player with priority may turn a face-down manifested
creature card (with a non-empty mana cost) they control face up as a special action even while
a spell with split second is on the stack (`g.splitSecondOnStack = true`). -/
theorem canActivate_turnFaceUp_manifest_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (_hss : g.splitSecondOnStack = true)
    (hfd : o.status.faceDown = true)
    (hturn : ab.isTurnFaceUp = true)
    (hprio : g.hasPriority p = true)
    (hbf : o.isOnBattlefield = true)
    (hctrl : g.controlledBy o p = true)
    (hman : o.status.manifested = true)
    (hcr : (g.unmaskedCopiableValues o).types.contains .creature = true)
    (hcost : (g.unmaskedCopiableValues o).manaCost.symbols.isEmpty = false) :
    g.canActivate p o ab idx? = true :=
  (canActivate_turnFaceUp_iff g p o ab idx? hfd hturn).mpr
    ⟨hprio, hbf, hctrl, Or.inr ⟨hman, hcr, hcost⟩⟩

/-- CR 702.61b / 116.2b / 702.37e: Executing the Morph turn-face-up special action via
`Game.activateAbility` succeeds (`.isOk = true`) even while a spell with split second is on the
stack (`g.splitSecondOnStack = true`). -/
theorem activateAbility_turnFaceUp_morph_ok_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (cost : ManaCost)
    (_hss : g.splitSecondOnStack = true)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hfd : o.status.faceDown = true)
    (hturn : ab.isTurnFaceUp = true)
    (hprio : g.hasPriority p = true)
    (hbf : o.isOnBattlefield = true)
    (hctrl : g.controlledBy o p = true)
    (hmorph : (g.unmaskedCopiableValues o).morph = some cost) :
    (g.activateAbility p id abilityIdx).isOk = true := by
  have hne : (g.activatedAbilitiesOf o).isEmpty = false := by
    cases hemp : (g.activatedAbilitiesOf o).isEmpty with
    | false => rfl
    | true =>
      have hsz : (g.activatedAbilitiesOf o).size = 0 := by simpa [Array.isEmpty] using hemp
      have hnone : (g.activatedAbilitiesOf o)[abilityIdx]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [hnone] at hab
      exact nomatch hab
  delta activateAbility
  rw [hfind]; dsimp only
  rw [hne, ite_bool_false]
  rw [hab]; dsimp only
  rw [hfd, hturn, Bool.and_self, ite_bool_true]
  rw [hprio, Bool.not_true, ite_bool_false]
  rw [hbf, Bool.not_true, ite_bool_false]
  rw [hctrl, Bool.not_true, ite_bool_false]
  cases hman :
      (o.status.manifested && (g.unmaskedCopiableValues o).types.contains .creature &&
        !(g.unmaskedCopiableValues o).manaCost.symbols.isEmpty &&
        ab.cost == CostSpec.ofMana (g.unmaskedCopiableValues o).manaCost) with
  | true =>
    rw [ite_bool_true]
    dsimp only
    split <;> rfl
  | false =>
    rw [ite_bool_false, hmorph]
    dsimp only
    split <;> rfl

/-- CR 702.61b / 116.2b / 701.40b: Executing the Manifest turn-face-up special action via
`Game.activateAbility` succeeds (`.isOk = true`) even while a spell with split second is on the
stack (`g.splitSecondOnStack = true`). -/
theorem activateAbility_turnFaceUp_manifest_ok_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (_hss : g.splitSecondOnStack = true)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hfd : o.status.faceDown = true)
    (hturn : ab.isTurnFaceUp = true)
    (hprio : g.hasPriority p = true)
    (hbf : o.isOnBattlefield = true)
    (hctrl : g.controlledBy o p = true)
    (hman : o.status.manifested = true)
    (hcr : (g.unmaskedCopiableValues o).types.contains .creature = true)
    (hcost : (g.unmaskedCopiableValues o).manaCost.symbols.isEmpty = false)
    (habCost : (ab.cost == CostSpec.ofMana (g.unmaskedCopiableValues o).manaCost) = true) :
    (g.activateAbility p id abilityIdx).isOk = true := by
  have hne : (g.activatedAbilitiesOf o).isEmpty = false := by
    cases hemp : (g.activatedAbilitiesOf o).isEmpty with
    | false => rfl
    | true =>
      have hsz : (g.activatedAbilitiesOf o).size = 0 := by simpa [Array.isEmpty] using hemp
      have hnone : (g.activatedAbilitiesOf o)[abilityIdx]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [hnone] at hab
      exact nomatch hab
  delta activateAbility
  rw [hfind]; dsimp only
  rw [hne, ite_bool_false]
  rw [hab]; dsimp only
  rw [hfd, hturn, Bool.and_self, ite_bool_true]
  rw [hprio, Bool.not_true, ite_bool_false]
  rw [hbf, Bool.not_true, ite_bool_false]
  rw [hctrl, Bool.not_true, ite_bool_false]
  rw [hman, hcr, hcost, Bool.not_false, habCost, Bool.and_self, Bool.and_self, Bool.and_self,
    ite_bool_true]
  dsimp only
  split <;> rfl

/-- CR 702.61b / 116.2h / 702.143a: Foretelling a card from hand as a special action via
`Game.foretellCard` succeeds (`.isOk = true`) whenever its normal requirements are met —
including while a spell with split second is on the stack (`g.splitSecondOnStack = true`). -/
theorem foretellCard_ok_of_splitSecondOnStack (g : Game) (p : PlayerId) (id : ObjectId)
    (o : GameObject) (pl : Player) (cs : CostSpec) (pool' : ManaPool)
    (spentUnits : Array ManaUnit)
    (_hss : g.splitSecondOnStack = true)
    (hprio : g.hasPriority p = true)
    (hact : g.isOnActiveTeam p = true)
    (hfind : g.findObject? id = some o)
    (hzone : o.zone = .hand p)
    (hdisc : isDiscardableCard o = true)
    (hft : KeywordAbility.foretell cs ∈ g.currentKeywords o)
    (hpl : g.findPlayer? p = some pl)
    (hpay : pl.manaPool.payUnits? (ManaCost.ofGeneric 2) (g.withSpendAsAnyColor p {}) =
      some (pool', spentUnits)) :
    (g.foretellCard p id).isOk = true := by
  have hzne : (o.zone != .hand p) = false := by
    rw [hzone]
    unfold bne
    rw [zone_beq_self_splitSecond]
    rfl
  have hftAny : ∀ (f : KeywordAbility → Bool),
      f (.foretell cs) = true → (g.currentKeywords o).any f = true := by
    intro f hf
    rw [← Array.any_toList, List.any_eq_true]
    exact ⟨.foretell cs, Array.mem_toList_iff.mpr hft, hf⟩
  delta foretellCard
  rw [hprio, Bool.not_true, ite_bool_false]; dsimp only
  rw [hact, Bool.not_true, ite_bool_false]
  rw [hfind]; dsimp only
  rw [hzne, hdisc, Bool.not_true, Bool.or_self, ite_bool_false]
  rw [hftAny _ rfl, Bool.not_true, ite_bool_false]
  rw [hpl]; dsimp only
  rw [hpay]; dsimp only
  rfl

/-- CR 702.61b / 603.3b / 101.4: Triggered abilities are still selected for APNAP stacking via
`Game.nextTriggerStackingPlayer?` whenever any waiting trigger in `g.currentTriggerBatch` is
controlled by a player in `g.apnapPlayers` — independent of `Game.splitSecondOnStack`. -/
theorem nextTriggerStackingPlayer?_isSome_of_waiting_and_splitSecondOnStack (g : Game)
    (wt : WaitingTrigger)
    (_hss : g.splitSecondOnStack = true)
    (hwt : wt ∈ g.currentTriggerBatch)
    (hapnap : wt.controller ∈ g.apnapPlayers) :
    g.nextTriggerStackingPlayer?.isSome = true := by
  unfold nextTriggerStackingPlayer?
  rw [Array.find?_isSome]
  refine ⟨wt.controller, hapnap, ?_⟩
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨wt, Array.mem_toList_iff.mpr hwt, ?_⟩
  cases wt.controller with
  | mk idx => exact beq_self_eq_true idx

end Game
end Mtg.Engine
