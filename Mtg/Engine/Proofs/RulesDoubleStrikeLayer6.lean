import Mtg.Engine.Game.Layers.Layer56
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.4 Double Strike AST, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesDoubleStrikeLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.4 (Double strike)** (`Game/Layers/Layer56.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.4a** (AST, canonical name, `SimpleKeyword.ofName?`, `KeywordAbility.ofSimpleName?`,
  tag matching, strict distinctness from `SimpleKeyword.firstStrike` per CR 702.4a / 702.7a,
  empty `KeywordAbility.expand`, zero expanded triggers, Layer-3 text-change invariance, and
  `EventObject.hasSimpleKeyword ... .doubleStrike` LKI consistency)
- **CR 702.4e** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... .doubleStrike ≤ 1`,
  and `currentKeywords_doubleStrike_count_le_one` / `currentKeywords_doubleStrike_count`)
- **CR 122.1b** (double-strike keyword counters, single-instance deduplication, and distinctness
  from `CounterKind.firstStrike`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, `hasDoubleStrike_lkiSnapshot`,
  `mkLayer6InitState`, `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.hasFirstStrike`'s
  `hasSimpleKeyword o .firstStrike || hasDoubleStrike o` decomposition).

Re-exported by `Mtg.Engine.Proofs.RulesDoubleStrike`, which adds two-step combat-damage
selection, event-journal state, and `Game.stepTurnMachineWith` scheduling theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq`, Array & String Helpers for `Keyword.doubleStrike` -/

private theorem simpleKeyword_beq_doubleStrike_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.doubleStrike) = true ↔ sk = .doubleStrike := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem doubleStrike_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.doubleStrike == sk) = true ↔ sk = .doubleStrike := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_doubleStrike_iff (k : KeywordAbility) :
    (k == Keyword.doubleStrike) = true ↔ k = Keyword.doubleStrike := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.doubleStrike) = true ↔
      KeywordAbility.simple sk = .simple .doubleStrike
    rw [simpleKeyword_beq_doubleStrike_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem doubleStrike_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.doubleStrike == k) = true ↔ k = Keyword.doubleStrike := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.doubleStrike == sk) = true ↔
      KeywordAbility.simple sk = .simple .doubleStrike
    rw [doubleStrike_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_doubleStrike_symm (k : KeywordAbility) :
    (Keyword.doubleStrike == k) = (k == Keyword.doubleStrike) :=
  Bool.eq_iff_iff.mpr
    ((doubleStrike_beq_keyword_iff k).trans (keyword_beq_doubleStrike_iff k).symm)

private theorem list_countDoubleStrike_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.doubleStrike) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_doubleStrike_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .doubleStrike =
      KeywordAbility.countSimple ks .doubleStrike +
        if (k == Keyword.doubleStrike) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.doubleStrike) = true
  · simp [Keyword.doubleStrike] at hk ⊢
    simp [hk]
  · simp [Keyword.doubleStrike] at hk ⊢
    simp [hk]

private theorem hasDoubleStrike_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike ks = ks.toList.any (· == Keyword.doubleStrike) := by
  unfold KeywordAbility.hasDoubleStrike KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.doubleStrike == x) =
      (fun x : KeywordAbility => x == Keyword.doubleStrike) := by
    funext x
    exact keyword_beq_doubleStrike_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countDoubleStrike_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.doubleStrike) = false) :
    xs.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_doubleStrike_eq_zero_of_not_hasDoubleStrike
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDoubleStrike ks = false) :
    KeywordAbility.countSimple ks .doubleStrike = 0 := by
  rw [hasDoubleStrike_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDoubleStrike_eq_zero_of_any_false h

private theorem list_countDoubleStrike_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.doubleStrike) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.doubleStrike) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDoubleStrike_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.doubleStrike) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_doubleStrike_pos_of_hasDoubleStrike {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDoubleStrike ks = true) :
    0 < KeywordAbility.countSimple ks .doubleStrike := by
  rw [hasDoubleStrike_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDoubleStrike_pos_of_any_true h

private theorem list_filter_countDoubleStrike_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.doubleStrike) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDoubleStrike_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.doubleStrike) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDoubleStrike_foldl (rest.filter p) 1, list_countDoubleStrike_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_doubleStrike_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .doubleStrike ≤
      KeywordAbility.countSimple ks .doubleStrike := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countDoubleStrike_le ks.toList p

private theorem trimAscii_copy_eq_self_of_ends_non_ws_ds (s : String)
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

/-! ### 1. CR 702.4a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.4a: Canonical Oracle text name of `SimpleKeyword.doubleStrike`. -/
theorem doubleStrike_oracleName : SimpleKeyword.doubleStrike.oracleName = "double strike" := rfl

/-- CR 702.4a: `SimpleKeyword.doubleStrike` belongs to `SimpleKeyword.all`. -/
theorem doubleStrike_mem_all : SimpleKeyword.doubleStrike ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.4a: `SimpleKeyword.ofName?` parses `"double strike"` to `some .doubleStrike`. -/
theorem doubleStrike_ofName? : SimpleKeyword.ofName? "double strike" = some .doubleStrike := by
  unfold SimpleKeyword.ofName?
  have htr : "double strike".trimAscii.copy = "double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws_ds "double strike" (by decide) (by decide)
  have hlow : "double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.4a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Double strike"` to
`some .doubleStrike`. -/
theorem doubleStrike_ofName?_title :
    SimpleKeyword.ofName? "Double strike" = some .doubleStrike := by
  unfold SimpleKeyword.ofName?
  have htr : "Double strike".trimAscii.copy = "Double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws_ds "Double strike" (by decide) (by decide)
  have hlow : "Double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.4e: Multiple instances of double strike on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem doubleStrike_not_cumulative : SimpleKeyword.doubleStrike.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.4a: Layer-3 text-changing effects leave `Keyword.doubleStrike`
unchanged. -/
theorem applyTextChanges_doubleStrike (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.doubleStrike = Keyword.doubleStrike := by
  change (if tcs.isEmpty then Keyword.doubleStrike else _) = Keyword.doubleStrike
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.4a: `KeywordAbility.ofSimpleName?` parses `"double strike"` to
`some Keyword.doubleStrike`. -/
theorem ofSimpleName?_doubleStrike :
    KeywordAbility.ofSimpleName? "double strike" = some Keyword.doubleStrike := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "double strike".trimAscii.copy = "double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws_ds "double strike" (by decide) (by decide)
  have hlow : "double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.doubleStrike_ofName?]
  rfl

/-- CR 702.4a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Double strike"` to
`some Keyword.doubleStrike`. -/
theorem ofSimpleName?_doubleStrike_title :
    KeywordAbility.ofSimpleName? "Double strike" = some Keyword.doubleStrike := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Double strike".trimAscii.copy = "Double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws_ds "Double strike" (by decide) (by decide)
  have hlow : "Double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.doubleStrike_ofName?]
  rfl

/-- CR 702.4a: `Keyword.doubleStrike` matches the simple keyword tag `.simple sk` if and only if
`sk = .doubleStrike`. -/
theorem matchesTag_doubleStrike_simple_iff (sk : SimpleKeyword) :
    Keyword.doubleStrike.matchesTag (.simple sk) = true ↔ sk = .doubleStrike := by
  change (SimpleKeyword.doubleStrike == sk) = true ↔ sk = .doubleStrike
  exact doubleStrike_beq_simpleKeyword_iff sk

/-- CR 702.4a: `Keyword.doubleStrike` never matches any parameterized keyword tag. -/
theorem matchesTag_doubleStrike_param (pt : ParamKeywordTag) :
    Keyword.doubleStrike.matchesTag (.param pt) = false := rfl

/-- CR 702.4a / 702.7a: Double strike and first strike are distinct keyword abilities—double strike
does not match `.simple .firstStrike` under `KeywordAbility.matchesTag` (CR 702.4b grants
first-step combat-damage assignment without granting the first strike keyword ability). -/
theorem matchesTag_doubleStrike_firstStrike :
    Keyword.doubleStrike.matchesTag (.simple .firstStrike) = false := rfl

/-- CR 702.4a / 702.7a: First strike does not match `.simple .doubleStrike` under
`KeywordAbility.matchesTag`. -/
theorem matchesTag_firstStrike_doubleStrike :
    Keyword.firstStrike.matchesTag (.simple .doubleStrike) = false := rfl

/-- CR 702.4a / 702.7a: A keyword array containing only `Keyword.doubleStrike` does not satisfy
`KeywordAbility.hasTag ... (.simple .firstStrike)`. -/
theorem hasTag_firstStrike_singleton_doubleStrike :
    KeywordAbility.hasTag #[Keyword.doubleStrike] (.simple .firstStrike) = false := by
  simp [KeywordAbility.hasTag, Keyword.doubleStrike, KeywordAbility.matchesTag]
  rfl

/-- CR 702.4a: `KeywordAbility.hasTag ks (.simple .doubleStrike)` agrees with
`KeywordAbility.hasDoubleStrike ks`. -/
theorem hasTag_doubleStrike_eq_hasDoubleStrike (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple .doubleStrike) = KeywordAbility.hasDoubleStrike ks := by
  unfold KeywordAbility.hasTag
  rw [hasDoubleStrike_eq_any_list, ← Array.any_toList]
  have hfun : (fun k : KeywordAbility => k.matchesTag (.simple .doubleStrike)) =
      (fun k : KeywordAbility => k == Keyword.doubleStrike) := by
    funext k
    cases k with
    | simple sk => rfl
    | _ => rfl
  exact congrArg (List.any ks.toList) hfun

/-- CR 702.4a: Double strike is a static ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_doubleStrike_empty :
    KeywordAbility.expand Keyword.doubleStrike = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.4a: Layer-3 text-changing effects neither add nor remove double strike
from any keyword array. -/
theorem hasDoubleStrike_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasDoubleStrike ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.doubleStrike) =
        (k == Keyword.doubleStrike) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.doubleStrike) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasDoubleStrike
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasDoubleStrike ks
  split
  · rfl
  · rw [hasDoubleStrike_eq_any_list, hasDoubleStrike_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.doubleStrike) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.doubleStrike) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.4a: Layer-3 text-changing effects preserve the exact number of
double-strike instances in any keyword array. -/
theorem countSimple_applyTextChanges_doubleStrike (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .doubleStrike =
      KeywordAbility.countSimple ks .doubleStrike := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.doubleStrike) =
        (k == Keyword.doubleStrike) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.doubleStrike) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .doubleStrike =
    KeywordAbility.countSimple ks .doubleStrike
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.doubleStrike) = true
          then n + 1 else n) =
        (if (k == Keyword.doubleStrike) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.doubleStrike) = true
            then n + 1 else n) =
        (fun n k => if (k == Keyword.doubleStrike) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.4e — Redundancy & Deduplication of Multiple Double Strike Instances -/

/-- CR 702.4e: Multiple instances of double strike on the same creature are redundant. -/
theorem doubleStrike_not_cumulative : Keyword.doubleStrike.isCumulative = false := rfl

/-- `KeywordAbility.hasDoubleStrike ks = true` if and only if `Keyword.doubleStrike ∈ ks`. -/
theorem hasDoubleStrike_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike ks = true ↔ Keyword.doubleStrike ∈ ks := by
  rw [hasDoubleStrike_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_doubleStrike_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.doubleStrike, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .doubleStrike` if and only if
`KeywordAbility.hasDoubleStrike ks = true`. -/
theorem countSimple_doubleStrike_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .doubleStrike ↔
      KeywordAbility.hasDoubleStrike ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasDoubleStrike ks with
    | true => rfl
    | false =>
      have hz := countSimple_doubleStrike_eq_zero_of_not_hasDoubleStrike h
      omega
  · exact countSimple_doubleStrike_pos_of_hasDoubleStrike

/-- CR 702.4e: Adding `Keyword.doubleStrike` to a keyword array that already has double strike is
a no-op. -/
theorem add_doubleStrike_of_hasDoubleStrike {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDoubleStrike ks = true) :
    KeywordAbility.add ks Keyword.doubleStrike = ks := by
  unfold add
  have hcont : ks.contains Keyword.doubleStrike = true := h
  simp [doubleStrike_not_cumulative, hcont]

/-- Adding `Keyword.doubleStrike` guarantees `hasDoubleStrike = true`. -/
theorem add_doubleStrike_hasDoubleStrike (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.add ks Keyword.doubleStrike) = true := by
  by_cases h : KeywordAbility.hasDoubleStrike ks = true
  · rw [add_doubleStrike_of_hasDoubleStrike h]; exact h
  · have hfalse : ks.contains Keyword.doubleStrike = false := Bool.eq_false_iff.mpr h
    rw [hasDoubleStrike_iff_mem]
    unfold add
    simp only [doubleStrike_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasDoubleStrike = true` iff `ks` already had double strike or
`k = Keyword.doubleStrike`. -/
theorem add_hasDoubleStrike_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasDoubleStrike ks = true ∨ k = Keyword.doubleStrike := by
  rw [hasDoubleStrike_iff_mem, hasDoubleStrike_iff_mem]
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
      · exact (hasDoubleStrike_iff_mem ks).mp hcont

/-- CR 702.4e: Merging two double-strike instances deduplicates to a single instance. -/
theorem merge_doubleStrike_dup :
    KeywordAbility.merge #[Keyword.doubleStrike] #[Keyword.doubleStrike] =
      #[Keyword.doubleStrike] := by
  have hds : KeywordAbility.hasDoubleStrike #[Keyword.doubleStrike] = true :=
    (hasDoubleStrike_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_doubleStrike_of_hasDoubleStrike hds]

/-- CR 702.4e: Merging `#[Keyword.doubleStrike]` into an array that already has double strike is
a no-op. -/
theorem merge_doubleStrike_of_hasDoubleStrike {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDoubleStrike ks = true) :
    KeywordAbility.merge ks #[Keyword.doubleStrike] = ks := by
  unfold merge
  simp [add_doubleStrike_of_hasDoubleStrike h]

private theorem foldl_add_hasDoubleStrike_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (xs.foldl add a) = true ↔
      KeywordAbility.hasDoubleStrike a = true ∨ Keyword.doubleStrike ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasDoubleStrike_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has double strike iff either input array has double strike. -/
theorem merge_hasDoubleStrike_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasDoubleStrike a = true ∨ KeywordAbility.hasDoubleStrike b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasDoubleStrike_iff, Array.mem_toList_iff,
    ← hasDoubleStrike_iff_mem]

/-- CR 702.4e: Adding `Keyword.doubleStrike` to an array with at most one double-strike instance
produces exactly one double-strike instance (never two). -/
theorem countSimple_add_doubleStrike_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.doubleStrike) .doubleStrike = 1 := by
  by_cases h : KeywordAbility.hasDoubleStrike ks = true
  · rw [add_doubleStrike_of_hasDoubleStrike h]
    have hpos := countSimple_doubleStrike_pos_of_hasDoubleStrike h
    omega
  · have hfalse : KeywordAbility.hasDoubleStrike ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_doubleStrike_eq_zero_of_not_hasDoubleStrike hfalse
    have hcont : ks.contains Keyword.doubleStrike = false := hfalse
    unfold add
    simp only [doubleStrike_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_doubleStrike_push, hz]
    have hbeq : (Keyword.doubleStrike == Keyword.doubleStrike) = true := rfl
    simp [hbeq]

/-- CR 702.4e: Adding any keyword `k` to an array with at most one double-strike instance
preserves `countSimple ... .doubleStrike ≤ 1`. -/
theorem countSimple_add_doubleStrike_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .doubleStrike ≤ 1 := by
  by_cases hk : (k == Keyword.doubleStrike) = true
  · have heq : k = Keyword.doubleStrike := (keyword_beq_doubleStrike_iff k).mp hk
    subst heq
    rw [countSimple_add_doubleStrike_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_doubleStrike_push]
      have hkF : (k == Keyword.doubleStrike) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.4e: Merging any keyword array `b` (even containing repeated double-strike entries) into
an array `a` with at most one double-strike instance never exceeds one double-strike instance. -/
theorem countSimple_merge_doubleStrike_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .doubleStrike ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_doubleStrike_le_one a k hle)

private theorem foldl_merge_hasDoubleStrike_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (xss.foldl merge acc) = true ↔
      KeywordAbility.hasDoubleStrike acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasDoubleStrike ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasDoubleStrike_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hds⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hds⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hds⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hds)
      · exact Or.inr ⟨ys, hys, hds⟩

/-- `KeywordAbility.mergeAll kss` has double strike iff some input array in `kss` has double
strike. -/
theorem mergeAll_hasDoubleStrike_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasDoubleStrike ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasDoubleStrike_iff]
  have hempty : KeywordAbility.hasDoubleStrike #[] = false := by
    simp [KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.4e: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.doubleStrike` instance, regardless of how many double-strike entries appear across
`kss`. -/
theorem countSimple_mergeAll_doubleStrike_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .doubleStrike ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .doubleStrike ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .doubleStrike ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_doubleStrike_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.4a / 113.7a: `EventObject.hasSimpleKeyword o .doubleStrike` agrees with
`KeywordAbility.hasDoubleStrike` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_doubleStrike_eq_hasDoubleStrike (o : EventObject) :
    o.hasSimpleKeyword .doubleStrike = KeywordAbility.hasDoubleStrike o.keywords := rfl

/-- CR 702.4a / 113.7a: `EventObject.hasSimpleKeyword o .doubleStrike = true` if and only if
`Keyword.doubleStrike ∈ o.keywords`. -/
theorem hasSimpleKeyword_doubleStrike_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .doubleStrike = true ↔ Keyword.doubleStrike ∈ o.keywords :=
  KeywordAbility.hasDoubleStrike_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Double Strike Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.4a: Canonical Oracle name of `CounterKind.doubleStrike`. -/
theorem doubleStrike_oracleName : CounterKind.doubleStrike.oracleName = "double strike" := rfl

/-- CR 122.1b / 702.4a: A double-strike counter grants `Keyword.doubleStrike`. -/
theorem doubleStrike_grantedKeyword? :
    CounterKind.doubleStrike.grantedKeyword? = some Keyword.doubleStrike := rfl

/-- CR 122.1b / 702.4a / 702.7a: Only `CounterKind.doubleStrike` grants `Keyword.doubleStrike`
among all counter kinds (in particular, `CounterKind.firstStrike` does not grant double strike). -/
theorem grantedKeyword?_eq_doubleStrike_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.doubleStrike ↔ k = .doubleStrike := by
  cases k <;> simp [grantedKeyword?, Keyword.doubleStrike]

/-- CR 122.1b / 702.4a / 702.7a: A double-strike counter does not grant `Keyword.firstStrike`. -/
theorem doubleStrike_grantedKeyword?_ne_firstStrike :
    CounterKind.doubleStrike.grantedKeyword? ≠ some Keyword.firstStrike := by
  intro h
  cases h

/-- CR 122.1b: `(.doubleStrike, Keyword.doubleStrike)` is present in
`CounterKind.keywordCounters`. -/
theorem doubleStrike_mem_keywordCounters :
    (CounterKind.doubleStrike, Keyword.doubleStrike) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.doubleStrike]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_ds {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasDoubleStrike (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.doubleStrike ↔ p.1 = .doubleStrike) :
    KeywordAbility.hasDoubleStrike
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasDoubleStrike acc = true ∨
        ((.doubleStrike, Keyword.doubleStrike) ∈ entries ∧
          0 < o.status.counterCount .doubleStrike) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.doubleStrike ↔ q.1 = .doubleStrike :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.doubleStrike ↔ k = .doubleStrike := huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasDoubleStrike_iff]
      by_cases hk : k = .doubleStrike
      · subst hk
        have hkw : kw = Keyword.doubleStrike := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasDoubleStrike #[Keyword.doubleStrike] = true :=
          (KeywordAbility.hasDoubleStrike_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.doubleStrike_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.doubleStrike := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.doubleStrike, Keyword.doubleStrike) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoDs : KeywordAbility.hasDoubleStrike
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hds
          rw [KeywordAbility.hasDoubleStrike_iff_mem] at hds
          split at hds
          · exact hkw (Array.eq_of_mem_replicate hds).symm
          · rw [← Array.mem_toList_iff] at hds
            simp only [List.mem_singleton] at hds
            exact hkw hds.symm
        simp only [hnoDs, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .doubleStrike
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .doubleStrike) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.doubleStrike, Keyword.doubleStrike) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.4a: `keywordCounterAbilities o` grants `Keyword.doubleStrike` if and only if
`o` has at least one double-strike counter. -/
theorem keywordCounterAbilities_hasDoubleStrike_iff (o : GameObject) :
    KeywordAbility.hasDoubleStrike (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .doubleStrike := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .doubleStrike = 0 :=
      counterBag_count_eq_zero_of_isEmpty_ds hemp .doubleStrike
    simp [KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList,
        p.2 = Keyword.doubleStrike ↔ p.1 = .doubleStrike := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.doubleStrike])
    rw [foldl_keywordCounters_hasDoubleStrike o CounterKind.keywordCounters.toList #[] huniq]
    have hmem : (CounterKind.doubleStrike, Keyword.doubleStrike) ∈
        CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.doubleStrike_mem_keywordCounters
    simp [KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.4e: Regardless of how many double-strike counters are on `o`,
`keywordCounterAbilities o` contains `1` double-strike instance when `o` has at least one
double-strike counter and `0` otherwise. -/
theorem keywordCounterAbilities_doubleStrike_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .doubleStrike =
      if 0 < o.status.counterCount .doubleStrike then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .doubleStrike ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .doubleStrike ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .doubleStrike ≤ 1 by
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
        · exact KeywordAbility.countSimple_merge_doubleStrike_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .doubleStrike
  · simp only [hpos, ↓reduceIte]
    have hds : KeywordAbility.hasDoubleStrike (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasDoubleStrike_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .doubleStrike :=
      (KeywordAbility.countSimple_doubleStrike_pos_iff _).mpr hds
    omega
  · simp only [hpos, ↓reduceIte]
    have hds : KeywordAbility.hasDoubleStrike (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr (fun h => hpos ((keywordCounterAbilities_hasDoubleStrike_iff o).mp h))
    exact countSimple_doubleStrike_eq_zero_of_not_hasDoubleStrike hds

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.4a: Double strike functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_doubleStrike (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.doubleStrike = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.4a: Any multiplicity of `Keyword.doubleStrike` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_doubleStrike_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.doubleStrike) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepDoubleStrike (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem hasDoubleStrike_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDoubleStrike (a.push k) =
      (KeywordAbility.hasDoubleStrike a || (k == Keyword.doubleStrike)) := by
  rw [hasDoubleStrike_eq_any_list, hasDoubleStrike_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepDoubleStrike_hasDoubleStrike (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasDoubleStrike
        (resolveProtStepDoubleStrike src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasDoubleStrike acc || (k == Keyword.doubleStrike)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasDoubleStrike
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasDoubleStrike a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasDoubleStrike_push]
        change (KeywordAbility.hasDoubleStrike a || false) = KeywordAbility.hasDoubleStrike a
        exact Bool.or_false _
  unfold resolveProtStepDoubleStrike
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.doubleStrike) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasDoubleStrike_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasDoubleStrike_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasDoubleStrike_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasDoubleStrike_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.doubleStrike) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasDoubleStrike_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasDoubleStrike_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
  | _ => exact hasDoubleStrike_push acc _

private theorem resolveProtectionKeywords_foldl_hasDoubleStrike (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike
        (ks.foldl (resolveProtStepDoubleStrike src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasDoubleStrike acc || ks.any (· == Keyword.doubleStrike)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepDoubleStrike_hasDoubleStrike, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.doubleStrike`. -/
theorem resolveProtectionKeywords_hasDoubleStrike (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasDoubleStrike (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasDoubleStrike ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDoubleStrike src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasDoubleStrike, hasDoubleStrike_eq_any_list ks]
  have hempty : KeywordAbility.hasDoubleStrike #[] = false := by
    simp [KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepDoubleStrike_countSimple_doubleStrike (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
        (resolveProtStepDoubleStrike src cmdId? dropUnchosen acc k) .doubleStrike =
      KeywordAbility.countSimple acc .doubleStrike +
        if (k == Keyword.doubleStrike) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .doubleStrike =
        KeywordAbility.countSimple a .doubleStrike := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_doubleStrike_push]
        change KeywordAbility.countSimple a .doubleStrike + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepDoubleStrike
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.doubleStrike) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.doubleStrike) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
  | _ => exact countSimple_doubleStrike_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_doubleStrike (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepDoubleStrike src cmdId? dropUnchosen) acc) .doubleStrike =
      KeywordAbility.countSimple acc .doubleStrike +
        ks.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepDoubleStrike_countSimple_doubleStrike]
    by_cases hk : (k == Keyword.doubleStrike) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDoubleStrike_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.doubleStrike`. -/
theorem resolveProtectionKeywords_countSimple_doubleStrike (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .doubleStrike =
      KeywordAbility.countSimple ks .doubleStrike := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDoubleStrike src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_doubleStrike]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.4a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded double-strike status. -/
theorem baseKeywordsWithCounters_lki_hasDoubleStrike (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasDoubleStrike (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDoubleStrike o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasDoubleStrike o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.4a: A face-down masked non-LKI object has no printed double strike
in `baseKeywordsWithCounters`; it has double strike there iff it has a double-strike counter. -/
theorem baseKeywordsWithCounters_faceDown_hasDoubleStrike_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasDoubleStrike (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .doubleStrike := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasDoubleStrike_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.4a: A face-up non-LKI object has double strike in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has double strike or it has a
double-strike counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasDoubleStrike_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasDoubleStrike (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasDoubleStrike (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .doubleStrike := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasDoubleStrike_iff, resolveProtectionKeywords_hasDoubleStrike,
    keywordCounterAbilities_hasDoubleStrike_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasDoubleStrike_applyTextChanges]

/-- CR 113.7a / 702.4a: On an LKI snapshot, `Game.hasDoubleStrike` evaluates directly to
`KeywordAbility.hasDoubleStrike o.printed.keywords`. -/
theorem hasDoubleStrike_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasDoubleStrike o = KeywordAbility.hasDoubleStrike o.printed.keywords := by
  unfold hasDoubleStrike hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasDoubleStrike o o.printed.keywords false

/-- CR 613.1f / 702.4a: `"loses all abilities"` (`AbilityRemoval.all`) removes double strike. -/
theorem applyLayer6Removal_all_hasDoubleStrike (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasDoubleStrike (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.4a: `"loses indestructible"` leaves double strike untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasDoubleStrike (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasDoubleStrike
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasDoubleStrike st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDoubleStrike_iff_mem, KeywordAbility.hasDoubleStrike_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f: `"loses [keywords]"` (`AbilityRemoval.loseKeywords`) removes `Keyword.doubleStrike`
from a `Layer6State` when `Keyword.doubleStrike ∈ ks` (with `trackKw = true`). -/
theorem applyLayer6Removal_loseDoubleStrike_hasDoubleStrike (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.doubleStrike ∈ ks) :
    KeywordAbility.hasDoubleStrike
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hds
  rw [KeywordAbility.hasDoubleStrike_iff_mem, Array.mem_filter] at hds
  rcases hds with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.doubleStrike (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.4a / 702.7a: `"loses [keywords]"` leaves `Keyword.doubleStrike` untouched in
a `Layer6State` when `Keyword.doubleStrike ∉ ks` (in particular, `"loses first strike"` does not
remove double strike because they are distinct keyword abilities). -/
theorem applyLayer6Removal_loseKeywords_preserves_doubleStrike (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.doubleStrike ∉ ks) :
    KeywordAbility.hasDoubleStrike
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasDoubleStrike st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDoubleStrike_iff_mem, KeywordAbility.hasDoubleStrike_iff_mem,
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
        have hsk : sk = .doubleStrike := (simpleKeyword_beq_doubleStrike_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.4e: Layer-6 ability removals never increase the count of double-strike
instances. -/
theorem applyLayer6Removal_countSimple_doubleStrike_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .doubleStrike ≤
      KeywordAbility.countSimple st.kw .doubleStrike := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_doubleStrike_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_doubleStrike_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .doubleStrike ≤ _
    exact Nat.zero_le _

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains `Keyword.doubleStrike` adds double strike
to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasDoubleStrike_of_addDoubleStrike (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasDoubleStrike e.addKw = true) :
    KeywordAbility.hasDoubleStrike (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDoubleStrike_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDoubleStrike_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDoubleStrike_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.4e: Applying any Layer-6 entry preserves the single-instance double-strike
bound `countSimple ... .doubleStrike ≤ 1`. -/
theorem applyLayer6Entry_countSimple_doubleStrike_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .doubleStrike ≤
      1 := by
  have hbase : KeywordAbility.countSimple
      (applyLayer6Removal trackKw isOnBf e.rem cur).kw .doubleStrike ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_doubleStrike_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_doubleStrike_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_doubleStrike_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_doubleStrike_le_one _ _ hbase

/-- CR 613.1f / 702.4a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasDoubleStrike`. -/
theorem evalLayer6Fast_hasDoubleStrike_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasDoubleStrike (g.evalLayer6Fast o).kw =
      KeywordAbility.hasDoubleStrike (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasDoubleStrike (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed double strike. -/
theorem mkLayer6InitState_masked_hasDoubleStrike (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDoubleStrike
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.4e: `mkLayer6InitState` produces at most as many double-strike instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_doubleStrike_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .doubleStrike ≤
      KeywordAbility.countSimple bc.keywords .doubleStrike := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_doubleStrike]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_doubleStrike]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.4e: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of double-strike instances. -/
theorem finalizeLayer6State_countSimple_doubleStrike_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      .doubleStrike ≤
      KeywordAbility.countSimple st.kw .doubleStrike := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_doubleStrike_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_doubleStrike_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_doubleStrike_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.4e: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .doubleStrike ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_doubleStrike_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .doubleStrike ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .doubleStrike ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_doubleStrike_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.4e: `runLayer6Entries` preserves `countSimple ... .doubleStrike ≤ 1` whenever
`initState` has at most one double-strike instance and `finalize` does not increase double-strike
count. -/
theorem runLayer6Entries_countSimple_doubleStrike_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .doubleStrike ≤
      KeywordAbility.countSimple s.kw .doubleStrike)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .doubleStrike ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .doubleStrike ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_doubleStrike_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_doubleStrike_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.4e: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
double-strike instance on any object whose base card (or LKI snapshot) has at most one printed
double-strike instance (`hle`), regardless of double-strike counters, Auras, Equipment, static
abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_doubleStrike_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .doubleStrike ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
          (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .doubleStrike ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_doubleStrike]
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
      apply runLayer6Entries_countSimple_doubleStrike_le_one
      · intro s
        exact finalizeLayer6State_countSimple_doubleStrike_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_doubleStrike_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.4e / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.doubleStrike`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed double-strike instance
(`hle`). -/
theorem evalLayer6Fast_doubleStrike_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .doubleStrike ≤ 1 :=
  evalLayer6Aux_countSimple_doubleStrike_le_one g false .full 2 o hle

/-- CR 702.4e / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.doubleStrike`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed double-strike instance
(`hle`). -/
theorem evalLayer6_doubleStrike_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .doubleStrike ≤ 1 :=
  evalLayer6Aux_countSimple_doubleStrike_le_one g true .full 2 o hle

/-- CR 702.4e / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.doubleStrike`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed double-strike instance
(`hle`). -/
theorem currentKeywords_doubleStrike_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .doubleStrike ≤ 1 :=
  evalLayer6Aux_countSimple_doubleStrike_le_one g false .keywords 2 o hle

/-- CR 702.4e / 613.1f: Exact double-strike instance count in `Game.currentKeywords g o` (`1` if
`g.hasDoubleStrike o = true` and `0` if `g.hasDoubleStrike o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed double-strike instance (`hle`). -/
theorem currentKeywords_doubleStrike_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .doubleStrike =
      if g.hasDoubleStrike o then 1 else 0 := by
  have hbound := currentKeywords_doubleStrike_count_le_one g o hle
  cases hds : g.hasDoubleStrike o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .doubleStrike :=
      (KeywordAbility.countSimple_doubleStrike_pos_iff _).mpr hds
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_doubleStrike_eq_zero_of_not_hasDoubleStrike hds

/-- Engine helper relation (`Layers/Layer56.lean`): `Game.hasFirstStrike` is a combat-step helper
returning `hasSimple kw .firstStrike || hasSimple kw .doubleStrike`; accordingly any object with
`g.hasDoubleStrike o = true` also satisfies `g.hasFirstStrike o = true`, while strict CR 702.4a /
702.7a keyword identity queries (`KeywordAbility.hasTag ... (.simple .firstStrike)` /
`g.hasSimpleKeyword o .firstStrike`) remain independent of `Keyword.doubleStrike`. -/
theorem hasFirstStrike_of_hasDoubleStrike (g : Game) (o : GameObject)
    (hds : g.hasDoubleStrike o = true) :
    g.hasFirstStrike o = true := by
  unfold hasFirstStrike
  unfold hasDoubleStrike hasSimpleKeyword at hds
  simp [hds]

/-- Engine helper decomposition (`Layers/Layer56.lean`): `Game.hasFirstStrike` decomposes into
strict `hasSimpleKeyword o .firstStrike` or `hasDoubleStrike o`. -/
theorem hasFirstStrike_eq_simple_or_doubleStrike (g : Game) (o : GameObject) :
    g.hasFirstStrike o = (g.hasSimpleKeyword o .firstStrike || g.hasDoubleStrike o) := rfl

end Game
end Mtg.Engine
