import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.20 Vigilance AST, Counter, Layer-6 & Combat-Query Proofs (`Mtg.Engine.Proofs.RulesVigilanceLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.20 (Vigilance)** (`Game/Layers/CombatQueries.lean` +
`Game/Layers/Snapshot.lean` + `Proofs/LayersLayer6Agreement.lean`, completely off
`Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.20a** (static ability, AST, canonical name, `SimpleKeyword.ofName?`,
  `KeywordAbility.ofSimpleName?`, tag matching & `hasTag` equivalence, direct empty
  `KeywordAbility.expand`, zero expanded triggers, Layer-3 text-change invariance,
  and LKI `EventObject.hasSimpleKeyword` / `viewHasKeywordWith` / `staticLkiHasKeyword`
  consistency)
- **CR 702.20c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... .vigilance ≤ 1`,
  and `currentKeywords_vigilance_count_le_one` / `currentKeywords_vigilance_count`)
- **CR 122.1b** (vigilance keyword counters and single-instance deduplication)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a** (battlefield-only
  zone scope, `resolveProtectionKeywords`, `baseKeywordsWithCounters`, `hasVigilance_lkiSnapshot`,
  `hasVigilance_lkiEventObjectAsGameObject`, `mkLayer6InitState`, `applyLayer6Removal` /
  `applyLayer6Entry` / `finalizeLayer6State` / `evalLayer6Aux`, `evalLayer6Fast` vs.
  `evalLayer6`, and `Game.snapshot` agreement on vigilance)
- **CR 508.1a / 509.1a / 702.20a–b** (attacking and blocking tapped-status boundaries on
  `Game.canAttack` and `Game.canBlock`: vigilance does not allow an already-tapped creature
  to attack and does not bypass summoning sickness or defender, while remaining untapped
  preserves `Game.canBlock`'s untapped requirement).

Re-exported by `Mtg.Engine.Proofs.RulesVigilance`, which adds CR 702.20b / CR 508.1f /
CR 508.4 / CR 603.2e / CR 701.43 declare-attackers tapping, non-tapping, exertion, and
entering-tapped proofs (`Game/Combat.lean`, `Game/Triggers.lean`, `Game/State/`).
-/

namespace Mtg.Engine

/-! ### Private `BEq`, String & Array Helpers for `Keyword.vigilance` -/

private theorem simpleKeyword_beq_vigilance_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.vigilance) = true ↔ sk = .vigilance := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem vigilance_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.vigilance == sk) = true ↔ sk = .vigilance := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_vigilance_iff (k : KeywordAbility) :
    (k == Keyword.vigilance) = true ↔ k = Keyword.vigilance := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.vigilance) = true ↔
      KeywordAbility.simple sk = .simple .vigilance
    rw [simpleKeyword_beq_vigilance_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem vigilance_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.vigilance == k) = true ↔ k = Keyword.vigilance := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.vigilance == sk) = true ↔
      KeywordAbility.simple sk = .simple .vigilance
    rw [vigilance_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_vigilance_symm (k : KeywordAbility) :
    (Keyword.vigilance == k) = (k == Keyword.vigilance) :=
  Bool.eq_iff_iff.mpr
    ((vigilance_beq_keyword_iff k).trans (keyword_beq_vigilance_iff k).symm)

private theorem list_countVigilance_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.vigilance then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.vigilance then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.vigilance) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_vigilance_push (ks : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .vigilance =
      KeywordAbility.countSimple ks .vigilance +
        if (k == Keyword.vigilance) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.vigilance) = true
  · simp [Keyword.vigilance] at hk ⊢
    simp [hk]
  · simp [Keyword.vigilance] at hk ⊢
    simp [hk]

private theorem hasVigilance_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasVigilance ks = ks.toList.any (· == Keyword.vigilance) := by
  unfold KeywordAbility.hasVigilance KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.vigilance == x) =
      (fun x : KeywordAbility => x == Keyword.vigilance) := by
    funext x
    exact keyword_beq_vigilance_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem hasVigilance_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasVigilance (a.push k) =
      (KeywordAbility.hasVigilance a || (k == Keyword.vigilance)) := by
  rw [hasVigilance_eq_any_list, hasVigilance_eq_any_list, Array.toList_push,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem list_countVigilance_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.vigilance) = false) :
    xs.foldl (fun n k => if k == Keyword.vigilance then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_vigilance_eq_zero_of_not_hasVigilance
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasVigilance ks = false) :
    KeywordAbility.countSimple ks .vigilance = 0 := by
  rw [hasVigilance_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countVigilance_eq_zero_of_any_false h

private theorem list_countVigilance_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.vigilance) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.vigilance then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.vigilance) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countVigilance_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.vigilance) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_vigilance_pos_of_hasVigilance {ks : Array KeywordAbility}
    (h : KeywordAbility.hasVigilance ks = true) :
    0 < KeywordAbility.countSimple ks .vigilance := by
  rw [hasVigilance_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countVigilance_pos_of_any_true h

private theorem list_filter_countVigilance_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.vigilance then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.vigilance then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.vigilance) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countVigilance_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.vigilance) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countVigilance_foldl (rest.filter p) 1,
          list_countVigilance_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_vigilance_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .vigilance ≤
      KeywordAbility.countSimple ks .vigilance := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countVigilance_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_vigilance (s : String)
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

/-! ### 1. CR 702.20a — Static Ability AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.20a: Canonical Oracle text name of `SimpleKeyword.vigilance`. -/
theorem vigilance_oracleName :
    SimpleKeyword.vigilance.oracleName = "vigilance" := rfl

/-- CR 702.20a: `SimpleKeyword.vigilance` belongs to `SimpleKeyword.all`. -/
theorem vigilance_mem_all : SimpleKeyword.vigilance ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.20a: `SimpleKeyword.ofName?` parses `"vigilance"` to `some .vigilance`. -/
theorem vigilance_ofName? :
    SimpleKeyword.ofName? "vigilance" = some .vigilance := by
  unfold SimpleKeyword.ofName?
  have htr : "vigilance".trimAscii.copy = "vigilance" :=
    trimAscii_copy_eq_self_of_no_ws_vigilance "vigilance" (by decide)
  have hlow : "vigilance".map Char.toLower = "vigilance" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.20a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Vigilance"` to
`some .vigilance`. -/
theorem vigilance_ofName?_title :
    SimpleKeyword.ofName? "Vigilance" = some .vigilance := by
  unfold SimpleKeyword.ofName?
  have htr : "Vigilance".trimAscii.copy = "Vigilance" :=
    trimAscii_copy_eq_self_of_no_ws_vigilance "Vigilance" (by decide)
  have hlow : "Vigilance".map Char.toLower = "vigilance" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.20c: Multiple instances of vigilance on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem vigilance_not_cumulative :
    SimpleKeyword.vigilance.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.20a: Layer-3 text-changing effects leave `Keyword.vigilance`
unchanged. -/
theorem applyTextChanges_vigilance (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.vigilance = Keyword.vigilance := by
  change (if tcs.isEmpty then Keyword.vigilance else _) = Keyword.vigilance
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.20a: `KeywordAbility.ofSimpleName?` parses `"vigilance"` to
`some Keyword.vigilance`. -/
theorem ofSimpleName?_vigilance :
    KeywordAbility.ofSimpleName? "vigilance" = some Keyword.vigilance := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "vigilance".trimAscii.copy = "vigilance" :=
    trimAscii_copy_eq_self_of_no_ws_vigilance "vigilance" (by decide)
  have hlow : "vigilance".map Char.toLower = "vigilance" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.vigilance_ofName?]
  rfl

/-- CR 702.20a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Vigilance"` to
`some Keyword.vigilance`. -/
theorem ofSimpleName?_vigilance_title :
    KeywordAbility.ofSimpleName? "Vigilance" = some Keyword.vigilance := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Vigilance".trimAscii.copy = "Vigilance" :=
    trimAscii_copy_eq_self_of_no_ws_vigilance "Vigilance" (by decide)
  have hlow : "Vigilance".map Char.toLower = "vigilance" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.vigilance_ofName?]
  rfl

/-- CR 702.20a: `Keyword.vigilance` matches the simple keyword tag `.simple sk` if and only if
`sk = .vigilance`. -/
theorem matchesTag_vigilance_simple_iff (sk : SimpleKeyword) :
    Keyword.vigilance.matchesTag (.simple sk) = true ↔ sk = .vigilance := by
  change (SimpleKeyword.vigilance == sk) = true ↔ sk = .vigilance
  exact vigilance_beq_simpleKeyword_iff sk

/-- CR 702.20a: `Keyword.vigilance` never matches any parameterized keyword tag. -/
theorem matchesTag_vigilance_param (pt : ParamKeywordTag) :
    Keyword.vigilance.matchesTag (.param pt) = false := rfl

/-- CR 702.20a: A keyword `kw` matches the vigilance tag `.simple .vigilance` if and only if
`kw = Keyword.vigilance`. -/
theorem matchesTag_eq_simple_vigilance_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple .vigilance) = true ↔ kw = Keyword.vigilance := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.vigilance) = true ↔
      KeywordAbility.simple sk = Keyword.vigilance
    rw [simpleKeyword_beq_vigilance_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.20a: `KeywordAbility.hasTag ks (.simple .vigilance)` agrees with
`KeywordAbility.hasVigilance ks`. -/
theorem hasTag_vigilance_eq_hasVigilance (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple .vigilance) = KeywordAbility.hasVigilance ks := by
  unfold KeywordAbility.hasTag
  rw [hasVigilance_eq_any_list, ← Array.any_toList]
  have hfun : (fun kw : KeywordAbility => kw.matchesTag (.simple .vigilance)) =
      (fun kw : KeywordAbility => kw == Keyword.vigilance) := by
    funext kw
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_vigilance_iff kw).trans (keyword_beq_vigilance_iff kw).symm)
  exact congrArg (List.any ks.toList) hfun

/-- CR 702.20a: Vigilance is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_vigilance_empty :
    KeywordAbility.expand Keyword.vigilance = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.20a: Layer-3 text-changing effects neither add nor remove vigilance
from any keyword array. -/
theorem hasVigilance_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasVigilance (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasVigilance ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.vigilance) =
        (k == Keyword.vigilance) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.vigilance) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasVigilance
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasVigilance ks
  split
  · rfl
  · rw [hasVigilance_eq_any_list, hasVigilance_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.vigilance) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.vigilance) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.20a: Layer-3 text-changing effects preserve the exact number of
vigilance instances in any keyword array. -/
theorem countSimple_applyTextChanges_vigilance (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .vigilance =
      KeywordAbility.countSimple ks .vigilance := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.vigilance) =
        (k == Keyword.vigilance) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.vigilance) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .vigilance =
    KeywordAbility.countSimple ks .vigilance
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.vigilance) = true then n + 1
          else n) =
        (if (k == Keyword.vigilance) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.vigilance) = true then n + 1
          else n) =
        (fun n k => if (k == Keyword.vigilance) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.20c — Redundancy & Deduplication of Multiple Vigilance Instances -/

/-- CR 702.20c: Multiple instances of vigilance on the same creature are redundant. -/
theorem vigilance_not_cumulative : Keyword.vigilance.isCumulative = false := rfl

/-- `KeywordAbility.hasVigilance ks = true` if and only if `Keyword.vigilance ∈ ks`. -/
theorem hasVigilance_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasVigilance ks = true ↔ Keyword.vigilance ∈ ks := by
  rw [hasVigilance_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_vigilance_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.vigilance, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .vigilance` if and only if
`KeywordAbility.hasVigilance ks = true`. -/
theorem countSimple_vigilance_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .vigilance ↔
      KeywordAbility.hasVigilance ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasVigilance ks with
    | true => rfl
    | false =>
      have hz := countSimple_vigilance_eq_zero_of_not_hasVigilance h
      omega
  · exact countSimple_vigilance_pos_of_hasVigilance

/-- CR 702.20c: Adding `Keyword.vigilance` to a keyword array that already has vigilance is a
no-op. -/
theorem add_vigilance_of_hasVigilance {ks : Array KeywordAbility}
    (h : KeywordAbility.hasVigilance ks = true) :
    KeywordAbility.add ks Keyword.vigilance = ks := by
  unfold add
  have hcont : ks.contains Keyword.vigilance = true := h
  simp [vigilance_not_cumulative, hcont]

/-- Adding `Keyword.vigilance` guarantees `hasVigilance = true`. -/
theorem add_vigilance_hasVigilance (ks : Array KeywordAbility) :
    KeywordAbility.hasVigilance (KeywordAbility.add ks Keyword.vigilance) = true := by
  by_cases h : KeywordAbility.hasVigilance ks = true
  · rw [add_vigilance_of_hasVigilance h]; exact h
  · have hfalse : ks.contains Keyword.vigilance = false := Bool.eq_false_iff.mpr h
    rw [hasVigilance_iff_mem]
    unfold add
    simp only [vigilance_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasVigilance = true` iff `ks` already had vigilance or
`k = Keyword.vigilance`. -/
theorem add_hasVigilance_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasVigilance (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasVigilance ks = true ∨ k = Keyword.vigilance := by
  rw [hasVigilance_iff_mem, hasVigilance_iff_mem]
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
      · exact (hasVigilance_iff_mem ks).mp hcont

/-- CR 702.20c: Merging two vigilance instances deduplicates to a single instance. -/
theorem merge_vigilance_dup :
    KeywordAbility.merge #[Keyword.vigilance] #[Keyword.vigilance] =
      #[Keyword.vigilance] := by
  have hv : KeywordAbility.hasVigilance #[Keyword.vigilance] = true :=
    (hasVigilance_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_vigilance_of_hasVigilance hv]

/-- CR 702.20c: Merging `#[Keyword.vigilance]` into an array that already has vigilance is a
no-op. -/
theorem merge_vigilance_of_hasVigilance {ks : Array KeywordAbility}
    (h : KeywordAbility.hasVigilance ks = true) :
    KeywordAbility.merge ks #[Keyword.vigilance] = ks := by
  unfold merge
  simp [add_vigilance_of_hasVigilance h]

private theorem foldl_add_hasVigilance_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasVigilance (xs.foldl add a) = true ↔
      KeywordAbility.hasVigilance a = true ∨ Keyword.vigilance ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasVigilance_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has vigilance iff either input array has vigilance. -/
theorem merge_hasVigilance_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasVigilance (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasVigilance a = true ∨ KeywordAbility.hasVigilance b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasVigilance_iff, Array.mem_toList_iff,
    ← hasVigilance_iff_mem]

/-- CR 702.20c: Adding `Keyword.vigilance` to an array with at most one vigilance instance
produces exactly one vigilance instance (never two). -/
theorem countSimple_add_vigilance_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .vigilance ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.vigilance) .vigilance = 1 := by
  by_cases h : KeywordAbility.hasVigilance ks = true
  · rw [add_vigilance_of_hasVigilance h]
    have hpos := countSimple_vigilance_pos_of_hasVigilance h
    omega
  · have hfalse : KeywordAbility.hasVigilance ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_vigilance_eq_zero_of_not_hasVigilance hfalse
    have hcont : ks.contains Keyword.vigilance = false := hfalse
    unfold add
    simp only [vigilance_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_vigilance_push, hz]
    have hbeq : (Keyword.vigilance == Keyword.vigilance) = true := rfl
    simp [hbeq]

/-- CR 702.20c: Adding any keyword `k` to an array with at most one vigilance instance preserves
`countSimple ... .vigilance ≤ 1`. -/
theorem countSimple_add_vigilance_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .vigilance ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .vigilance ≤ 1 := by
  by_cases hk : (k == Keyword.vigilance) = true
  · have heq : k = Keyword.vigilance := (keyword_beq_vigilance_iff k).mp hk
    subst heq
    rw [countSimple_add_vigilance_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_vigilance_push]
      have hkF : (k == Keyword.vigilance) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.20c: Merging any keyword array `b` (even containing repeated vigilance entries) into
an array `a` with at most one vigilance instance never exceeds one vigilance instance. -/
theorem countSimple_merge_vigilance_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .vigilance ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .vigilance ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_vigilance_le_one a k hle)

private theorem foldl_merge_hasVigilance_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasVigilance (xss.foldl merge acc) = true ↔
      KeywordAbility.hasVigilance acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasVigilance ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasVigilance_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hv⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hv⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hv⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hv)
      · exact Or.inr ⟨ys, hys, hv⟩

/-- `KeywordAbility.mergeAll kss` has vigilance iff some input array in `kss` has vigilance. -/
theorem mergeAll_hasVigilance_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasVigilance (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasVigilance ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasVigilance_iff]
  have hempty : KeywordAbility.hasVigilance #[] = false := by
    simp [KeywordAbility.hasVigilance, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.20c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.vigilance` instance, regardless of how many vigilance entries appear across `kss`. -/
theorem countSimple_mergeAll_vigilance_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .vigilance ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .vigilance ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .vigilance ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_vigilance_le_one acc ks hacc)

end KeywordAbility

/-! ### 3. CR 113.7a — LKI `EventObject` Consistency & `viewHasKeywordWith` -/

namespace EventObject

/-- CR 702.20a / 113.7a: `EventObject.hasSimpleKeyword o .vigilance` agrees with
`KeywordAbility.hasVigilance` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_vigilance_eq_hasVigilance (o : EventObject) :
    o.hasSimpleKeyword .vigilance = KeywordAbility.hasVigilance o.keywords := rfl

/-- CR 702.20a / 113.7a: `o.hasSimpleKeyword .vigilance = true` iff
`Keyword.vigilance ∈ o.keywords`. -/
theorem hasSimpleKeyword_vigilance_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .vigilance = true ↔ Keyword.vigilance ∈ o.keywords :=
  KeywordAbility.hasVigilance_iff_mem o.keywords

/-- CR 113.7a / 702.20a: Reconstructing a `CardDef` from an `EventObject` with `printed = none`
preserves vigilance (neither changeling merging nor toxic injection adds or removes
vigilance). -/
theorem hasSimpleKeyword_vigilance_toCardDef_none (o : EventObject) (hpr : o.printed = none) :
    o.toCardDef.hasSimpleKeyword .vigilance = o.hasSimpleKeyword .vigilance := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasVigilance (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasVigilance kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasVigilance_push]
      change (KeywordAbility.hasVigilance kws || false) = KeywordAbility.hasVigilance kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasVigilance
      (if o.changeling = true then KeywordAbility.merge o.keywords #[Keyword.changeling]
       else o.keywords) = KeywordAbility.hasVigilance o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasVigilance_iff]
      have hne : KeywordAbility.hasVigilance #[Keyword.changeling] = false := by
        rw [hasVigilance_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasVigilance o.toCardDef.keywords =
    KeywordAbility.hasVigilance o.keywords
  unfold EventObject.toCardDef
  simp only [hpr]
  rw [htoxic, hch]

/-- CR 113.7a / 702.20a: Reconstructing a `CardDef` from an `EventObject` with `printed = some c`
yields `c.hasSimpleKeyword .vigilance`. -/
theorem hasSimpleKeyword_vigilance_toCardDef_some (o : EventObject) (c : CardDef)
    (hpr : o.printed = some c) :
    o.toCardDef.hasSimpleKeyword .vigilance = c.hasSimpleKeyword .vigilance := by
  unfold EventObject.toCardDef
  simp [hpr]

end EventObject

namespace EvalExpr

/-- CR 113.7a / 702.20a: Evaluating an `ObjectPred.hasKeyword` vigilance test against any LKI
`EventObject` view agrees with `KeywordAbility.hasVigilance eo.keywords`. -/
theorem viewHasKeywordWith_lki_vigilance (ops : CharacteristicOps) (g : Game)
    (eo : EventObject) :
    viewHasKeywordWith ops g (.lki eo) (.simple .vigilance) =
      KeywordAbility.hasVigilance eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_vigilance_eq_hasVigilance]
  cases KeywordAbility.hasVigilance eo.keywords <;> rfl

/-- CR 113.7a / 702.20a: Evaluating an `ObjectPred.hasKeyword` vigilance test against any live
LKI-snapshot `GameObject` view (`o.isLkiSnapshot = true`) agrees with
`KeywordAbility.hasVigilance o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_vigilance (ops : CharacteristicOps) (g : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops g (.live o) (.simple .vigilance) =
      KeywordAbility.hasVigilance o.printed.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  simp only [hlki, ↓reduceIte]
  unfold Game.staticLkiHasKeyword
  rw [KeywordAbility.hasTag_vigilance_eq_hasVigilance]
  cases KeywordAbility.hasVigilance o.printed.keywords <;> rfl

end EvalExpr

/-! ### 4. CR 122.1b — Vigilance Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.20a: Canonical Oracle name of `CounterKind.vigilance`. -/
theorem vigilance_oracleName :
    CounterKind.vigilance.oracleName = "vigilance" := rfl

/-- CR 122.1b / 702.20a: A vigilance counter grants `Keyword.vigilance`. -/
theorem vigilance_grantedKeyword? :
    CounterKind.vigilance.grantedKeyword? = some Keyword.vigilance := rfl

/-- CR 122.1b: Only `CounterKind.vigilance` grants `Keyword.vigilance` among all counter
kinds. -/
theorem grantedKeyword?_eq_vigilance_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.vigilance ↔ k = .vigilance := by
  cases k <;> simp [grantedKeyword?, Keyword.vigilance]

/-- CR 122.1b: `(.vigilance, Keyword.vigilance)` is present in
`CounterKind.keywordCounters`. -/
theorem vigilance_mem_keywordCounters :
    (CounterKind.vigilance, Keyword.vigilance) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.vigilance]

end CounterKind

namespace Game

/-- CR 113.7a / 702.20a: `staticLkiHasKeyword` for the vigilance tag agrees with
`KeywordAbility.hasVigilance` on the LKI snapshot's frozen keywords. -/
theorem staticLkiHasKeyword_vigilance (o : GameObject) :
    staticLkiHasKeyword o (.simple .vigilance) =
      KeywordAbility.hasVigilance o.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_vigilance_eq_hasVigilance]
  cases KeywordAbility.hasVigilance o.printed.keywords <;> rfl

private theorem counterBag_count_eq_zero_of_isEmpty_vigilance {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasVigilance (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.vigilance ↔ p.1 = .vigilance) :
    KeywordAbility.hasVigilance
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasVigilance acc = true ∨
        ((.vigilance, Keyword.vigilance) ∈ entries ∧
          0 < o.status.counterCount .vigilance) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.vigilance ↔ q.1 = .vigilance :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.vigilance ↔ k = .vigilance :=
      huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasVigilance_iff]
      by_cases hk : k = .vigilance
      · subst hk
        have hkw : kw = Keyword.vigilance := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasVigilance #[Keyword.vigilance] = true :=
          (KeywordAbility.hasVigilance_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.vigilance_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.vigilance := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.vigilance, Keyword.vigilance) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoV : KeywordAbility.hasVigilance
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hv
          rw [KeywordAbility.hasVigilance_iff_mem] at hv
          split at hv
          · exact hkw (Array.eq_of_mem_replicate hv).symm
          · rw [← Array.mem_toList_iff] at hv
            simp only [List.mem_singleton] at hv
            exact hkw hv.symm
        simp only [hnoV, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .vigilance
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .vigilance) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.vigilance, Keyword.vigilance) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.20a: `keywordCounterAbilities o` grants `Keyword.vigilance` if and only if
`o` has at least one vigilance counter. -/
theorem keywordCounterAbilities_hasVigilance_iff (o : GameObject) :
    KeywordAbility.hasVigilance (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .vigilance := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .vigilance = 0 :=
      counterBag_count_eq_zero_of_isEmpty_vigilance hemp .vigilance
    simp [KeywordAbility.hasVigilance, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList,
        p.2 = Keyword.vigilance ↔ p.1 = .vigilance := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.vigilance])
    rw [foldl_keywordCounters_hasVigilance o CounterKind.keywordCounters.toList #[] huniq]
    have hmem :
        (CounterKind.vigilance, Keyword.vigilance) ∈
          CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.vigilance_mem_keywordCounters
    simp [KeywordAbility.hasVigilance, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.20c: Regardless of how many vigilance counters are on `o`,
`keywordCounterAbilities o` contains `1` vigilance instance when `o` has at least one
vigilance counter and `0` otherwise. -/
theorem keywordCounterAbilities_vigilance_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .vigilance =
      if 0 < o.status.counterCount .vigilance then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .vigilance ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .vigilance ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .vigilance ≤ 1 by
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
        · exact KeywordAbility.countSimple_merge_vigilance_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .vigilance
  · simp only [hpos, ↓reduceIte]
    have hv : KeywordAbility.hasVigilance (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasVigilance_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .vigilance :=
      (KeywordAbility.countSimple_vigilance_pos_iff _).mpr hv
    omega
  · simp only [hpos, ↓reduceIte]
    have hv : KeywordAbility.hasVigilance (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr
        (fun h => hpos ((keywordCounterAbilities_hasVigilance_iff o).mp h))
    exact countSimple_vigilance_eq_zero_of_not_hasVigilance hv

/-! ### 5. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Layer 6 & Snapshots -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies `Keyword.vigilance` as
battlefield-only for off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`). -/
theorem keywordFunctionsInZone_vigilance (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.vigilance = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.20a: Any multiplicity of `Keyword.vigilance` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_vigilance_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.vigilance) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepVigilance (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem resolveProtStepVigilance_hasVigilance (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasVigilance
        (resolveProtStepVigilance src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasVigilance acc || (k == Keyword.vigilance)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasVigilance
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasVigilance a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasVigilance_push]
        change (KeywordAbility.hasVigilance a || false) = KeywordAbility.hasVigilance a
        exact Bool.or_false _
  unfold resolveProtStepVigilance
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.vigilance) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasVigilance_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasVigilance_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasVigilance_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasVigilance_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.vigilance) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasVigilance_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasVigilance_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasVigilance_push]; exact Bool.or_false _
  | _ => exact hasVigilance_push acc _

private theorem resolveProtectionKeywords_foldl_hasVigilance (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasVigilance
        (ks.foldl (resolveProtStepVigilance src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasVigilance acc || ks.any (· == Keyword.vigilance)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepVigilance_hasVigilance, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.vigilance`. -/
theorem resolveProtectionKeywords_hasVigilance (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasVigilance (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasVigilance ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepVigilance src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasVigilance, hasVigilance_eq_any_list ks]
  have hempty : KeywordAbility.hasVigilance #[] = false := by
    simp [KeywordAbility.hasVigilance, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepVigilance_countSimple_vigilance (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
        (resolveProtStepVigilance src cmdId? dropUnchosen acc k) .vigilance =
      KeywordAbility.countSimple acc .vigilance +
        if (k == Keyword.vigilance) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .vigilance =
        KeywordAbility.countSimple a .vigilance := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_vigilance_push]
        change KeywordAbility.countSimple a .vigilance +
          (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepVigilance
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.vigilance) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_vigilance_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_vigilance_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_vigilance_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_vigilance_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.vigilance) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_vigilance_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_vigilance_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_vigilance_push]; exact Nat.add_zero _
  | _ => exact countSimple_vigilance_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_vigilance (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepVigilance src cmdId? dropUnchosen) acc) .vigilance =
      KeywordAbility.countSimple acc .vigilance +
        ks.foldl (fun n k => if k == Keyword.vigilance then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepVigilance_countSimple_vigilance]
    by_cases hk : (k == Keyword.vigilance) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countVigilance_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.vigilance`. -/
theorem resolveProtectionKeywords_countSimple_vigilance (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .vigilance =
      KeywordAbility.countSimple ks .vigilance := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepVigilance src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_vigilance]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.20a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded vigilance status. -/
theorem baseKeywordsWithCounters_lki_hasVigilance (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasVigilance (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasVigilance o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasVigilance o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.20a: A face-down masked non-LKI object has no printed vigilance in
`baseKeywordsWithCounters`; it has vigilance there iff it has a vigilance counter. -/
theorem baseKeywordsWithCounters_faceDown_hasVigilance_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasVigilance (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .vigilance := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasVigilance_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.20a: A face-up non-LKI object has vigilance in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has vigilance or it has a
vigilance counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasVigilance_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasVigilance (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasVigilance (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .vigilance := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasVigilance_iff, resolveProtectionKeywords_hasVigilance,
    keywordCounterAbilities_hasVigilance_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasVigilance_applyTextChanges]

/-- CR 113.7a / 702.20a: On an LKI snapshot, `Game.hasVigilance` evaluates directly to
`KeywordAbility.hasVigilance o.printed.keywords`. -/
theorem hasVigilance_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasVigilance o = KeywordAbility.hasVigilance o.printed.keywords := by
  unfold hasVigilance hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasVigilance o o.printed.keywords false

/-- CR 113.7a / 702.20a: Reconstructing an LKI `GameObject` from an `EventObject` snapshot via
`lkiEventObjectAsGameObject` preserves its exact `hasVigilance` status (neither changeling
merging nor toxic injection alters vigilance). -/
theorem hasVigilance_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasVigilance (lkiEventObjectAsGameObject eo prepared) =
      eo.hasSimpleKeyword .vigilance := by
  have hlki : (lkiEventObjectAsGameObject eo prepared).isLkiSnapshot = true := rfl
  rw [hasVigilance_lkiSnapshot g _ hlki]
  change KeywordAbility.hasVigilance
      (let kws := if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
                  else eo.keywords
       if eo.toxic > 0 && KeywordAbility.toxicTotal kws == 0 then kws.push (.toxic eo.toxic)
       else kws) =
    KeywordAbility.hasVigilance eo.keywords
  have hchg : KeywordAbility.hasVigilance
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasVigilance eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasVigilance_iff]
      have hno : KeywordAbility.hasVigilance #[Keyword.changeling] = false := by
        rw [hasVigilance_eq_any_list]; rfl
      simp [hno]
  generalize hkws :
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = kws at hchg ⊢
  dsimp only
  split
  · rw [hasVigilance_push, hchg]
    change (KeywordAbility.hasVigilance eo.keywords || false) =
      KeywordAbility.hasVigilance eo.keywords
    exact Bool.or_false _
  · exact hchg

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes vigilance. -/
theorem applyLayer6Removal_all_hasVigilance (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasVigilance (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasVigilance, KeywordAbility.hasSimple]

/-- CR 613.1f: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
vigilance unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_vigilance (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasVigilance
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasVigilance st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasVigilance_iff_mem, KeywordAbility.hasVigilance_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f: `"loses [keywords]"` removes vigilance when `Keyword.vigilance ∈ ks`. -/
theorem applyLayer6Removal_loseVigilance_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.vigilance ∈ ks) :
    KeywordAbility.hasVigilance
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hv
  rw [KeywordAbility.hasVigilance_iff_mem, Array.mem_filter] at hv
  rcases hv with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.vigilance (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f: `"loses [keywords]"` leaves vigilance untouched when
`Keyword.vigilance ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_vigilance (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.vigilance ∉ ks) :
    KeywordAbility.hasVigilance
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasVigilance st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasVigilance_iff_mem, KeywordAbility.hasVigilance_iff_mem,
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
        have hsk : sk = .vigilance := (simpleKeyword_beq_vigilance_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.20c: Layer-6 ability removals never increase the count of vigilance
instances. -/
theorem applyLayer6Removal_countSimple_vigilance_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .vigilance ≤
      KeywordAbility.countSimple st.kw .vigilance := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_vigilance_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_vigilance_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .vigilance ≤ _
    exact Nat.zero_le _

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains vigilance grants vigilance to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasVigilance_of_addVigilance (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasVigilance e.addKw = true) :
    KeywordAbility.hasVigilance
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasVigilance_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasVigilance_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasVigilance_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.20c: Applying any Layer-6 entry preserves the single-instance vigilance
bound `countSimple ... .vigilance ≤ 1`. -/
theorem applyLayer6Entry_countSimple_vigilance_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .vigilance ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .vigilance ≤ 1 := by
  have hbase :
      KeywordAbility.countSimple
          (applyLayer6Removal trackKw isOnBf e.rem cur).kw .vigilance ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_vigilance_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_vigilance_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_vigilance_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_vigilance_le_one _ _ hbase

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasVigilance`. -/
theorem evalLayer6Fast_hasVigilance_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasVigilance (g.evalLayer6Fast o).kw =
      KeywordAbility.hasVigilance (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasVigilance (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed vigilance. -/
theorem mkLayer6InitState_masked_hasVigilance (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasVigilance
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasVigilance, KeywordAbility.hasSimple]

/-- CR 613.1a,c,f: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasVigilance bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasVigilance (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasVigilance
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasVigilance bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasVigilance]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasVigilance_applyTextChanges]

/-- CR 613.1f / 702.20c: `mkLayer6InitState` produces at most as many vigilance instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_vigilance_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .vigilance ≤
      KeywordAbility.countSimple bc.keywords .vigilance := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_vigilance]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_vigilance]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.20c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of vigilance instances. -/
theorem finalizeLayer6State_countSimple_vigilance_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .vigilance ≤
      KeywordAbility.countSimple st.kw .vigilance := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_vigilance_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_vigilance_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_vigilance_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.20c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .vigilance ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_vigilance_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .vigilance ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .vigilance ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_vigilance_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.20c: `runLayer6Entries` preserves `countSimple ... .vigilance ≤ 1` whenever
`initState` has at most one vigilance instance and `finalize` does not increase vigilance
count. -/
theorem runLayer6Entries_countSimple_vigilance_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .vigilance ≤
      KeywordAbility.countSimple s.kw .vigilance)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .vigilance ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .vigilance ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_vigilance_le_one mode trackKw isOnBf _
            initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_vigilance_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.20c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
vigilance instance on any object whose base card (or LKI snapshot) has at most one printed
vigilance instance (`hle`), regardless of vigilance counters, Auras, Equipment, static
abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_vigilance_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .vigilance ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .vigilance ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .vigilance ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_vigilance]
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
      apply runLayer6Entries_countSimple_vigilance_le_one
      · intro s
        exact finalizeLayer6State_countSimple_vigilance_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_vigilance_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.20c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.vigilance`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed vigilance
instance (`hle`). -/
theorem evalLayer6Fast_vigilance_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .vigilance ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .vigilance ≤ 1 :=
  evalLayer6Aux_countSimple_vigilance_le_one g false .full 2 o hle

/-- CR 702.20c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.vigilance`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed vigilance
instance (`hle`). -/
theorem evalLayer6_vigilance_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .vigilance ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .vigilance ≤ 1 :=
  evalLayer6Aux_countSimple_vigilance_le_one g true .full 2 o hle

/-- CR 702.20c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.vigilance`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed vigilance
instance (`hle`). -/
theorem currentKeywords_vigilance_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .vigilance ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .vigilance ≤ 1 :=
  evalLayer6Aux_countSimple_vigilance_le_one g false .keywords 2 o hle

/-- CR 702.20c / 613.1f: Exact vigilance-instance count in `Game.currentKeywords g o` (`1` if
`g.hasVigilance o = true` and `0` if `g.hasVigilance o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed vigilance instance (`hle`). -/
theorem currentKeywords_vigilance_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .vigilance ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .vigilance =
      if g.hasVigilance o then 1 else 0 := by
  have hbound := currentKeywords_vigilance_count_le_one g o hle
  cases hv : g.hasVigilance o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .vigilance :=
      (KeywordAbility.countSimple_vigilance_pos_iff _).mpr hv
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_vigilance_eq_zero_of_not_hasVigilance hv

/-- CR 113.7a / 613.1f / 702.20a: `Game.snapshot g o` records the exact Layer-6 vigilance
status of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasVigilance_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .vigilance =
      KeywordAbility.hasVigilance (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.20a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on `EventObject.hasSimpleKeyword .vigilance`. -/
theorem snapshot_hasVigilance_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .vigilance =
      KeywordAbility.hasVigilance (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasVigilance_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.20a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` yields the exact Layer-6 vigilance status from
`g.evalLayer6 o`. -/
theorem hasVigilance_lkiEventObjectAsGameObject_snapshot (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    g.hasVigilance (lkiEventObjectAsGameObject (g.snapshot o) prepared) =
      KeywordAbility.hasVigilance (g.evalLayer6 o).kw :=
  (hasVigilance_lkiEventObjectAsGameObject g (g.snapshot o) prepared).trans
    (snapshot_hasVigilance_eq_evalLayer6 g o)

/-! ### 6. CR 508.1a / 509.1a / 702.20a–b — Attacking & Blocking Tapped-Status Boundaries -/

/-- CR 508.1a / 702.20b: A tapped creature cannot be declared as an attacker under
`Game.canAttack`, even if it has vigilance. -/
theorem canAttack_false_of_tapped (g : Game) (o : GameObject)
    (htap : o.status.tapped = true) :
    g.canAttack o = false := by
  unfold canAttack
  simp [htap]

/-- CR 508.1a: Any creature eligible to be declared as an attacker under `Game.canAttack`
must be untapped (`o.status.tapped = false`). -/
theorem canAttack_requires_untapped (g : Game) (o : GameObject)
    (h : g.canAttack o = true) :
    o.status.tapped = false := by
  cases htap : o.status.tapped with
  | false => rfl
  | true => exact absurd ((canAttack_false_of_tapped g o htap) ▸ h) Bool.noConfusion

/-- CR 302.6 / 508.1a / 702.20a: Vigilance does not bypass summoning sickness under
`Game.canAttack`. -/
theorem canAttack_false_of_summoningSickness_vigilance (g : Game) (o : GameObject)
    (hsick : g.hasSummoningSickness o = true) :
    g.canAttack o = false := by
  unfold canAttack
  simp [hsick]

/-- CR 702.3b / 508.1c / 702.20a: Vigilance does not override defender under `Game.canAttack`
when no CR 609.4 `.attackDespiteDefender` override is active. -/
theorem canAttack_false_of_defender_vigilance (g : Game) (o : GameObject)
    (hdef : g.hasDefender o = true)
    (hnoOv : g.mayAttackDespiteDefender o = false) :
    g.canAttack o = false := by
  unfold canAttack
  simp [hdef, hnoOv]

/-- CR 509.1a: A tapped creature cannot block under `Game.canBlock`. -/
theorem canBlock_false_of_tapped (g : Game) (blocker attacker : GameObject)
    (htap : blocker.status.tapped = true) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [htap]

/-- CR 509.1a / 702.20b: Any legal blocker under `Game.canBlock` must be untapped
(`blocker.status.tapped = false`), matching why remaining untapped when attacking with
vigilance preserves blocking eligibility. -/
theorem canBlock_requires_untapped (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true) :
    blocker.status.tapped = false := by
  cases htap : blocker.status.tapped with
  | false => rfl
  | true => exact absurd ((canBlock_false_of_tapped g blocker attacker htap) ▸ h) Bool.noConfusion

end Game
end Mtg.Engine
