import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.LayersLayer6Agreement
import Mtg.Engine.Proofs.Primitives

/-!
# CR 702.13 Intimidate Rule Proofs (`Mtg.Engine.Proofs.RulesIntimidate`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.13 (Intimidate)** and its interactions with CR 105.2c, CR 113.6,
CR 113.7a, CR 122.1b, CR 612.2 / 613.1c, CR 613.1f, and CR 708.2a:

- **CR 702.13a** (evasion ability, AST / canonical name / `ofName?` / tag
  matching / direct empty `KeywordAbility.expand` / zero expanded triggers /
  Layer-3 text-change invariance)
- **CR 702.13c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... (.mechanic .intimidate) ≤ 1` preservation, and end-to-end
  Layer-6 `currentKeywords_intimidate_count_le_one` /
  `currentKeywords_intimidate_count` whenever the base card or LKI snapshot has
  at most one printed intimidate instance)
- **CR 122.1b** (no keyword counter grants intimidate:
  `CounterKind.grantedKeyword?_ne_intimidate`,
  `keywordCounterAbilities_hasIntimidate_false`, and
  `keywordCounterAbilities_intimidate_count_zero`)
- **CR 113.6 / 113.7a / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasIntimidate_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` intimidate semantics
  and `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.13b & CR 105.2c** (combat blocking evasion in `Game.canBlock`: a
  creature with intimidate can't be blocked except by artifact creatures and/or
  creatures that share a color with it, colorless exclusion for both colorless
  intimidate attackers and colorless non-artifact blockers, necessity
  `canBlock_intimidate_requires_artifact_or_shared_color_creature`, exact
  conjunct characterization `canBlock_intimidate_clause_iff`, and asymmetry
  showing a blocker's own intimidate imposes no restriction when the attacker
  lacks intimidate).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.intimidate` -/

private theorem mechanicKeyword_beq_intimidate_iff (mk : MechanicKeyword) :
    (mk == MechanicKeyword.intimidate) = true ↔ mk = .intimidate := by
  cases mk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem intimidate_beq_mechanicKeyword_iff (mk : MechanicKeyword) :
    (MechanicKeyword.intimidate == mk) = true ↔ mk = .intimidate := by
  cases mk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem simpleKeyword_beq_intimidate_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.mechanic .intimidate) = true ↔ sk = .mechanic .intimidate := by
  cases sk with
  | mechanic mk =>
    change (mk == MechanicKeyword.intimidate) = true ↔
      SimpleKeyword.mechanic mk = .mechanic .intimidate
    rw [mechanicKeyword_beq_intimidate_iff]
    exact ⟨fun h => congrArg SimpleKeyword.mechanic h, fun h => SimpleKeyword.mechanic.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem intimidate_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.mechanic .intimidate == sk) = true ↔ sk = .mechanic .intimidate := by
  cases sk with
  | mechanic mk =>
    change (MechanicKeyword.intimidate == mk) = true ↔
      SimpleKeyword.mechanic mk = .mechanic .intimidate
    rw [intimidate_beq_mechanicKeyword_iff]
    exact ⟨fun h => congrArg SimpleKeyword.mechanic h, fun h => SimpleKeyword.mechanic.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_intimidate_iff (k : KeywordAbility) :
    (k == Keyword.intimidate) = true ↔ k = Keyword.intimidate := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .intimidate) = true ↔
      KeywordAbility.simple sk = .simple (.mechanic .intimidate)
    rw [simpleKeyword_beq_intimidate_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem intimidate_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.intimidate == k) = true ↔ k = Keyword.intimidate := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.mechanic .intimidate == sk) = true ↔
      KeywordAbility.simple sk = .simple (.mechanic .intimidate)
    rw [intimidate_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_intimidate_symm (k : KeywordAbility) :
    (Keyword.intimidate == k) = (k == Keyword.intimidate) :=
  Bool.eq_iff_iff.mpr ((intimidate_beq_keyword_iff k).trans (keyword_beq_intimidate_iff k).symm)

private theorem list_countIntimidate_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.intimidate then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.intimidate then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.intimidate) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_intimidate_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) (.mechanic .intimidate) =
      KeywordAbility.countSimple ks (.mechanic .intimidate) +
        if (k == Keyword.intimidate) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.intimidate) = true
  · simp [Keyword.intimidate] at hk ⊢
    simp [hk]
  · simp [Keyword.intimidate] at hk ⊢
    simp [hk]

private theorem hasIntimidate_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasIntimidate ks = ks.toList.any (· == Keyword.intimidate) := by
  unfold KeywordAbility.hasIntimidate KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.intimidate == x) =
      (fun x : KeywordAbility => x == Keyword.intimidate) := by
    funext x
    exact keyword_beq_intimidate_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countIntimidate_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.intimidate) = false) :
    xs.foldl (fun n k => if k == Keyword.intimidate then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_intimidate_eq_zero_of_not_hasIntimidate {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIntimidate ks = false) :
    KeywordAbility.countSimple ks (.mechanic .intimidate) = 0 := by
  rw [hasIntimidate_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countIntimidate_eq_zero_of_any_false h

private theorem list_countIntimidate_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.intimidate) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.intimidate then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.intimidate) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countIntimidate_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.intimidate) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_intimidate_pos_of_hasIntimidate {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIntimidate ks = true) :
    0 < KeywordAbility.countSimple ks (.mechanic .intimidate) := by
  rw [hasIntimidate_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countIntimidate_pos_of_any_true h

private theorem list_filter_countIntimidate_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.intimidate then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.intimidate then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.intimidate) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countIntimidate_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.intimidate) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countIntimidate_foldl (rest.filter p) 1, list_countIntimidate_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_intimidate_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) (.mechanic .intimidate) ≤
      KeywordAbility.countSimple ks (.mechanic .intimidate) := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countIntimidate_le ks.toList p

/-! ### 1. CR 702.13a — Evasion Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.13a: Canonical Oracle text name of `MechanicKeyword.intimidate`. -/
theorem intimidate_oracleName : MechanicKeyword.intimidate.oracleName = "intimidate" := rfl

/-- CR 702.13a: `MechanicKeyword.intimidate` belongs to `MechanicKeyword.all`. -/
theorem intimidate_mem_all : MechanicKeyword.intimidate ∈ MechanicKeyword.all := by
  simp [MechanicKeyword.all]

/-- CR 702.13a: `MechanicKeyword.ofName?` parses `"intimidate"` to `some .intimidate`. -/
theorem intimidate_ofName? : MechanicKeyword.ofName? "intimidate" = some .intimidate := rfl

/-- CR 702.13c: Multiple instances of intimidate on the same creature are redundant
(`MechanicKeyword.isCumulative = false`). -/
theorem intimidate_not_cumulative : MechanicKeyword.intimidate.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.13a: Canonical Oracle text name of `SimpleKeyword.mechanic .intimidate`. -/
theorem intimidate_oracleName :
    (SimpleKeyword.mechanic .intimidate).oracleName = "intimidate" := rfl

/-- CR 702.13a: `SimpleKeyword.mechanic .intimidate` belongs to `SimpleKeyword.all`. -/
theorem intimidate_mem_all : SimpleKeyword.mechanic .intimidate ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all, MechanicKeyword.all]

/-- CR 702.13c: Multiple instances of intimidate on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem intimidate_not_cumulative :
    (SimpleKeyword.mechanic .intimidate).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.13a: Layer-3 text-changing effects leave `Keyword.intimidate`
unchanged. -/
theorem applyTextChanges_intimidate (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.intimidate = Keyword.intimidate := by
  change (if tcs.isEmpty then Keyword.intimidate else _) = Keyword.intimidate
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.13a: `Keyword.intimidate` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .intimidate`. -/
theorem matchesTag_intimidate_simple_iff (sk : SimpleKeyword) :
    Keyword.intimidate.matchesTag (.simple sk) = true ↔ sk = .mechanic .intimidate := by
  change (SimpleKeyword.mechanic .intimidate == sk) = true ↔ sk = .mechanic .intimidate
  exact intimidate_beq_simpleKeyword_iff sk

/-- CR 702.13a: `Keyword.intimidate` never matches any parameterized keyword tag. -/
theorem matchesTag_intimidate_param (pt : ParamKeywordTag) :
    Keyword.intimidate.matchesTag (.param pt) = false := rfl

/-- CR 702.13a: Intimidate is a direct evasion ability with an empty `KeywordAbility.expand`
(no expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_intimidate_empty :
    KeywordAbility.expand Keyword.intimidate = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.13a: Layer-3 text-changing effects neither add nor remove
intimidate from any keyword array. -/
theorem hasIntimidate_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasIntimidate (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasIntimidate ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.intimidate) =
        (k == Keyword.intimidate) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.intimidate) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasIntimidate
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasIntimidate ks
  split
  · rfl
  · rw [hasIntimidate_eq_any_list, hasIntimidate_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.intimidate) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.intimidate) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.13a: Layer-3 text-changing effects preserve the exact number of
intimidate instances in any keyword array. -/
theorem countSimple_applyTextChanges_intimidate (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .intimidate) =
      KeywordAbility.countSimple ks (.mechanic .intimidate) := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.intimidate) =
        (k == Keyword.intimidate) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.intimidate) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      (.mechanic .intimidate) =
    KeywordAbility.countSimple ks (.mechanic .intimidate)
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.intimidate) = true then n + 1 else n) =
        (if (k == Keyword.intimidate) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k => if (HasTextChange.applyTextChanges tcs k == Keyword.intimidate) = true then n + 1 else n) =
        (fun n k => if (k == Keyword.intimidate) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.13c — Redundancy & Deduplication of Multiple Intimidate Instances -/

/-- CR 702.13c: Multiple instances of intimidate on the same creature are redundant. -/
theorem intimidate_not_cumulative : Keyword.intimidate.isCumulative = false := rfl

/-- `KeywordAbility.hasIntimidate ks = true` if and only if `Keyword.intimidate ∈ ks`. -/
theorem hasIntimidate_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasIntimidate ks = true ↔ Keyword.intimidate ∈ ks := by
  rw [hasIntimidate_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_intimidate_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.intimidate, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks (.mechanic .intimidate)` if and only if
`KeywordAbility.hasIntimidate ks = true`. -/
theorem countSimple_intimidate_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .intimidate) ↔
      KeywordAbility.hasIntimidate ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasIntimidate ks with
    | true => rfl
    | false =>
      have hz := countSimple_intimidate_eq_zero_of_not_hasIntimidate h
      omega
  · exact countSimple_intimidate_pos_of_hasIntimidate

/-- CR 702.13c: Adding `Keyword.intimidate` to a keyword array that already has intimidate is a
no-op. -/
theorem add_intimidate_of_hasIntimidate {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIntimidate ks = true) :
    KeywordAbility.add ks Keyword.intimidate = ks := by
  unfold add
  have hcont : ks.contains Keyword.intimidate = true := h
  simp [intimidate_not_cumulative, hcont]

/-- Adding `Keyword.intimidate` guarantees `hasIntimidate = true`. -/
theorem add_intimidate_hasIntimidate (ks : Array KeywordAbility) :
    KeywordAbility.hasIntimidate (KeywordAbility.add ks Keyword.intimidate) = true := by
  by_cases h : KeywordAbility.hasIntimidate ks = true
  · rw [add_intimidate_of_hasIntimidate h]; exact h
  · have hfalse : ks.contains Keyword.intimidate = false := Bool.eq_false_iff.mpr h
    rw [hasIntimidate_iff_mem]
    unfold add
    simp only [intimidate_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasIntimidate = true` iff `ks` already had intimidate or
`k = Keyword.intimidate`. -/
theorem add_hasIntimidate_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasIntimidate (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasIntimidate ks = true ∨ k = Keyword.intimidate := by
  rw [hasIntimidate_iff_mem, hasIntimidate_iff_mem]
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
      · exact (hasIntimidate_iff_mem ks).mp hcont

/-- CR 702.13c: Merging two intimidate instances deduplicates to a single instance. -/
theorem merge_intimidate_dup :
    KeywordAbility.merge #[Keyword.intimidate] #[Keyword.intimidate] = #[Keyword.intimidate] := by
  have hint : KeywordAbility.hasIntimidate #[Keyword.intimidate] = true :=
    (hasIntimidate_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_intimidate_of_hasIntimidate hint]

/-- CR 702.13c: Merging `#[Keyword.intimidate]` into an array that already has intimidate is a
no-op. -/
theorem merge_intimidate_of_hasIntimidate {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIntimidate ks = true) :
    KeywordAbility.merge ks #[Keyword.intimidate] = ks := by
  unfold merge
  simp [add_intimidate_of_hasIntimidate h]

private theorem foldl_add_hasIntimidate_iff (xs : List KeywordAbility) (a : Array KeywordAbility) :
    KeywordAbility.hasIntimidate (xs.foldl add a) = true ↔
      KeywordAbility.hasIntimidate a = true ∨ Keyword.intimidate ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasIntimidate_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has intimidate iff either input array has intimidate. -/
theorem merge_hasIntimidate_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasIntimidate (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasIntimidate a = true ∨ KeywordAbility.hasIntimidate b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasIntimidate_iff, Array.mem_toList_iff,
    ← hasIntimidate_iff_mem]

/-- CR 702.13c: Adding `Keyword.intimidate` to an array with at most one intimidate instance
produces exactly one intimidate instance (never two). -/
theorem countSimple_add_intimidate_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.intimidate)
      (.mechanic .intimidate) = 1 := by
  by_cases h : KeywordAbility.hasIntimidate ks = true
  · rw [add_intimidate_of_hasIntimidate h]
    have hpos := countSimple_intimidate_pos_of_hasIntimidate h
    omega
  · have hfalse : KeywordAbility.hasIntimidate ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_intimidate_eq_zero_of_not_hasIntimidate hfalse
    have hcont : ks.contains Keyword.intimidate = false := hfalse
    unfold add
    simp only [intimidate_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_intimidate_push, hz]
    have hbeq : (Keyword.intimidate == Keyword.intimidate) = true := rfl
    simp [hbeq]

/-- CR 702.13c: Adding any keyword `k` to an array with at most one intimidate instance preserves
`countSimple ... (.mechanic .intimidate) ≤ 1`. -/
theorem countSimple_add_intimidate_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .intimidate) ≤ 1 := by
  by_cases hk : (k == Keyword.intimidate) = true
  · have heq : k = Keyword.intimidate := (keyword_beq_intimidate_iff k).mp hk
    subst heq
    rw [countSimple_add_intimidate_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_intimidate_push]
      have hkF : (k == Keyword.intimidate) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.13c: Merging any keyword array `b` (even containing repeated intimidate entries) into an
array `a` with at most one intimidate instance never exceeds one intimidate instance. -/
theorem countSimple_merge_intimidate_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .intimidate) ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_intimidate_le_one a k hle)

private theorem foldl_merge_hasIntimidate_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasIntimidate (xss.foldl merge acc) = true ↔
      KeywordAbility.hasIntimidate acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasIntimidate ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasIntimidate_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hint⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hint⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hint⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hint)
      · exact Or.inr ⟨ys, hys, hint⟩

/-- `KeywordAbility.mergeAll kss` has intimidate iff some input array in `kss` has intimidate. -/
theorem mergeAll_hasIntimidate_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasIntimidate (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasIntimidate ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasIntimidate_iff]
  have hempty : KeywordAbility.hasIntimidate #[] = false := by
    simp [KeywordAbility.hasIntimidate, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.13c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.intimidate` instance, regardless of how many intimidate entries appear across `kss`. -/
theorem countSimple_mergeAll_intimidate_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .intimidate) ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc (.mechanic .intimidate) ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) (.mechanic .intimidate) ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_intimidate_le_one acc ks hacc)

end KeywordAbility

/-! ### 3. CR 122.1b — No Intimidate Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the 15 CR 122.1b keyword counters grants `Keyword.intimidate`. -/
theorem grantedKeyword?_ne_intimidate (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.intimidate := by
  cases k <;> simp [grantedKeyword?, Keyword.intimidate]

end CounterKind

namespace Game

private theorem foldl_keywordCounters_hasIntimidate_false (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (hnone : ∀ p ∈ entries, p.2 ≠ Keyword.intimidate)
    (hacc : KeywordAbility.hasIntimidate acc = false) :
    KeywordAbility.hasIntimidate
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
    have hrest : ∀ q ∈ rest, q.2 ≠ Keyword.intimidate :=
      fun q hq => hnone q (List.mem_cons_of_mem _ hq)
    have hkw : kw ≠ Keyword.intimidate := hnone (k, kw) List.mem_cons_self
    simp only [List.foldl_cons]
    apply ih _ hrest
    split
    · apply Bool.eq_false_iff.mpr
      intro hmem
      rw [KeywordAbility.merge_hasIntimidate_iff] at hmem
      rcases hmem with haccT | hkwArr
      · exact Bool.noConfusion (hacc.symm.trans haccT)
      · rw [KeywordAbility.hasIntimidate_iff_mem] at hkwArr
        split at hkwArr
        · exact hkw (Array.eq_of_mem_replicate hkwArr).symm
        · rw [← Array.mem_toList_iff] at hkwArr
          simp only [List.mem_singleton] at hkwArr
          exact hkw hkwArr.symm
    · exact hacc

/-- CR 122.1b / 702.13a: Keyword counters on `o` never grant `Keyword.intimidate`. -/
theorem keywordCounterAbilities_hasIntimidate_false (o : GameObject) :
    KeywordAbility.hasIntimidate (keywordCounterAbilities o) = false := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.hasIntimidate, KeywordAbility.hasSimple]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnone : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.intimidate := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp [hgk] at hmap
        subst hmap
        intro heq
        exact CounterKind.grantedKeyword?_ne_intimidate k (hgk.trans (congrArg some heq))
    exact foldl_keywordCounters_hasIntimidate_false o CounterKind.keywordCounters.toList #[]
      hnone (by simp [KeywordAbility.hasIntimidate, KeywordAbility.hasSimple])

/-- CR 122.1b / 702.13c: `keywordCounterAbilities o` always contains zero `Keyword.intimidate`
instances. -/
theorem keywordCounterAbilities_intimidate_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .intimidate) = 0 :=
  countSimple_intimidate_eq_zero_of_not_hasIntimidate
    (keywordCounterAbilities_hasIntimidate_false o)

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.13a / 702.178b: Intimidate functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_intimidate (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.intimidate = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.13a: Any multiplicity of `Keyword.intimidate` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_intimidate_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.intimidate) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepIntimidate (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem hasIntimidate_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasIntimidate (a.push k) =
      (KeywordAbility.hasIntimidate a || (k == Keyword.intimidate)) := by
  rw [hasIntimidate_eq_any_list, hasIntimidate_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepIntimidate_hasIntimidate (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasIntimidate (resolveProtStepIntimidate src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasIntimidate acc || (k == Keyword.intimidate)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasIntimidate
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasIntimidate a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasIntimidate_push]
        change (KeywordAbility.hasIntimidate a || false) = KeywordAbility.hasIntimidate a
        exact Bool.or_false _
  unfold resolveProtStepIntimidate
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.intimidate) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasIntimidate_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasIntimidate_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasIntimidate_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasIntimidate_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.intimidate) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasIntimidate_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasIntimidate_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasIntimidate_push]; exact Bool.or_false _
  | _ => exact hasIntimidate_push acc _

private theorem resolveProtectionKeywords_foldl_hasIntimidate (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasIntimidate
      (ks.foldl (resolveProtStepIntimidate src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasIntimidate acc || ks.any (· == Keyword.intimidate)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepIntimidate_hasIntimidate, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.intimidate`. -/
theorem resolveProtectionKeywords_hasIntimidate (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasIntimidate (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasIntimidate ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepIntimidate src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasIntimidate, hasIntimidate_eq_any_list ks]
  have hempty : KeywordAbility.hasIntimidate #[] = false := by
    simp [KeywordAbility.hasIntimidate, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepIntimidate_countSimple_intimidate (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
      (resolveProtStepIntimidate src cmdId? dropUnchosen acc k) (.mechanic .intimidate) =
      KeywordAbility.countSimple acc (.mechanic .intimidate) +
        if (k == Keyword.intimidate) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        (.mechanic .intimidate) =
        KeywordAbility.countSimple a (.mechanic .intimidate) := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_intimidate_push]
        change KeywordAbility.countSimple a (.mechanic .intimidate) +
          (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepIntimidate
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.intimidate) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_intimidate_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_intimidate_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_intimidate_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_intimidate_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.intimidate) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_intimidate_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_intimidate_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_intimidate_push]; exact Nat.add_zero _
  | _ => exact countSimple_intimidate_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_intimidate (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
      (ks.foldl (resolveProtStepIntimidate src cmdId? dropUnchosen) acc)
      (.mechanic .intimidate) =
      KeywordAbility.countSimple acc (.mechanic .intimidate) +
        ks.foldl (fun n k => if k == Keyword.intimidate then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepIntimidate_countSimple_intimidate]
    by_cases hk : (k == Keyword.intimidate) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countIntimidate_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.intimidate`. -/
theorem resolveProtectionKeywords_countSimple_intimidate (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
      (.mechanic .intimidate) =
      KeywordAbility.countSimple ks (.mechanic .intimidate) := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepIntimidate src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_intimidate]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.13a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded intimidate status. -/
theorem baseKeywordsWithCounters_lki_hasIntimidate (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasIntimidate (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasIntimidate o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasIntimidate o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.13a: A face-down masked non-LKI object has no intimidate in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
intimidate). -/
theorem baseKeywordsWithCounters_faceDown_hasIntimidate (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasIntimidate (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasIntimidate_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.13a: A face-up non-LKI object has intimidate in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has intimidate (regardless
of Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasIntimidate (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasIntimidate (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasIntimidate (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasIntimidate_iff, resolveProtectionKeywords_hasIntimidate,
    keywordCounterAbilities_hasIntimidate_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasIntimidate_applyTextChanges, or_false]

/-- CR 113.7a / 702.13a: On an LKI snapshot, `Game.hasIntimidate` evaluates directly to
`KeywordAbility.hasIntimidate o.printed.keywords`. -/
theorem hasIntimidate_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasIntimidate o = KeywordAbility.hasIntimidate o.printed.keywords := by
  unfold hasIntimidate hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasIntimidate o o.printed.keywords false

/-- CR 613.1f / 702.13a: `"loses all abilities"` (`AbilityRemoval.all`) removes intimidate. -/
theorem applyLayer6Removal_all_hasIntimidate (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasIntimidate (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasIntimidate, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.13a: `"loses indestructible"` leaves intimidate untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasIntimidate (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasIntimidate (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasIntimidate st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasIntimidate_iff_mem, KeywordAbility.hasIntimidate_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.13a: `"loses [keywords]"` removes intimidate when
`Keyword.intimidate ∈ ks`. -/
theorem applyLayer6Removal_loseIntimidate_hasIntimidate (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.intimidate ∈ ks) :
    KeywordAbility.hasIntimidate
      (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hint
  rw [KeywordAbility.hasIntimidate_iff_mem, Array.mem_filter] at hint
  rcases hint with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.intimidate (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.13a: `"loses [keywords]"` leaves intimidate untouched when
`Keyword.intimidate ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_intimidate (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.intimidate ∉ ks) :
    KeywordAbility.hasIntimidate
      (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasIntimidate st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasIntimidate_iff_mem, KeywordAbility.hasIntimidate_iff_mem,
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
        have hsk : sk = .mechanic .intimidate := (simpleKeyword_beq_intimidate_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.13c: Layer-6 ability removals never increase the count of intimidate
instances. -/
theorem applyLayer6Removal_countSimple_intimidate_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw
      (.mechanic .intimidate) ≤
      KeywordAbility.countSimple st.kw (.mechanic .intimidate) := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_intimidate_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_intimidate_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] (.mechanic .intimidate) ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.13a: Any Layer-6 entry whose `addKw` contains intimidate grants intimidate to
the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasIntimidate_of_addIntimidate (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasIntimidate e.addKw = true) :
    KeywordAbility.hasIntimidate (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasIntimidate_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasIntimidate_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasIntimidate_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.13c: Applying any Layer-6 entry preserves the single-instance intimidate
bound `countSimple ... (.mechanic .intimidate) ≤ 1`. -/
theorem applyLayer6Entry_countSimple_intimidate_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw
      (.mechanic .intimidate) ≤ 1 := by
  have hbase : KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf e.rem cur).kw
      (.mechanic .intimidate) ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_intimidate_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_intimidate_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_intimidate_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_intimidate_le_one _ _ hbase

/-- CR 613.1f / 702.13a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasIntimidate`. -/
theorem evalLayer6Fast_hasIntimidate_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasIntimidate (g.evalLayer6Fast o).kw =
      KeywordAbility.hasIntimidate (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasIntimidate (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed intimidate. -/
theorem mkLayer6InitState_masked_hasIntimidate (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasIntimidate
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasIntimidate, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.13c: `mkLayer6InitState` produces at most as many intimidate instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_intimidate_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw (.mechanic .intimidate) ≤
      KeywordAbility.countSimple bc.keywords (.mechanic .intimidate) := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_intimidate]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_intimidate]
        exact Nat.le_refl _

/-- CR 613.1f / 702.13c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of intimidate instances. -/
theorem finalizeLayer6State_countSimple_intimidate_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      (.mechanic .intimidate) ≤
      KeywordAbility.countSimple st.kw (.mechanic .intimidate) := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_intimidate_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_intimidate_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_intimidate_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.13c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... (.mechanic .intimidate) ≤ 1` across arbitrary numbers of grants,
counters, and removals. -/
theorem evalLayer6Loop_countSimple_intimidate_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .intimidate) ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_intimidate_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.13c: `runLayer6Entries` preserves
`countSimple ... (.mechanic .intimidate) ≤ 1` whenever `initState` has at most one intimidate
instance and `finalize` does not increase intimidate count. -/
theorem runLayer6Entries_countSimple_intimidate_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .intimidate) ≤
      KeywordAbility.countSimple s.kw (.mechanic .intimidate))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .intimidate) ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_intimidate_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_intimidate_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.13c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
intimidate instance on any object whose base card (or LKI snapshot) has at most one printed
intimidate instance, regardless of Auras, Equipment, static abilities, or continuous effects
in `g`. -/
theorem evalLayer6Aux_countSimple_intimidate_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .intimidate) ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple (evalLayer6Step g needStaticsTs mode evalPeer? o).kw
        (.mechanic .intimidate) ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_intimidate]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc : (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
          g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_intimidate_le_one
      · intro s
        exact finalizeLayer6State_countSimple_intimidate_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_intimidate_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.13c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.intimidate`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed intimidate
instance (`hle`). -/
theorem evalLayer6Fast_intimidate_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw (.mechanic .intimidate) ≤ 1 :=
  evalLayer6Aux_countSimple_intimidate_le_one g false .full 2 o hle

/-- CR 702.13c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.intimidate`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed intimidate
instance (`hle`). -/
theorem evalLayer6_intimidate_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw (.mechanic .intimidate) ≤ 1 :=
  evalLayer6Aux_countSimple_intimidate_le_one g true .full 2 o hle

/-- CR 702.13c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.intimidate`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed intimidate
instance (`hle`). -/
theorem currentKeywords_intimidate_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .intimidate) ≤ 1 :=
  evalLayer6Aux_countSimple_intimidate_le_one g false .keywords 2 o hle

/-- CR 702.13c / 613.1f: Exact intimidate-instance count in `Game.currentKeywords g o` (`1` if
`g.hasIntimidate o = true` and `0` if `g.hasIntimidate o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed intimidate instance (`hle`). -/
theorem currentKeywords_intimidate_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .intimidate) =
      if g.hasIntimidate o then 1 else 0 := by
  have hbound := currentKeywords_intimidate_count_le_one g o hle
  cases hint : g.hasIntimidate o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .intimidate) :=
      (KeywordAbility.countSimple_intimidate_pos_iff _).mpr hint
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_intimidate_eq_zero_of_not_hasIntimidate hint

/-! ### 5. CR 702.13b & CR 105.2c — Combat Blocking Evasion (`Game.canBlock`) -/

/-- CR 702.13b: A creature with intimidate can't be blocked by a non-artifact creature that shares
no color with it. -/
theorem canBlock_false_of_intimidate_nonartifact_disjoint (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasIntimidate attacker = true)
    (hnonart : g.isArtifact blocker = false)
    (hdisj : (g.colors blocker).sharesColor (g.colors attacker) = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hnonart, hdisj]

/-- CR 702.13b: Equivalent per-color formulation — if `attacker` has intimidate, `blocker` is not
an artifact, and no color belongs to both `g.colors blocker` and `g.colors attacker`, then
`blocker` can't block `attacker`. -/
theorem canBlock_false_of_intimidate_nonartifact_no_shared_color (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasIntimidate attacker = true)
    (hnonart : g.isArtifact blocker = false)
    (hno : ∀ c : Color, (g.colors blocker).contains c = true →
      (g.colors attacker).contains c = false) :
    g.canBlock blocker attacker = false := by
  have hdisj : (g.colors blocker).sharesColor (g.colors attacker) = false := by
    apply Bool.eq_false_iff.mpr
    intro hsh
    rcases (ColorSet.sharesColor_iff (g.colors blocker) (g.colors attacker)).mp hsh with
      ⟨c, hb, ha⟩
    exact Bool.noConfusion ((hno c hb).symm.trans ha)
  exact canBlock_false_of_intimidate_nonartifact_disjoint g blocker attacker hatk hnonart hdisj

/-- CR 702.13b / 105.2c: A colorless creature with intimidate (including Devoid or face-down
creatures) can't be blocked by any non-artifact creature — even another colorless creature,
because colorless is not a color. -/
theorem canBlock_false_of_intimidate_colorless_attacker_nonartifact (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasIntimidate attacker = true)
    (hcol : (g.colors attacker).isColorless = true)
    (hnonart : g.isArtifact blocker = false) :
    g.canBlock blocker attacker = false :=
  canBlock_false_of_intimidate_nonartifact_disjoint g blocker attacker hatk hnonart
    (ColorSet.sharesColor_of_isColorless_right (g.colors blocker) hcol)

/-- CR 702.13b / 105.2c: A colorless non-artifact creature can't block any creature with
intimidate. -/
theorem canBlock_false_of_intimidate_colorless_blocker_nonartifact (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasIntimidate attacker = true)
    (hcol : (g.colors blocker).isColorless = true)
    (hnonart : g.isArtifact blocker = false) :
    g.canBlock blocker attacker = false :=
  canBlock_false_of_intimidate_nonartifact_disjoint g blocker attacker hatk hnonart
    (ColorSet.sharesColor_of_isColorless_left hcol (g.colors attacker))

/-- CR 702.13b (necessity): Every legal blocker of an attacking creature with intimidate must be
an artifact or share a color with the attacker. -/
theorem canBlock_intimidate_artifact_or_sharesColor (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasIntimidate attacker = true) :
    g.isArtifact blocker = true ∨
      (g.colors blocker).sharesColor (g.colors attacker) = true := by
  cases hart : g.isArtifact blocker with
  | true => exact Or.inl rfl
  | false =>
    cases hsh : (g.colors blocker).sharesColor (g.colors attacker) with
    | true => exact Or.inr rfl
    | false =>
      exact absurd
        ((canBlock_false_of_intimidate_nonartifact_disjoint g blocker attacker hatk hart hsh) ▸ h)
        Bool.noConfusion

/-- CR 702.13b (full necessity): Every legal blocker of an attacking creature with intimidate is
a creature that is either an artifact creature or shares at least one of the five colors with
the attacker. -/
theorem canBlock_intimidate_requires_artifact_or_shared_color_creature (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasIntimidate attacker = true) :
    g.isCreature blocker = true ∧
      (g.isArtifact blocker = true ∨
        ∃ c : Color, (g.colors blocker).contains c = true ∧
          (g.colors attacker).contains c = true) := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  refine ⟨hcr, ?_⟩
  rcases canBlock_intimidate_artifact_or_sharesColor g blocker attacker h hatk with hart | hsh
  · exact Or.inl hart
  · exact Or.inr ((ColorSet.sharesColor_iff (g.colors blocker) (g.colors attacker)).mp hsh)

/-- CR 702.13b / 105.2c: Every legal blocker of a colorless attacking creature with intimidate
must be an artifact creature. -/
theorem canBlock_intimidate_colorless_attacker_requires_artifact_creature (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasIntimidate attacker = true)
    (hcol : (g.colors attacker).isColorless = true) :
    g.isArtifact blocker = true ∧ g.isCreature blocker = true := by
  rcases canBlock_intimidate_requires_artifact_or_shared_color_creature g blocker attacker h hatk with
    ⟨hcr, hart | ⟨c, hb, ha⟩⟩
  · exact ⟨hart, hcr⟩
  · have hsh : (g.colors blocker).sharesColor (g.colors attacker) = true :=
      (ColorSet.sharesColor_iff _ _).mpr ⟨c, hb, ha⟩
    have hdisj : (g.colors blocker).sharesColor (g.colors attacker) = false :=
      ColorSet.sharesColor_of_isColorless_right (g.colors blocker) hcol
    exact absurd (hdisj.symm.trans hsh) Bool.noConfusion

/-- CR 702.13b (exact conjunct characterization): The intimidate evasion conjunct in
`Game.canBlock` holds if and only if whenever `attacker` has intimidate, `blocker` is an
artifact or shares at least one color with `attacker`. (This characterizes only the intimidate
conjunct; other blocking legality conditions and evasions in `Game.canBlock` still apply.) -/
theorem canBlock_intimidate_clause_iff (g : Game) (blocker attacker : GameObject) :
    (!g.hasIntimidate attacker || g.isArtifact blocker ||
      (g.colors blocker).sharesColor (g.colors attacker)) = true ↔
      (g.hasIntimidate attacker = true →
        g.isArtifact blocker = true ∨
          ∃ c : Color, (g.colors blocker).contains c = true ∧
            (g.colors attacker).contains c = true) := by
  rw [← ColorSet.sharesColor_iff]
  cases g.hasIntimidate attacker <;>
    cases g.isArtifact blocker <;>
    cases (g.colors blocker).sharesColor (g.colors attacker) <;>
    decide

/-- CR 702.13b (asymmetry): Unlike shadow, intimidate is one-directional — a blocker's own
intimidate imposes no blocking restriction when `attacker` does not have intimidate (the
intimidate conjunct in `Game.canBlock` holds vacuously). -/
theorem canBlock_intimidate_clause_of_no_attacker_intimidate (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasIntimidate attacker = false) :
    (!g.hasIntimidate attacker || g.isArtifact blocker ||
      (g.colors blocker).sharesColor (g.colors attacker)) = true := by
  simp [hatk]

/-- CR 702.13b: Any artifact blocker satisfies the intimidate conjunct in `Game.canBlock`
regardless of the attacker's or blocker's colors. -/
theorem canBlock_intimidate_clause_of_artifact_blocker (g : Game)
    (blocker attacker : GameObject)
    (hart : g.isArtifact blocker = true) :
    (!g.hasIntimidate attacker || g.isArtifact blocker ||
      (g.colors blocker).sharesColor (g.colors attacker)) = true := by
  simp [hart]

/-- CR 702.13b: Any blocker sharing some color `c` with `attacker` satisfies the intimidate
conjunct in `Game.canBlock` regardless of whether `blocker` is an artifact. -/
theorem canBlock_intimidate_clause_of_shared_color (g : Game)
    (blocker attacker : GameObject) (c : Color)
    (hb : (g.colors blocker).contains c = true)
    (ha : (g.colors attacker).contains c = true) :
    (!g.hasIntimidate attacker || g.isArtifact blocker ||
      (g.colors blocker).sharesColor (g.colors attacker)) = true := by
  have hsh : (g.colors blocker).sharesColor (g.colors attacker) = true :=
    (ColorSet.sharesColor_iff _ _).mpr ⟨c, hb, ha⟩
  simp [hsh]

end Game
end Mtg.Engine
