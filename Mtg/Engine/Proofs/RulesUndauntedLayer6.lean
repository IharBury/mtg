import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.125 Undaunted AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesUndauntedLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.125 (Undaunted)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.125a** (AST, canonical Oracle name, `MechanicKeyword.ofName?`,
  `SimpleKeyword.ofName?`, `KeywordAbility.ofSimpleName?`, `KeywordTag` matching and `hasTag`
  equivalence, exact `KeywordAbility.expand Keyword.undaunted` producing `#[undauntedCostMod]`
  with zero triggered/activated/special-action/additional-cost/alternative-cost/spell-instruction
  expansions, Layer-3 text-change invariance of `Keyword.undaunted` and keyword arrays
  (plus empty-text-change invariance of `undauntedCostMod`), and `EventObject` LKI consistency)
- **CR 702.125c** (cumulative multiplicity of multiple instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` preserving every instance additively rather than
  deduplicating, and `KeywordAbility.expandAll (Array.replicate n Keyword.undaunted)` emitting
  `n` copies of `undauntedCostMod`)
- **CR 122.1b** (absence of undaunted keyword counters: `CounterKind.grantedKeyword?_ne_undaunted`,
  `keywordCounterAbilities_hasUndaunted_false`, and `keywordCounterAbilities_undauntedCount_zero`)
- **CR 101.2 / 113.6d / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a** (stack-zone
  enablement in `keywordFunctionsInZone` per CR 702.125a / 113.6d and full CR 702.178b
  zone-filter classification, zero expanded triggers, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down masking and
  face-up multiplicity preservation, `applyLayer6Removal` / `applyLayer6Entry` cumulative
  addition / `finalizeLayer6State`, `evalLayer6Fast` vs. `evalLayer6` agreement, and
  `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesUndaunted`, which adds CR 702.125a–c spell cost
reduction, CR 702.125b departed-player and CR 102.2–102.3 / 104.5 / 806.1 / 810.1 opponent
counting, explicit static-wording equivalence, peer battlefield independence, CR 708.2 / 708.4
face-down spell cost masking and face-up exile casting, `ManaCost.reduceGeneric` / `applyCastCostReductions` /
`playManaCost` cost-calculation theorems, and CR 202.3–202.4 mana-value invariance.
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.undaunted` -/

private theorem simpleKeyword_beq_undaunted_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.mechanic .undaunted) = true ↔ sk = .mechanic .undaunted :=
  simpleKeyword_beq_iff sk (.mechanic .undaunted)

private theorem keyword_beq_undaunted_iff (k : KeywordAbility) :
    (k == Keyword.undaunted) = true ↔ k = Keyword.undaunted :=
  keyword_beq_simple_iff k (.mechanic .undaunted)

private theorem hasUndaunted_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasUndaunted ks = ks.toList.any (· == Keyword.undaunted) :=
  KeywordAbility.hasSimple_eq_any_list ks (.mechanic .undaunted)

private theorem list_countSimple_undaunted_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.undaunted then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.undaunted then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.undaunted) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      exact ih init

/-! ### 1. CR 702.125a — Static Ability AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.125a: Canonical Oracle text name of `MechanicKeyword.undaunted`. -/
theorem undaunted_oracleName : MechanicKeyword.undaunted.oracleName = "undaunted" := rfl

/-- CR 702.125a: `MechanicKeyword.undaunted` belongs to `MechanicKeyword.all`. -/
theorem undaunted_mem_all : MechanicKeyword.undaunted ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .undaunted

/-- CR 702.125a: `MechanicKeyword.ofName?` parses `"undaunted"` to `some .undaunted`. -/
theorem undaunted_ofName? : MechanicKeyword.ofName? "undaunted" = some .undaunted := rfl

/-- CR 702.125c: Multiple instances of undaunted on the same spell each apply separately
(`MechanicKeyword.isCumulative = true`). -/
theorem undaunted_isCumulative : MechanicKeyword.undaunted.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.125a: Canonical Oracle text name of `SimpleKeyword.mechanic .undaunted`. -/
theorem undaunted_oracleName :
    (SimpleKeyword.mechanic .undaunted).oracleName = "undaunted" := rfl

/-- CR 702.125a: `SimpleKeyword.mechanic .undaunted` belongs to `SimpleKeyword.all`. -/
theorem undaunted_mem_all : SimpleKeyword.mechanic .undaunted ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .undaunted)

/-- CR 702.125a: `SimpleKeyword.ofName?` parses `"undaunted"` to `some (.mechanic .undaunted)`. -/
theorem undaunted_ofName? :
    SimpleKeyword.ofName? "undaunted" = some (.mechanic .undaunted) := by
  unfold SimpleKeyword.ofName?
  have htr : "undaunted".trimAscii.copy = "undaunted" :=
    trimAscii_copy_eq_self_of_no_ws "undaunted" (by decide)
  have hlow : "undaunted".map Char.toLower = "undaunted" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.125a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Undaunted"` to
`some (.mechanic .undaunted)`. -/
theorem undaunted_ofName?_title :
    SimpleKeyword.ofName? "Undaunted" = some (.mechanic .undaunted) := by
  unfold SimpleKeyword.ofName?
  have htr : "Undaunted".trimAscii.copy = "Undaunted" :=
    trimAscii_copy_eq_self_of_no_ws "Undaunted" (by decide)
  have hlow : "Undaunted".map Char.toLower = "undaunted" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.125c: Multiple instances of undaunted on the same spell each apply separately
(`SimpleKeyword.isCumulative = true`). -/
theorem undaunted_isCumulative :
    (SimpleKeyword.mechanic .undaunted).isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.125a: Layer-3 text-changing effects leave `Keyword.undaunted`
unchanged. -/
theorem applyTextChanges_undaunted (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.undaunted = Keyword.undaunted :=
  applyTextChanges_simple (.mechanic .undaunted) tcs

/-- CR 612.2 / 613.1c / 702.125a: Empty Layer-3 text changes leave `KeywordAbility.undauntedCostMod`
unchanged. -/
theorem applyTextChanges_empty_undauntedCostMod :
    HasTextChange.applyTextChanges #[] KeywordAbility.undauntedCostMod =
      KeywordAbility.undauntedCostMod := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.125a: `KeywordAbility.ofSimpleName?` parses `"undaunted"` to
`some Keyword.undaunted`. -/
theorem ofSimpleName?_undaunted :
    KeywordAbility.ofSimpleName? "undaunted" = some Keyword.undaunted := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "undaunted".trimAscii.copy = "undaunted" :=
    trimAscii_copy_eq_self_of_no_ws "undaunted" (by decide)
  have hlow : "undaunted".map Char.toLower = "undaunted" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.undaunted_ofName?]
  rfl

/-- CR 702.125a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Undaunted"` to
`some Keyword.undaunted`. -/
theorem ofSimpleName?_undaunted_title :
    KeywordAbility.ofSimpleName? "Undaunted" = some Keyword.undaunted := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Undaunted".trimAscii.copy = "Undaunted" :=
    trimAscii_copy_eq_self_of_no_ws "Undaunted" (by decide)
  have hlow : "Undaunted".map Char.toLower = "undaunted" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.undaunted_ofName?]
  rfl

/-- CR 702.125a: `Keyword.undaunted` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .undaunted`. -/
theorem matchesTag_undaunted_simple_iff (sk : SimpleKeyword) :
    Keyword.undaunted.matchesTag (.simple sk) = true ↔ sk = .mechanic .undaunted :=
  matchesTag_simple_simple_iff (.mechanic .undaunted) sk

/-- CR 702.125a: `Keyword.undaunted` never matches any parameterized keyword tag. -/
theorem matchesTag_undaunted_param (pt : ParamKeywordTag) :
    Keyword.undaunted.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .undaunted) (by decide) pt

/-- CR 702.125a: A keyword `kw` matches the undaunted tag `.simple (.mechanic .undaunted)` if
and only if `kw = Keyword.undaunted`. -/
theorem matchesTag_eq_simple_undaunted_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .undaunted)) = true ↔ kw = Keyword.undaunted := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .undaunted) = true ↔
      KeywordAbility.simple sk = Keyword.undaunted
    rw [simpleKeyword_beq_undaunted_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.125a: `KeywordAbility.hasTag ks (.simple (.mechanic .undaunted))` agrees with
`KeywordAbility.hasUndaunted ks`. -/
theorem hasTag_undaunted_eq_hasUndaunted (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .undaunted)) =
      KeywordAbility.hasUndaunted ks := by
  unfold KeywordAbility.hasTag
  rw [← Array.any_toList, hasUndaunted_eq_any_list]
  have hfn : (fun k : KeywordAbility => k.matchesTag (.simple (.mechanic .undaunted))) =
      (fun k : KeywordAbility => k == Keyword.undaunted) := by
    funext k
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_undaunted_iff k).trans (keyword_beq_undaunted_iff k).symm)
  exact congrArg (List.any ks.toList) hfn

/-- CR 702.125a: `KeywordAbility.expand Keyword.undaunted` expands to the single spell
cost-modifier static ability `undauntedCostMod`
(`"This spell costs {1} less to cast for each opponent you have."`). -/
theorem expand_undaunted :
    KeywordAbility.expand Keyword.undaunted = { staticAbilities := #[undauntedCostMod] } := rfl

/-- CR 702.125a: The static-abilities component of `KeywordAbility.expand Keyword.undaunted` is
exactly `#[undauntedCostMod]`. -/
theorem expand_undaunted_staticAbilities :
    (KeywordAbility.expand Keyword.undaunted).staticAbilities = #[undauntedCostMod] := rfl

/-- CR 702.125a: Undaunted is purely a static ability — `KeywordAbility.expand Keyword.undaunted`
introduces zero triggered abilities, zero activated abilities, zero special actions, zero
additional costs, zero alternative costs, and zero spell instructions. -/
theorem expand_undaunted_nonStatic_empty :
    (KeywordAbility.expand Keyword.undaunted).triggeredAbilities = #[] ∧
    (KeywordAbility.expand Keyword.undaunted).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.undaunted).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.undaunted).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.undaunted).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.undaunted).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.125a: Layer-3 text-changing effects neither add nor remove undaunted
from any keyword array. -/
theorem hasUndaunted_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasUndaunted (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasUndaunted ks :=
  hasSimple_applyTextChanges (.mechanic .undaunted) tcs ks

/-- CR 612.2 / 613.1c / 702.125a,c: Layer-3 text-changing effects preserve the exact number of
undaunted instances in any keyword array. -/
theorem undauntedCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.undauntedCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.undauntedCount ks :=
  countSimple_applyTextChanges (.mechanic .undaunted) tcs ks

/-! ### 2. CR 702.125c — Cumulativity & Multiplicity Preservation of Multiple Undaunted Instances -/

/-- CR 702.125c: Multiple instances of undaunted on the same spell each apply separately. -/
theorem undaunted_isCumulative : Keyword.undaunted.isCumulative = true := rfl

/-- `KeywordAbility.hasUndaunted ks = true` if and only if `Keyword.undaunted ∈ ks`. -/
theorem hasUndaunted_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasUndaunted ks = true ↔ Keyword.undaunted ∈ ks :=
  hasSimple_iff_mem (.mechanic .undaunted) ks

/-- `0 < KeywordAbility.undauntedCount ks` if and only if `KeywordAbility.hasUndaunted ks = true`. -/
theorem undauntedCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.undauntedCount ks ↔ KeywordAbility.hasUndaunted ks = true :=
  countSimple_pos_iff (.mechanic .undaunted) ks

/-- CR 702.125c: Adding `Keyword.undaunted` to any keyword array always appends a new instance
(never deduplicating against existing instances). -/
theorem add_undaunted (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.undaunted = ks.push Keyword.undaunted := by
  unfold KeywordAbility.add
  have hcum : Keyword.undaunted.isCumulative = true := rfl
  simp [hcum]

/-- Adding `Keyword.undaunted` guarantees `hasUndaunted = true`. -/
theorem add_undaunted_hasUndaunted (ks : Array KeywordAbility) :
    KeywordAbility.hasUndaunted (KeywordAbility.add ks Keyword.undaunted) = true := by
  rw [add_undaunted, hasUndaunted_iff_mem]
  exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasUndaunted = true` iff `ks` already had undaunted or
`k = Keyword.undaunted`. -/
theorem add_hasUndaunted_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasUndaunted (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasUndaunted ks = true ∨ k = Keyword.undaunted :=
  add_hasSimple_iff (.mechanic .undaunted) ks k

/-- CR 702.125c: Adding `Keyword.undaunted` to `ks` strictly increments `undauntedCount` by `1`. -/
theorem undauntedCount_add_undaunted (ks : Array KeywordAbility) :
    KeywordAbility.undauntedCount (KeywordAbility.add ks Keyword.undaunted) =
      KeywordAbility.undauntedCount ks + 1 := by
  rw [add_undaunted]
  unfold undauntedCount
  rw [countSimple_push]
  have hself : (Keyword.undaunted == KeywordAbility.simple (.mechanic .undaunted)) = true :=
    (keyword_beq_undaunted_iff Keyword.undaunted).mpr rfl
  simp [hself]

/-- CR 702.125c: Adding any keyword `k` increments `undauntedCount` by `1` iff
`k = Keyword.undaunted`, and preserves it otherwise. -/
theorem undauntedCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.undauntedCount (KeywordAbility.add ks k) =
      KeywordAbility.undauntedCount ks + if k == Keyword.undaunted then 1 else 0 := by
  by_cases hk : (k == Keyword.undaunted) = true
  · have heq : k = Keyword.undaunted := (keyword_beq_undaunted_iff k).mp hk
    subst heq
    simp only [hk, ↓reduceIte]
    exact undauntedCount_add_undaunted ks
  · have hkF : (k == KeywordAbility.simple (.mechanic .undaunted)) = false :=
      Bool.eq_false_iff.mpr hk
    have hkF' : (k == Keyword.undaunted) = false := hkF
    simp only [hkF', Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · unfold undauntedCount
      rw [countSimple_push]
      simp [hkF]
    · rfl

/-- CR 702.125c: Merging two undaunted instances retains both instances. -/
theorem merge_undaunted_dup :
    KeywordAbility.merge #[Keyword.undaunted] #[Keyword.undaunted] =
      #[Keyword.undaunted, Keyword.undaunted] := rfl

/-- Merging two keyword arrays has undaunted iff either input array has undaunted. -/
theorem merge_hasUndaunted_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasUndaunted (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasUndaunted a = true ∨ KeywordAbility.hasUndaunted b = true :=
  merge_hasSimple_iff (.mechanic .undaunted) a b

/-- CR 702.125c: Merging `a` and `b` adds their undaunted multiplicities exactly
(`undauntedCount (merge a b) = undauntedCount a + undauntedCount b`). -/
theorem undauntedCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.undauntedCount (KeywordAbility.merge a b) =
      KeywordAbility.undauntedCount a + KeywordAbility.undauntedCount b := by
  have hb : KeywordAbility.undauntedCount b =
      b.toList.foldl (fun n k => if k == Keyword.undaunted then n + 1 else n) 0 := by
    unfold undauntedCount countSimple
    rw [← Array.foldl_toList]
    rfl
  rw [hb]
  unfold merge
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.undauntedCount (xs.foldl add acc) =
        KeywordAbility.undauntedCount acc +
          xs.foldl (fun n k => if k == Keyword.undaunted then n + 1 else n) 0 by
    exact this b.toList a
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih (add acc k), undauntedCount_add]
    by_cases hk : (k == Keyword.undaunted) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countSimple_undaunted_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- `KeywordAbility.mergeAll kss` has undaunted iff some input array in `kss` has undaunted. -/
theorem mergeAll_hasUndaunted_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasUndaunted (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasUndaunted ks = true :=
  mergeAll_hasSimple_iff (.mechanic .undaunted) kss

/-- CR 702.125c: `KeywordAbility.mergeAll kss` preserves the exact sum of undaunted
multiplicities across all input keyword arrays. -/
theorem undauntedCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.undauntedCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.undauntedCount ks) 0 := by
  unfold mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility) (n : Nat),
      KeywordAbility.undauntedCount acc = n →
      KeywordAbility.undauntedCount (xss.foldl merge acc) =
        xss.foldl (fun s ks => s + KeywordAbility.undauntedCount ks) n by
    exact this kss.toList #[] 0 rfl
  intro xss
  induction xss with
  | nil => intro acc n h; exact h
  | cons ks rest ih =>
    intro acc n h
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (n + undauntedCount ks) (by rw [undauntedCount_merge, h])

/-- `Array.replicate n Keyword.undaunted` has exact `undauntedCount = n`. -/
theorem undauntedCount_replicate (n : Nat) :
    KeywordAbility.undauntedCount (Array.replicate n Keyword.undaunted) = n := by
  have hdef : KeywordAbility.undauntedCount (Array.replicate n Keyword.undaunted) =
      (List.replicate n Keyword.undaunted).foldl
        (fun n k => if k == Keyword.undaunted then n + 1 else n) 0 := by
    unfold undauntedCount countSimple
    rw [← Array.foldl_toList, Array.toList_replicate]
    rfl
  rw [hdef]
  suffices ∀ m,
      (List.replicate m Keyword.undaunted).foldl
        (fun n k => if k == Keyword.undaunted then n + 1 else n) 0 = m from this n
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hself : (Keyword.undaunted == Keyword.undaunted) = true :=
      (keyword_beq_undaunted_iff Keyword.undaunted).mpr rfl
    simp only [hself, ↓reduceIte]
    rw [list_countSimple_undaunted_foldl _ 1, ih]
    omega

/-- CR 702.125a,c: `KeywordAbility.expandAll` preserves static-ability concatenation across
keyword arrays. -/
theorem expandAll_append_staticAbilities (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).staticAbilities =
      (KeywordAbility.expandAll a).staticAbilities ++
        (KeywordAbility.expandAll b).staticAbilities := by
  unfold expandAll ExpandedKeyword.mergeAll
  rw [Array.map_append, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  suffices ∀ (xs : List ExpandedKeyword) (acc : ExpandedKeyword),
      (xs.foldl ExpandedKeyword.merge acc).staticAbilities =
        acc.staticAbilities ++ (xs.foldl ExpandedKeyword.merge ExpandedKeyword.empty).staticAbilities by
    exact this (b.map expand).toList _
  intro xs
  induction xs with
  | nil => intro acc; simp [ExpandedKeyword.empty]
  | cons e rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih (ExpandedKeyword.merge acc e), ih (ExpandedKeyword.merge ExpandedKeyword.empty e)]
    simp [ExpandedKeyword.merge, ExpandedKeyword.empty, Array.append_assoc]

/-- CR 702.125a,c: Pushing one `Keyword.undaunted` onto `ks` appends `undauntedCostMod` to
`(KeywordAbility.expandAll ks).staticAbilities`. -/
theorem expandAll_push_undaunted_staticAbilities (ks : Array KeywordAbility) :
    (KeywordAbility.expandAll (ks.push Keyword.undaunted)).staticAbilities =
      (KeywordAbility.expandAll ks).staticAbilities.push undauntedCostMod := by
  have hpush : ks.push Keyword.undaunted = ks ++ #[Keyword.undaunted] := by
    simp
  have hsing : (KeywordAbility.expandAll #[Keyword.undaunted]).staticAbilities =
      #[undauntedCostMod] := by
    simp [expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.merge, ExpandedKeyword.empty,
      expand_undaunted]
  rw [hpush, expandAll_append_staticAbilities, hsing]
  simp

/-- CR 702.125a,c: Expanding `n` instances of `Keyword.undaunted` produces exactly `n` copies
of `KeywordAbility.undauntedCostMod`. -/
theorem expandAll_replicate_undaunted_staticAbilities (n : Nat) :
    (KeywordAbility.expandAll (Array.replicate n Keyword.undaunted)).staticAbilities =
      Array.replicate n undauntedCostMod := by
  induction n with
  | zero =>
    simp [expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | succ m ih =>
    rw [Array.replicate_succ, expandAll_push_undaunted_staticAbilities, ih, Array.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 702.125a / 113.7a: `EventObject.hasSimpleKeyword o (.mechanic .undaunted)` agrees with
`KeywordAbility.hasUndaunted` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_undaunted_eq_hasUndaunted (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .undaunted) = KeywordAbility.hasUndaunted o.keywords := rfl

/-- CR 702.125a / 113.7a: `EventObject.hasSimpleKeyword o (.mechanic .undaunted) = true` if and
only if `Keyword.undaunted ∈ o.keywords`. -/
theorem hasSimpleKeyword_undaunted_iff_mem (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .undaunted) = true ↔ Keyword.undaunted ∈ o.keywords :=
  KeywordAbility.hasUndaunted_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Undaunted Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter kind in Magic grants `Keyword.undaunted`. -/
theorem grantedKeyword?_ne_undaunted (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.undaunted :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.undaunted rfl

end CounterKind

namespace Game

/-- CR 122.1b: `keywordCounterAbilities o` never grants `Keyword.undaunted` regardless of the
counters on `o`. -/
theorem keywordCounterAbilities_hasUndaunted_false (o : GameObject) :
    KeywordAbility.hasUndaunted (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .undaunted)
    CounterKind.grantedKeyword?_ne_undaunted o

/-- CR 122.1b: `keywordCounterAbilities o` always contributes `0` instances of
`Keyword.undaunted`. -/
theorem keywordCounterAbilities_undauntedCount_zero (o : GameObject) :
    KeywordAbility.undauntedCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .undaunted)
    CounterKind.grantedKeyword?_ne_undaunted o

/-! ### 4. CR 101.2 / 113.6d / 113.7a / 305.7 / 613.1a,c,f / 702.125a,c / 702.178b / 708.2a — Layer 6 -/

/-- CR 702.125a / 113.6d: `Keyword.undaunted` functions while the spell with undaunted is on the
stack (cost-modifying abilities of a spell function only on the stack). -/
theorem keywordFunctionsInZone_undaunted_stack :
    keywordFunctionsInZone .stack Keyword.undaunted = true := rfl

/-- CR 702.178b zone filter (`keywordFunctionsInZone`): characterizes the engine's full
`keywordFunctionsInZone` classification for `Keyword.undaunted` — returning `true` for
`.battlefield` (as `keywordFunctionsInZone`'s universal battlefield default) and the
`isCastableZoneKind` cast-keyword bucket shared with affinity, convoke, and delve (`.stack`,
`.hand`, `.graveyard`, `.exile`, `.library`, `.command`), and `false` for `.outside` and
`.ante`. Runtime cost reduction in `Game.evalSpellCostMods` evaluates Undaunted strictly on a
stack spell object (`zone := .stack`) and ignores `.thisSpell` modifiers on battlefield and
command-zone peers (CR 702.125a / 113.6d). -/
theorem keywordFunctionsInZone_undaunted (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.undaunted =
      (zk == .battlefield || isCastableZoneKind zk) := by
  cases zk <;> rfl

/-- CR 702.178b zone filter (`keywordFunctionsInZone`): `Keyword.undaunted` is classified as
`false` in `.outside` and `.ante`. -/
theorem keywordFunctionsInZone_undaunted_outside_ante :
    keywordFunctionsInZone .outside Keyword.undaunted = false ∧
    keywordFunctionsInZone .ante Keyword.undaunted = false := ⟨rfl, rfl⟩

/-- CR 702.125a: Any multiplicity of `Keyword.undaunted` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_undaunted_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.undaunted) = #[] :=
  expandedKeywordTriggers_replicate_empty Keyword.undaunted rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.undaunted`. -/
theorem resolveProtectionKeywords_hasUndaunted (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasUndaunted (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasUndaunted ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .undaunted) src ks dropUnchosen cmdId?

/-- CR 702.125c: Resolving source-bound protection/hexproof keywords preserves the exact count
of `Keyword.undaunted` instances. -/
theorem resolveProtectionKeywords_undauntedCount (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.undauntedCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.undauntedCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .undaunted) src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.125a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded undaunted status. -/
theorem baseKeywordsWithCounters_lki_hasUndaunted (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasUndaunted (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasUndaunted o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .undaunted) g o hlki

/-- CR 113.7a / 702.125c: On an LKI snapshot, `baseKeywordsWithCounters` preserves the exact
number of undaunted instances recorded on the snapshot. -/
theorem baseKeywordsWithCounters_lki_undauntedCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.undauntedCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.undauntedCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_undauntedCount o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.125a: A face-down masked non-LKI object has no undaunted in
`baseKeywordsWithCounters` (printed undaunted is masked and no counter grants undaunted). -/
theorem baseKeywordsWithCounters_faceDown_hasUndaunted (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasUndaunted (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .undaunted)
    CounterKind.grantedKeyword?_ne_undaunted g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.125a: A face-up non-LKI object has undaunted in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has undaunted (regardless
of Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasUndaunted (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasUndaunted (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasUndaunted (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .undaunted)
    CounterKind.grantedKeyword?_ne_undaunted g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.125c: A face-up non-LKI object's
`baseKeywordsWithCounters` has the exact same `undauntedCount` as its Layer-1 copy-evaluated
base card (regardless of Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_undauntedCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.undauntedCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.undauntedCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.undauntedCount_merge, resolveProtectionKeywords_undauntedCount,
    keywordCounterAbilities_undauntedCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.undauntedCount_applyTextChanges]

/-- CR 113.7a / 702.125a: On an LKI snapshot, `Game.hasUndaunted` evaluates directly to
`KeywordAbility.hasUndaunted o.printed.keywords`. -/
theorem hasUndaunted_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasUndaunted o = KeywordAbility.hasUndaunted o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .undaunted) g o hlki

/-- CR 113.7a / 702.125c: On an LKI snapshot, `Game.undauntedCount` evaluates directly to
`KeywordAbility.undauntedCount o.printed.keywords`. -/
theorem undauntedCount_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.undauntedCount o = KeywordAbility.undauntedCount o.printed.keywords := by
  unfold undauntedCount currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_undauntedCount o o.printed.keywords false

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed undaunted (`count = 0`). -/
theorem mkLayer6InitState_masked_hasUndaunted (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasUndaunted
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .undaunted) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped,
`mkLayer6InitState` has `undauntedCount = 0`. -/
theorem mkLayer6InitState_masked_undauntedCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.undauntedCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 := by
  simp [mkLayer6InitState, KeywordAbility.undauntedCount, KeywordAbility.countSimple]

/-- CR 613.1a,c,f / 702.125a: For any unmasked, unstripped object, `mkLayer6InitState`
preserves `KeywordAbility.hasUndaunted bc.keywords` whenever tracking keywords, regardless of
Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasUndaunted (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasUndaunted
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasUndaunted bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .undaunted) mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.125c: For any unmasked, unstripped object, `mkLayer6InitState`
preserves the exact `undauntedCount` of `bc.keywords` whenever tracking keywords, regardless
of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_undauntedCount (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.undauntedCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.undauntedCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_undauntedCount]
  split
  · rfl
  · exact KeywordAbility.undauntedCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / 702.125a: `"loses all abilities"` (`AbilityRemoval.all`) removes all undaunted
instances. -/
theorem applyLayer6Removal_all_hasUndaunted (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasUndaunted (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .undaunted) trackKw isOnBf st

/-- CR 613.1f / 702.125a: `"loses all abilities"` reduces `undauntedCount` to `0`. -/
theorem applyLayer6Removal_all_undauntedCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.undauntedCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 := by
  simp [applyLayer6Removal, KeywordAbility.undauntedCount, KeywordAbility.countSimple]

/-- CR 613.1f / 702.125a: `"loses indestructible"` leaves undaunted unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_undaunted (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasUndaunted
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasUndaunted st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .undaunted) (by decide)
    trackKw isOnBf st

/-- CR 613.1f / 702.125a: `"loses [keywords]"` removes undaunted when
`Keyword.undaunted ∈ ks`. -/
theorem applyLayer6Removal_loseUndaunted_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.undaunted ∈ ks) :
    KeywordAbility.hasUndaunted
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .undaunted) isOnBf ks st hmem

/-- CR 613.1f / 702.125a: `"loses [keywords]"` leaves undaunted untouched when
`Keyword.undaunted ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_undaunted (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.undaunted ∉ ks) :
    KeywordAbility.hasUndaunted
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasUndaunted st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .undaunted) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.125c: Layer-6 ability removals never increase the count of undaunted
instances. -/
theorem applyLayer6Removal_undauntedCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.undauntedCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.undauntedCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .undaunted) trackKw isOnBf rem st

/-- CR 613.1f / 702.125a: Any Layer-6 entry whose `addKw` contains undaunted grants undaunted
to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasUndaunted_of_addUndaunted (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasUndaunted e.addKw = true) :
    KeywordAbility.hasUndaunted
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .undaunted) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.125c: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` adds `e.addKw`'s undaunted multiplicity cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_undauntedCount_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.undauntedCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.undauntedCount cur.kw + KeywordAbility.undauntedCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by
    rw [hrem]; rfl
  cases mode with
  | keywords =>
    simp only [hr, ↓reduceIte]
    exact KeywordAbility.undauntedCount_merge cur.kw e.addKw
  | statics =>
    simp only [hr, ↓reduceIte]
    exact KeywordAbility.undauntedCount_merge cur.kw e.addKw
  | full =>
    simp only [hr, ↓reduceIte]
    exact KeywordAbility.undauntedCount_merge cur.kw e.addKw

/-- CR 101.2 / 613.1f / 702.125c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases the count of undaunted instances. -/
theorem finalizeLayer6State_undauntedCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.undauntedCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.undauntedCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .undaunted) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.125a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasUndaunted`. -/
theorem evalLayer6Fast_hasUndaunted_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasUndaunted (g.evalLayer6Fast o).kw =
      KeywordAbility.hasUndaunted (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasUndaunted (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.125c: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.undauntedCount`. -/
theorem evalLayer6Fast_undauntedCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.undauntedCount (g.evalLayer6Fast o).kw =
      KeywordAbility.undauntedCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.undauntedCount (g.evalLayer6Fast_kw o)

/-- CR 113.7a / 613.1f / 702.125a: `Game.snapshot g o` records the exact Layer-6 undaunted
status of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasUndaunted_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .undaunted) =
      KeywordAbility.hasUndaunted (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.125a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on undaunted. -/
theorem snapshot_hasUndaunted_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .undaunted) =
      KeywordAbility.hasUndaunted (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasUndaunted_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.125c: `Game.snapshot g o` records the exact Layer-6 undaunted
multiplicity of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_undauntedCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.undauntedCount (g.snapshot o).keywords =
      KeywordAbility.undauntedCount (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.125c: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on undaunted multiplicity. -/
theorem snapshot_undauntedCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.undauntedCount (g.snapshot o).keywords =
      KeywordAbility.undauntedCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_undauntedCount_eq_evalLayer6 g o

end Game
end Mtg.Engine
