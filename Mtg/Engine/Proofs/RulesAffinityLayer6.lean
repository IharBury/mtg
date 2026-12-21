import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.41 Affinity AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesAffinityLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.41 (Affinity)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

  - **CR 702.41a** (AST, `ParamKeywordTag.affinity` canonical Oracle name and parsing,
  `KeywordTag` matching and `hasTag` equivalence with `KeywordAbility.hasAffinity`, exact
  `KeywordAbility.expand (.affinity forWhat)` producing `#[affinityCostMod forWhat]` with zero
  triggered/activated/special-action/additional-cost/alternative-cost/spell-instruction
  expansions, Layer-3 text-change functoriality across `KeywordAbility.affinity`,
  `KeywordAbility.expand`, `hasAffinity`, `affinityCount`, and `affinityFilters` (plus
  empty-text-change invariance of `affinityCostMod`), and `EventObject` LKI consistency)
- **CR 702.41b** (cumulative multiplicity of multiple affinity instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` preserving every identical and distinct `.affinity`
  instance additively rather than deduplicating, `KeywordAbility.expandAll` emitting one
  `affinityCostMod f` per `.affinity f` instance across `Array.replicate` and arbitrary
  filter arrays `fs.map KeywordAbility.affinity`)
- **CR 122.1b** (absence of affinity keyword counters:
  `CounterKind.grantedKeyword?_ne_affinity`, `keywordCounterAbilities_hasAffinity_false`,
  `keywordCounterAbilities_affinityFilters_empty`, and `keywordCounterAbilities_affinityCount_zero`)
- **CR 101.2 / 113.6d / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a** (stack-zone
  enablement in `keywordFunctionsInZone` per CR 702.41a / 113.6d and full CR 702.178b
  zone-filter classification, zero expanded triggers, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down masking and
  face-up multiplicity preservation, `applyLayer6Removal` / `applyLayer6Entry` cumulative
  addition / `finalizeLayer6State`, `evalLayer6Fast` vs. `evalLayer6` agreement, and
  `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesAffinity`, which adds CR 702.41a–b battlefield
permanent counting (`EvalExpr.evalValue`, excluding non-battlefield zones, phased-out
permanents, and opponents' or teammates' permanents), spell cost reduction across identical
and distinct Affinity instances (printed/Layer-6, static spell grants, and next-spell grants),
explicit static-wording equivalence, peer battlefield/command-zone independence, CR 708.2 /
708.4 face-down spell cost masking, CR 613.1a,c,f face-up exile printed-keyword retention and
CR 702.41a–b face-up exile casting reduction, `ManaCost.reduceGeneric` /
`applyCastCostReductions` / `playManaCost` cost-calculation theorems, and CR 202.3 / 118.7
mana-value invariance.
-/

namespace Mtg.Engine

/-! ### Private Helpers for `KeywordAbility.affinity` -/

private def isAffinityKw : KeywordAbility → Bool
  | .affinity _ => true
  | _ => false

private def affinityFilter? : KeywordAbility → Option ObjectFilter
  | .affinity f => some f
  | _ => none

private theorem paramKeywordTag_beq_affinity_iff (pt : ParamKeywordTag) :
    (pt == ParamKeywordTag.affinity) = true ↔ pt = .affinity := by
  cases pt <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem hasAffinity_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasAffinity ks = ks.toList.any isAffinityKw := by
  unfold KeywordAbility.hasAffinity
  rw [← Array.any_toList]
  rfl

private theorem applyTextChanges_empty_objectFilter_fn :
    HasTextChange.applyTextChanges #[] = (id : ObjectFilter → ObjectFilter) :=
  funext fun _ => rfl

private theorem list_affinityCount_foldl_eq (f : Nat → KeywordAbility → Nat)
    (hf : ∀ acc k, f acc k = match k with | .affinity _ => acc + 1 | _ => acc)
    (xs : List KeywordAbility) (init : Nat) :
    xs.foldl f init = init + (xs.filterMap affinityFilter?).length := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, hf]
    cases k with
    | affinity flt =>
      rw [ih (init + 1)]
      simp [affinityFilter?]
      omega
    | _ =>
      rw [ih init]
      rfl

private theorem affinityCount_eq_filterMap_length (arr : Array KeywordAbility) :
    KeywordAbility.affinityCount arr = (arr.toList.filterMap affinityFilter?).length := by
  unfold KeywordAbility.affinityCount
  rw [← Array.foldl_toList, list_affinityCount_foldl_eq _ (fun _ k => by cases k <;> rfl)]
  simp

private theorem affinityFilters_eq_toList_filterMap (ks : Array KeywordAbility) :
    (KeywordAbility.affinityFilters ks).toList = ks.toList.filterMap affinityFilter? := by
  unfold KeywordAbility.affinityFilters
  rw [Array.toList_filterMap]
  rfl

private theorem affinityFilters_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.affinityFilters (ks.push k) =
      match k with
      | .affinity f => (KeywordAbility.affinityFilters ks).push f
      | _ => KeywordAbility.affinityFilters ks := by
  apply Array.ext'
  rw [affinityFilters_eq_toList_filterMap, Array.toList_push, List.filterMap_append]
  cases k with
  | affinity f =>
    simp [affinityFilter?, affinityFilters_eq_toList_filterMap]
  | _ =>
    simp [affinityFilter?, affinityFilters_eq_toList_filterMap]

private theorem affinityCount_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.affinityCount (ks.push k) =
      KeywordAbility.affinityCount ks + match k with | .affinity _ => 1 | _ => 0 := by
  unfold KeywordAbility.affinityCount
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  cases k <;> simp

private theorem array_filter_affinityCount_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.affinityCount (ks.filter p) ≤ KeywordAbility.affinityCount ks := by
  rw [affinityCount_eq_filterMap_length, affinityCount_eq_filterMap_length, Array.toList_filter]
  induction ks.toList with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k <;> cases h : affinityFilter? k <;> simp [h] <;> omega

/-! ### 1. CR 702.41a — Static Ability AST, Tag Metadata, Tag Matching, Expansion & Layer 3 -/

namespace ParamKeywordTag

/-- CR 702.41a: Canonical Oracle text name of `ParamKeywordTag.affinity`. -/
theorem affinity_oracleName : ParamKeywordTag.affinity.oracleName = "affinity" := rfl

/-- CR 702.41a: `ParamKeywordTag.ofOracle?` parses `"affinity"` to `some .affinity`. -/
theorem affinity_ofOracle? : ParamKeywordTag.ofOracle? "affinity" = some .affinity := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "affinity".trimAscii.copy = "affinity" :=
    trimAscii_copy_eq_self_of_no_ws "affinity" (by decide)
  have hlow : "affinity".map Char.toLower = "affinity" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.41a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Affinity"` to
`some .affinity`. -/
theorem affinity_ofOracle?_title : ParamKeywordTag.ofOracle? "Affinity" = some .affinity := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Affinity".trimAscii.copy = "Affinity" :=
    trimAscii_copy_eq_self_of_no_ws "Affinity" (by decide)
  have hlow : "Affinity".map Char.toLower = "affinity" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.41a: Layer-3 text-changing effects transform `KeywordAbility.affinity forWhat`
functorially by transforming its `[text]` filter `forWhat` while keeping it an Affinity ability. -/
theorem applyTextChanges_affinity (tcs : Array TextChange) (forWhat : ObjectFilter) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.affinity forWhat) =
      KeywordAbility.affinity (HasTextChange.applyTextChanges tcs forWhat) := by
  change (if tcs.isEmpty then KeywordAbility.affinity forWhat
    else KeywordAbility.affinity (HasTextChange.applyTextChanges tcs forWhat)) = _
  split
  · rename_i hemp
    have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs
    rfl
  · rfl

/-- CR 612.2 / 613.1c / 702.41a: Empty Layer-3 text changes leave `KeywordAbility.affinity forWhat`
unchanged. -/
theorem applyTextChanges_empty_affinity (forWhat : ObjectFilter) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.affinity forWhat) =
      KeywordAbility.affinity forWhat := rfl

/-- CR 612.2 / 613.1c / 702.41a: Empty Layer-3 text changes leave
`KeywordAbility.affinityCostMod forWhat` unchanged. -/
theorem applyTextChanges_empty_affinityCostMod (forWhat : ObjectFilter) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.affinityCostMod forWhat) =
      KeywordAbility.affinityCostMod forWhat := rfl

private theorem affinityFilter?_applyTextChanges (tcs : Array TextChange) (kw : KeywordAbility) :
    affinityFilter? (HasTextChange.applyTextChanges tcs kw) =
      (affinityFilter? kw).map (HasTextChange.applyTextChanges tcs) := by
  by_cases hemp : tcs.isEmpty = true
  · have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs
    cases kw <;> rfl
  · cases kw with
    | affinity f =>
      rw [applyTextChanges_affinity]
      rfl
    | _ =>
      change affinityFilter? (if tcs.isEmpty then _ else _) = none
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.41a: `KeywordAbility.affinity forWhat` never matches any simple keyword tag. -/
theorem matchesTag_affinity_simple (forWhat : ObjectFilter) (sk : SimpleKeyword) :
    (KeywordAbility.affinity forWhat).matchesTag (.simple sk) = false := rfl

/-- CR 702.41a: `KeywordAbility.affinity forWhat` matches `.param pt` if and only if
`pt = .affinity`. -/
theorem matchesTag_affinity_param_iff (forWhat : ObjectFilter) (pt : ParamKeywordTag) :
    (KeywordAbility.affinity forWhat).matchesTag (.param pt) = true ↔ pt = .affinity := by
  cases pt with
  | affinity => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.41a: A keyword `kw` matches the affinity tag `.param .affinity` if and only if
`kw = .affinity forWhat` for some filter `forWhat`. -/
theorem matchesTag_eq_param_affinity_iff (kw : KeywordAbility) :
    kw.matchesTag (.param .affinity) = true ↔ ∃ forWhat, kw = .affinity forWhat := by
  cases kw with
  | affinity f => exact ⟨fun _ => ⟨f, rfl⟩, fun _ => rfl⟩
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk <;> exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩

/-- CR 702.41a: `KeywordAbility.hasTag ks (.param .affinity)` agrees with
`KeywordAbility.hasAffinity ks`. -/
theorem hasTag_affinity_eq_hasAffinity (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param .affinity) = KeywordAbility.hasAffinity ks := by
  unfold KeywordAbility.hasTag
  rw [← Array.any_toList, hasAffinity_eq_any_list]
  have hfn : (fun k : KeywordAbility => k.matchesTag (.param .affinity)) = isAffinityKw := by
    funext k
    apply Bool.eq_iff_iff.mpr
    rw [matchesTag_eq_param_affinity_iff]
    cases k with
    | affinity f => exact ⟨fun _ => rfl, fun _ => ⟨f, rfl⟩⟩
    | _ => exact ⟨fun ⟨_, h⟩ => KeywordAbility.noConfusion h, fun h => Bool.noConfusion h⟩
  exact congrArg (List.any ks.toList) hfn

/-- CR 702.41a: `KeywordAbility.expand (.affinity forWhat)` expands to the single spell
cost-modifier static ability `affinityCostMod forWhat`
(`"This spell costs {1} less to cast for each [text] you control."`). -/
theorem expand_affinity (forWhat : ObjectFilter) :
    KeywordAbility.expand (.affinity forWhat) = { staticAbilities := #[affinityCostMod forWhat] } := rfl

/-- CR 702.41a: The static-abilities component of `KeywordAbility.expand (.affinity forWhat)` is
exactly `#[affinityCostMod forWhat]`. -/
theorem expand_affinity_staticAbilities (forWhat : ObjectFilter) :
    (KeywordAbility.expand (.affinity forWhat)).staticAbilities = #[affinityCostMod forWhat] := rfl

/-- CR 702.41a: Affinity is purely a static ability — `KeywordAbility.expand (.affinity forWhat)`
introduces zero triggered abilities, zero activated abilities, zero special actions, zero
additional costs, zero alternative costs, and zero spell instructions. -/
theorem expand_affinity_nonStatic_empty (forWhat : ObjectFilter) :
    (KeywordAbility.expand (.affinity forWhat)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.affinity forWhat)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.affinity forWhat)).specialActions = #[] ∧
    (KeywordAbility.expand (.affinity forWhat)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.affinity forWhat)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.affinity forWhat)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.41a: Expanding an Affinity keyword after Layer-3 text changes
produces the `affinityCostMod` for the text-changed filter `applyTextChanges tcs forWhat`. -/
theorem expand_applyTextChanges_affinity (tcs : Array TextChange) (forWhat : ObjectFilter) :
    (KeywordAbility.expand (HasTextChange.applyTextChanges tcs (.affinity forWhat))).staticAbilities =
      #[affinityCostMod (HasTextChange.applyTextChanges tcs forWhat)] := by
  rw [HasTextChange.applyTextChanges_affinity]
  rfl

/-- CR 612.2 / 613.1c / 702.41a–b: Layer-3 text-changing effects map the Affinity filters of
a keyword array element-wise without adding, removing, or reordering Affinity instances. -/
theorem affinityFilters_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.affinityFilters (HasTextChange.applyTextChanges tcs ks) =
      (KeywordAbility.affinityFilters ks).map (HasTextChange.applyTextChanges tcs) := by
  by_cases hemp : tcs.isEmpty = true
  · have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs
    have h1 : HasTextChange.applyTextChanges #[] ks = ks := rfl
    rw [h1]
    rw [applyTextChanges_empty_objectFilter_fn]
    simp
  · have hmap : HasTextChange.applyTextChanges tcs ks =
        ks.map (HasTextChange.applyTextChanges tcs) := by
      change (if tcs.isEmpty || ks.isEmpty then ks
        else ks.map (HasTextChange.applyTextChanges tcs)) = _
      by_cases hks : ks.isEmpty = true
      · have hkeq : ks = #[] := Array.isEmpty_iff.mp hks
        subst hkeq
        simp
      · simp [hemp, hks]
    rw [hmap]
    apply Array.ext'
    rw [affinityFilters_eq_toList_filterMap, Array.toList_map, Array.toList_map,
      affinityFilters_eq_toList_filterMap, List.filterMap_map]
    induction ks.toList with
    | nil => rfl
    | cons k rest ih =>
      simp only [List.filterMap_cons, Function.comp_apply,
        HasTextChange.affinityFilter?_applyTextChanges]
      cases h : affinityFilter? k with
      | none => exact ih
      | some f => simp [ih]

/-- CR 612.2 / 613.1c / 702.41a–b: Layer-3 text-changing effects preserve the exact number of
Affinity instances in any keyword array. -/
theorem affinityCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.affinityCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.affinityCount ks := by
  have hcnt : ∀ arr : Array KeywordAbility,
      KeywordAbility.affinityCount arr = (KeywordAbility.affinityFilters arr).size := fun arr => by
    rw [affinityCount_eq_filterMap_length, ← affinityFilters_eq_toList_filterMap, Array.length_toList]
  rw [hcnt, hcnt, affinityFilters_applyTextChanges, Array.size_map]

/-- CR 612.2 / 613.1c / 702.41a: Layer-3 text-changing effects neither add nor remove Affinity
from any keyword array. -/
theorem hasAffinity_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasAffinity (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasAffinity ks := by
  have hiff : ∀ arr : Array KeywordAbility,
      KeywordAbility.hasAffinity arr = !(KeywordAbility.affinityFilters arr).isEmpty := fun arr => by
    rw [hasAffinity_eq_any_list]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      Array.isEmpty_iff_size_eq_zero, ← Array.length_toList, affinityFilters_eq_toList_filterMap]
    constructor
    · rintro ⟨k, hk, his⟩
      intro hlen
      cases k with
      | affinity f =>
        have hmem : f ∈ arr.toList.filterMap affinityFilter? :=
          List.mem_filterMap.mpr ⟨.affinity f, hk, rfl⟩
        have hpos : 0 < (arr.toList.filterMap affinityFilter?).length :=
          List.length_pos_of_mem hmem
        omega
      | _ => exact Bool.noConfusion his
    · intro hne
      have hpos : 0 < (arr.toList.filterMap affinityFilter?).length := Nat.pos_of_ne_zero hne
      match hfm : arr.toList.filterMap affinityFilter? with
      | [] => rw [hfm] at hpos; simp at hpos
      | f :: _ =>
        have hmem : f ∈ arr.toList.filterMap affinityFilter? := by rw [hfm]; exact List.mem_cons_self
        rcases List.mem_filterMap.mp hmem with ⟨k, hk, hfk⟩
        cases k with
        | affinity f' => exact ⟨.affinity f', hk, rfl⟩
        | _ => cases hfk
  rw [hiff, hiff, affinityFilters_applyTextChanges]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

/-! ### 2. CR 702.41b — Cumulativity & Multiplicity Preservation of Multiple Affinity Instances -/

/-- CR 702.41b: Multiple instances of affinity on the same spell each apply
(`KeywordAbility.isCumulative = true`). -/
theorem affinity_isCumulative (forWhat : ObjectFilter) :
    (KeywordAbility.affinity forWhat).isCumulative = true := rfl

/-- `KeywordAbility.affinityCount ks` equals `(KeywordAbility.affinityFilters ks).size`. -/
theorem affinityCount_eq_affinityFilters_size (ks : Array KeywordAbility) :
    KeywordAbility.affinityCount ks = (KeywordAbility.affinityFilters ks).size := by
  rw [affinityCount_eq_filterMap_length, ← affinityFilters_eq_toList_filterMap, Array.length_toList]

/-- `KeywordAbility.hasAffinity ks = true` if and only if some `.affinity f` belongs to `ks`. -/
theorem hasAffinity_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasAffinity ks = true ↔ ∃ f, KeywordAbility.affinity f ∈ ks := by
  rw [hasAffinity_eq_any_list, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, his⟩
    cases k with
    | affinity f => exact ⟨f, Array.mem_toList_iff.mp hk⟩
    | _ => exact Bool.noConfusion his
  · rintro ⟨f, hf⟩
    exact ⟨.affinity f, Array.mem_toList_iff.mpr hf, rfl⟩

/-- `0 < KeywordAbility.affinityCount ks` if and only if `KeywordAbility.hasAffinity ks = true`. -/
theorem affinityCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.affinityCount ks ↔ KeywordAbility.hasAffinity ks = true := by
  rw [affinityCount_eq_affinityFilters_size, hasAffinity_iff_exists_mem, ← Array.length_toList,
    affinityFilters_eq_toList_filterMap]
  constructor
  · intro hpos
    match hfm : ks.toList.filterMap affinityFilter? with
    | [] => rw [hfm] at hpos; simp at hpos
    | f :: _ =>
      have hmem : f ∈ ks.toList.filterMap affinityFilter? := by rw [hfm]; exact List.mem_cons_self
      rcases List.mem_filterMap.mp hmem with ⟨k, hk, hfk⟩
      cases k with
      | affinity f' => exact ⟨f', Array.mem_toList_iff.mp hk⟩
      | _ => cases hfk
  · rintro ⟨f, hf⟩
    have hmem : f ∈ ks.toList.filterMap affinityFilter? :=
      List.mem_filterMap.mpr ⟨.affinity f, Array.mem_toList_iff.mpr hf, rfl⟩
    exact List.length_pos_of_mem hmem

/-- CR 702.41b: Adding `.affinity forWhat` to any keyword array always appends a new instance
(never deduplicating against existing identical or distinct Affinity instances). -/
theorem add_affinity (ks : Array KeywordAbility) (forWhat : ObjectFilter) :
    KeywordAbility.add ks (.affinity forWhat) = ks.push (.affinity forWhat) := by
  unfold KeywordAbility.add
  have hcum : (KeywordAbility.affinity forWhat).isCumulative = true := rfl
  simp [hcum]

/-- Adding `.affinity forWhat` guarantees `hasAffinity = true`. -/
theorem add_affinity_hasAffinity (ks : Array KeywordAbility) (forWhat : ObjectFilter) :
    KeywordAbility.hasAffinity (KeywordAbility.add ks (.affinity forWhat)) = true := by
  rw [add_affinity, hasAffinity_iff_exists_mem]
  exact ⟨forWhat, Array.mem_push_self⟩

/-- Adding any keyword `k` yields `hasAffinity = true` iff `ks` already had Affinity or
`k` is an Affinity ability. -/
theorem add_hasAffinity_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasAffinity (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasAffinity ks = true ∨ ∃ f, k = .affinity f := by
  by_cases haff : ∃ f, k = .affinity f
  · rcases haff with ⟨f, rfl⟩
    simp [add_affinity_hasAffinity]
  · constructor
    · intro h
      unfold KeywordAbility.add at h
      by_cases hcond : (k.isCumulative || !ks.contains k) = true
      · simp only [hcond, ↓reduceIte] at h
        rcases (hasAffinity_iff_exists_mem _).mp h with ⟨f, hf⟩
        rcases Array.mem_push.mp hf with hmem | heq
        · exact Or.inl ((hasAffinity_iff_exists_mem ks).mpr ⟨f, hmem⟩)
        · exact absurd ⟨f, heq.symm⟩ haff
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        exact Or.inl h
    · rintro (h | hf)
      · unfold KeywordAbility.add
        by_cases hcond : (k.isCumulative || !ks.contains k) = true
        · simp only [hcond, ↓reduceIte]
          rcases (hasAffinity_iff_exists_mem ks).mp h with ⟨f, hf⟩
          exact (hasAffinity_iff_exists_mem _).mpr ⟨f, Array.mem_push_of_mem _ hf⟩
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact h
      · exact absurd hf haff

/-- CR 702.41b: Adding `.affinity forWhat` appends `forWhat` to `affinityFilters`. -/
theorem affinityFilters_add_affinity (ks : Array KeywordAbility) (forWhat : ObjectFilter) :
    KeywordAbility.affinityFilters (KeywordAbility.add ks (.affinity forWhat)) =
      (KeywordAbility.affinityFilters ks).push forWhat := by
  rw [add_affinity, affinityFilters_push]

/-- CR 702.41b: Adding any keyword `k` appends `f` to `affinityFilters` iff `k = .affinity f`,
and leaves `affinityFilters` unchanged otherwise. -/
theorem affinityFilters_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.affinityFilters (KeywordAbility.add ks k) =
      match k with
      | .affinity f => (KeywordAbility.affinityFilters ks).push f
      | _ => KeywordAbility.affinityFilters ks := by
  have hnon : ∀ k', KeywordAbility.affinityFilters (ks.push k') = KeywordAbility.affinityFilters ks →
      KeywordAbility.affinityFilters (KeywordAbility.add ks k') = KeywordAbility.affinityFilters ks := by
    intro k' hp
    unfold KeywordAbility.add
    by_cases hc : (k'.isCumulative || !ks.contains k') = true
    · simp only [hc, ↓reduceIte, hp]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases k with
  | affinity f => exact affinityFilters_add_affinity ks f
  | _ => exact hnon _ (affinityFilters_push ks _)

/-- CR 702.41b: Adding `.affinity forWhat` strictly increments `affinityCount` by `1`. -/
theorem affinityCount_add_affinity (ks : Array KeywordAbility) (forWhat : ObjectFilter) :
    KeywordAbility.affinityCount (KeywordAbility.add ks (.affinity forWhat)) =
      KeywordAbility.affinityCount ks + 1 := by
  rw [affinityCount_eq_affinityFilters_size, affinityCount_eq_affinityFilters_size,
    affinityFilters_add_affinity, Array.size_push]

/-- CR 702.41b: Adding any keyword `k` increments `affinityCount` by `1` iff `k` is an Affinity
ability, and preserves it otherwise. -/
theorem affinityCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.affinityCount (KeywordAbility.add ks k) =
      KeywordAbility.affinityCount ks + match k with | .affinity _ => 1 | _ => 0 := by
  rw [affinityCount_eq_affinityFilters_size, affinityCount_eq_affinityFilters_size,
    affinityFilters_add]
  cases k with
  | affinity f => exact Array.size_push f
  | _ => exact (Nat.add_zero _).symm

/-- CR 702.41b: Merging two identical Affinity instances retains both instances. -/
theorem merge_affinity_dup (forWhat : ObjectFilter) :
    KeywordAbility.merge #[.affinity forWhat] #[.affinity forWhat] =
      #[.affinity forWhat, .affinity forWhat] := by
  unfold KeywordAbility.merge
  simp [add_affinity]

/-- CR 702.41b: Merging two distinct Affinity instances (e.g., Affinity for artifacts and
Affinity for Plains) retains both instances in order. -/
theorem merge_affinity_distinct (f1 f2 : ObjectFilter) :
    KeywordAbility.merge #[.affinity f1] #[.affinity f2] =
      #[.affinity f1, .affinity f2] := by
  unfold KeywordAbility.merge
  simp [add_affinity]

/-- CR 702.41b: Merging `a` and `b` concatenates their `affinityFilters` in order. -/
theorem affinityFilters_merge (a b : Array KeywordAbility) :
    KeywordAbility.affinityFilters (KeywordAbility.merge a b) =
      KeywordAbility.affinityFilters a ++ KeywordAbility.affinityFilters b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.affinityFilters (xs.foldl add acc) =
        KeywordAbility.affinityFilters acc ++ (xs.filterMap affinityFilter?).toArray by
    have h := this b.toList a
    rw [← affinityFilters_eq_toList_filterMap] at h
    simpa using h
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, affinityFilters_add]
    cases k with
    | affinity f =>
      apply Array.ext'
      simp [affinityFilter?]
    | _ =>
      rfl

/-- Merging two keyword arrays has Affinity iff either input array has Affinity. -/
theorem merge_hasAffinity_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasAffinity (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasAffinity a = true ∨ KeywordAbility.hasAffinity b = true := by
  rw [← affinityCount_pos_iff, ← affinityCount_pos_iff, ← affinityCount_pos_iff,
    affinityCount_eq_affinityFilters_size, affinityCount_eq_affinityFilters_size,
    affinityCount_eq_affinityFilters_size, affinityFilters_merge, Array.size_append]
  omega

/-- CR 702.41b: Merging `a` and `b` adds their Affinity counts exactly. -/
theorem affinityCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.affinityCount (KeywordAbility.merge a b) =
      KeywordAbility.affinityCount a + KeywordAbility.affinityCount b := by
  rw [affinityCount_eq_affinityFilters_size, affinityCount_eq_affinityFilters_size,
    affinityCount_eq_affinityFilters_size, affinityFilters_merge, Array.size_append]

/-- CR 702.41b: Merging an array of keyword arrays via `KeywordAbility.mergeAll` adds their
Affinity counts across every input array. -/
theorem affinityCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.affinityCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.affinityCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (xs : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.affinityCount (xs.foldl merge acc) =
        xs.foldl (fun n ks => n + KeywordAbility.affinityCount ks)
          (KeywordAbility.affinityCount acc) by
    have h := this kss.toList #[]
    simpa [KeywordAbility.affinityCount] using h
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons ks rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, affinityCount_merge]

private theorem mergeAll_staticAbilities_foldl_af (xs : List ExpandedKeyword)
    (acc : ExpandedKeyword) :
    (xs.foldl ExpandedKeyword.merge acc).staticAbilities =
      acc.staticAbilities ++
        (xs.foldl ExpandedKeyword.merge ExpandedKeyword.empty).staticAbilities := by
  induction xs generalizing acc with
  | nil => simp [ExpandedKeyword.empty]
  | cons e rest ih =>
    simp only [List.foldl_cons]
    rw [ih (ExpandedKeyword.merge acc e), ih (ExpandedKeyword.merge ExpandedKeyword.empty e)]
    simp [ExpandedKeyword.merge, ExpandedKeyword.empty, Array.append_assoc]

private theorem expandAll_push_staticAbilities_af (ks : Array KeywordAbility) (k : KeywordAbility) :
    (KeywordAbility.expandAll (ks.push k)).staticAbilities =
      (KeywordAbility.expandAll ks).staticAbilities ++ (KeywordAbility.expand k).staticAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_push, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- `KeywordAbility.expandAll (a ++ b)` concatenates the `staticAbilities` of `expandAll a`
and `expandAll b`. -/
theorem expandAll_append_staticAbilities_af (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).staticAbilities =
      (KeywordAbility.expandAll a).staticAbilities ++ (KeywordAbility.expandAll b).staticAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_append, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact mergeAll_staticAbilities_foldl_af (b.map expand).toList _

/-- CR 702.41a–b: Pushing `.affinity forWhat` onto `ks` appends `affinityCostMod forWhat` onto
`(KeywordAbility.expandAll ks).staticAbilities`. -/
theorem expandAll_push_affinity_staticAbilities (ks : Array KeywordAbility) (forWhat : ObjectFilter) :
    (KeywordAbility.expandAll (ks.push (.affinity forWhat))).staticAbilities =
      (KeywordAbility.expandAll ks).staticAbilities.push (affinityCostMod forWhat) := by
  rw [expandAll_push_staticAbilities_af, expand_affinity_staticAbilities]
  simp

/-- CR 702.41a–b: Expanding `n` identical instances of `.affinity forWhat` produces `n` copies
of `affinityCostMod forWhat`. -/
theorem expandAll_replicate_affinity_staticAbilities (n : Nat) (forWhat : ObjectFilter) :
    (KeywordAbility.expandAll (Array.replicate n (.affinity forWhat))).staticAbilities =
      Array.replicate n (affinityCostMod forWhat) := by
  induction n with
  | zero =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | succ m ih =>
    rw [Array.replicate_succ, expandAll_push_affinity_staticAbilities, ih, Array.replicate_succ]

/-- CR 702.41a–b: Expanding any array of Affinity instances `fs.map KeywordAbility.affinity`
(including distinct filters such as Affinity for artifacts + Affinity for Islands) produces
exactly `fs.map affinityCostMod`. -/
theorem expandAll_map_affinity_staticAbilities (fs : Array ObjectFilter) :
    (KeywordAbility.expandAll (fs.map KeywordAbility.affinity)).staticAbilities =
      fs.map affinityCostMod := by
  suffices ∀ (xs : List ObjectFilter),
      (KeywordAbility.expandAll (xs.toArray.map KeywordAbility.affinity)).staticAbilities =
        xs.toArray.map affinityCostMod by
    simpa using this fs.toList
  intro xs
  induction xs with
  | nil =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | cons f rest ih =>
    have hsplit : (f :: rest).toArray = #[f] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandAll_append_staticAbilities_af, ih, Array.map_append]
    congr 1
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.merge,
      ExpandedKeyword.empty, expand_affinity_staticAbilities]

end KeywordAbility

/-! ### 3. CR 122.1b — Absence of Affinity Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grant Affinity. -/
theorem grantedKeyword?_ne_affinity (ck : CounterKind) (forWhat : ObjectFilter) :
    ck.grantedKeyword? ≠ some (.affinity forWhat) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted ck (.affinity forWhat) rfl

end CounterKind

namespace Game

private theorem affinityFilters_replicate_nonAffinity (n : Nat) (kw : KeywordAbility)
    (hnon : ∀ f, kw ≠ .affinity f) :
    KeywordAbility.affinityFilters (Array.replicate n kw) = #[] := by
  induction n with
  | zero => simp [KeywordAbility.affinityFilters]
  | succ m ih =>
    rw [Array.replicate_succ, affinityFilters_push]
    cases kw with
    | affinity f => exact absurd rfl (hnon f)
    | _ => exact ih

private theorem keywordCounterAbilities_affinityFilters_aux (o : GameObject) :
    KeywordAbility.affinityFilters (Game.keywordCounterAbilities o) = #[] := by
  unfold Game.keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.affinityFilters]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnoAff : ∀ p ∈ CounterKind.keywordCounters.toList, ∀ f, p.2 ≠ .affinity f := by
      intro p hp f heq
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        exact CounterKind.grantedKeyword?_ne_affinity k f (heq ▸ hgk)
    suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ entries, ∀ f, p.2 ≠ .affinity f) →
        KeywordAbility.affinityFilters acc = #[] →
        KeywordAbility.affinityFilters
          (entries.foldl (fun acc (k, kw) =>
            let cnt := o.status.counterCount k
            if cnt > 0 then
              let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
              KeywordAbility.merge acc kwArr
            else acc) acc) = #[] by
      exact this CounterKind.keywordCounters.toList #[] hnoAff rfl
    intro entries
    induction entries with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hall hacc
      rcases p with ⟨k, kw⟩
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      split
      · rw [KeywordAbility.affinityFilters_merge, hacc, Array.empty_append]
        have hkw : ∀ f, kw ≠ .affinity f := hall (k, kw) List.mem_cons_self
        split
        · exact affinityFilters_replicate_nonAffinity _ kw hkw
        · exact affinityFilters_replicate_nonAffinity 1 kw hkw
      · exact hacc

/-- CR 122.1b: `Game.keywordCounterAbilities o` never contains any Affinity filter. -/
theorem keywordCounterAbilities_affinityFilters_empty (o : GameObject) :
    KeywordAbility.affinityFilters (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_affinityFilters_aux o

/-- CR 122.1b: `Game.keywordCounterAbilities o` never grants Affinity (`hasAffinity = false`). -/
theorem keywordCounterAbilities_hasAffinity_false (o : GameObject) :
    KeywordAbility.hasAffinity (Game.keywordCounterAbilities o) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.affinityCount_pos_iff _).mpr h
  rw [KeywordAbility.affinityCount_eq_affinityFilters_size,
    keywordCounterAbilities_affinityFilters_empty] at hpos
  simp at hpos

/-- CR 122.1b: `Game.keywordCounterAbilities o` contributes `0` Affinity instances. -/
theorem keywordCounterAbilities_affinityCount_zero (o : GameObject) :
    KeywordAbility.affinityCount (Game.keywordCounterAbilities o) = 0 := by
  rw [KeywordAbility.affinityCount_eq_affinityFilters_size,
    keywordCounterAbilities_affinityFilters_empty]
  rfl

/-! ### 4. CR 702.41a / CR 113.6d / CR 702.178b / CR 101.2 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 708.2a — Zone Scope, Layer 6, LKI & Snapshot Consistency -/

/-- CR 702.41a / CR 113.6d: Affinity functions while the spell is on the stack
(`keywordFunctionsInZone .stack (.affinity forWhat) = true`). -/
theorem keywordFunctionsInZone_stack_affinity (forWhat : ObjectFilter) :
    keywordFunctionsInZone .stack (.affinity forWhat) = true := rfl

/-- CR 702.178b zone filter (`keywordFunctionsInZone`): characterizes the engine's full
`keywordFunctionsInZone` classification for `.affinity forWhat` — returning `true` for
`.battlefield` (as `keywordFunctionsInZone`'s universal battlefield default) and the
`isCastableZoneKind` cast-keyword bucket shared with undaunted, convoke, and delve (`.stack`,
`.hand`, `.graveyard`, `.exile`, `.library`, `.command`), and `false` for `.ante` and `.outside`.
Runtime cost reduction in `Game.evalSpellCostMods` evaluates Affinity strictly on a stack spell
object (`zone := .stack`) and ignores `.thisSpell` modifiers on battlefield and command-zone
peers (CR 702.41a / 113.6d). -/
theorem keywordFunctionsInZone_affinity (zk : ZoneKind) (forWhat : ObjectFilter) :
    keywordFunctionsInZone zk (.affinity forWhat) =
      (zk == .battlefield || isCastableZoneKind zk) := by
  cases zk <;> rfl

/-- CR 702.178b: `keywordFunctionsInZone` returns `false` for `.affinity forWhat` in `.ante`
and `.outside`. -/
theorem keywordFunctionsInZone_affinity_ante_outside (forWhat : ObjectFilter) :
    keywordFunctionsInZone .ante (.affinity forWhat) = false ∧
    keywordFunctionsInZone .outside (.affinity forWhat) = false :=
  ⟨rfl, rfl⟩

/-- CR 702.41a: `expandedKeywordTriggers` emits zero triggered abilities for any number of
identical `.affinity forWhat` instances. -/
theorem expandedKeywordTriggers_affinity_replicate (n : Nat) (forWhat : ObjectFilter) :
    expandedKeywordTriggers (Array.replicate n (.affinity forWhat)) = #[] :=
  expandedKeywordTriggers_replicate_empty (.affinity forWhat) rfl n

/-- CR 702.41a–b: `expandedKeywordTriggers` emits zero triggered abilities for any array of
Affinity instances `fs.map KeywordAbility.affinity`. -/
theorem expandedKeywordTriggers_affinity_map (fs : Array ObjectFilter) :
    expandedKeywordTriggers (fs.map KeywordAbility.affinity) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_map]
  suffices ∀ (xs : List ObjectFilter),
      (xs.map KeywordAbility.affinity).foldl (fun acc k =>
        match k with
        | .simple .exalted | .simple .decayed | .simple .myriad | .simple .undying
        | .simple (.mechanic .persist)
        | .simple (.mechanic .battleCry) | .simple (.mechanic .melee)
        | .simple (.mechanic .storm) | .simple (.mechanic .increment)
        | .simple (.mechanic .gravestorm) | .simple (.mechanic .evolve)
        | .simple (.mechanic .ingest) | .simple (.mechanic .mentor)
        | .simple (.mechanic .jobSelect) | .simple (.mechanic .forMirrodin)
        | .simple (.mechanic .dethrone) | .simple (.mechanic .flanking)
        | .simple (.mechanic .provoke)
        | .simple (.mechanic .training) | .simple (.mechanic .ravenous)
        | .simple (.mechanic .soulbond) | .simple (.mechanic .exploit)
        | .simple (.mechanic .haunt)
        | .demonstrate | .livingWeapon
        | .squad _ | .suspend _ _ | .replicate _ | .cumulativeUpkeep _
        | .evoke _ | .champion _ | .echo _ | .partnerWith _ | .recover _
        | .counted .hideaway _ | .counted .vanishing _ | .counted .firebending _
        | .firebendingX _
        | .counted .annihilator _ | .annihilatorX _ | .counted .graft _ | .counted .modular _
        | .counted .afterlife _ | .counted .bushido _ | .counted .poisonous _
        | .counted .frenzy _ | .counted .afflict _ | .counted .rampage _
        | .counted .soulshift _ | .counted .fading _ | .counted .fabricate _
        | .counted .renown _ | .counted .mobilize _ | .mobilizeX _ | .gift _ =>
          acc ++ (KeywordAbility.expand k).triggeredAbilities
        | _ => acc) (#[] : Array TriggeredAbility) = #[] by
    exact this fs.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons f rest ih => exact ih

/-- `resolveProtectionKeywords` preserves the exact `affinityFilters` of `ks` (only resolving
source-bound `.protection` and `.hexproof` variants). -/
theorem resolveProtectionKeywords_affinityFilters (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.affinityFilters (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.affinityFilters ks := by
  unfold resolveProtectionKeywords
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.affinityFilters
        (xs.foldl (fun acc k =>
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
          | other => acc.push other) acc) =
        KeywordAbility.affinityFilters acc ++ (xs.filterMap affinityFilter?).toArray by
    have h := this ks.toList #[]
    have hemp : KeywordAbility.affinityFilters #[] = #[] := rfl
    rw [hemp, Array.empty_append, ← affinityFilters_eq_toList_filterMap] at h
    exact h.trans Array.toArray_toList
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hcolorFold : ∀ (cs : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
        KeywordAbility.affinityFilters
          (cs.foldl (fun a c =>
            if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
          KeywordAbility.affinityFilters a := by
      intro cs cmdCI
      induction cs with
      | nil => intro a; rfl
      | cons c rs ihc =>
        intro a
        simp only [List.foldl_cons]
        rw [ihc]
        split
        · rfl
        · rw [affinityFilters_push]
    rw [ih]
    split
    · cases src.status.chosenCardType with
      | some t => dsimp only; rw [affinityFilters_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [affinityFilters_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [affinityFilters_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [affinityFilters_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [affinityFilters_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [affinityFilters_push]; rfl)
    · cases cmdId? with
      | some cmdCI => dsimp only; rw [hcolorFold]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [affinityFilters_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [affinityFilters_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [affinityFilters_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [affinityFilters_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [affinityFilters_push]; rfl)
    · cases k with
      | affinity f =>
        rw [affinityFilters_push]
        apply Array.ext'
        simp [affinityFilter?]
      | _ =>
        rw [affinityFilters_push]
        rfl

/-- `resolveProtectionKeywords` preserves `KeywordAbility.affinityCount`. -/
theorem resolveProtectionKeywords_affinityCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.affinityCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.affinityCount ks := by
  rw [KeywordAbility.affinityCount_eq_affinityFilters_size,
    KeywordAbility.affinityCount_eq_affinityFilters_size,
    resolveProtectionKeywords_affinityFilters src ks dropUnchosen cmdId?]

/-- `resolveProtectionKeywords` preserves `KeywordAbility.hasAffinity`. -/
theorem resolveProtectionKeywords_hasAffinity (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasAffinity (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasAffinity ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.affinityCount_pos_iff, ← KeywordAbility.affinityCount_pos_iff,
    resolveProtectionKeywords_affinityCount src ks dropUnchosen cmdId?]

/-- CR 113.7a / 702.41a–b: On an LKI snapshot, `baseKeywordsWithCounters` preserves the exact
`affinityFilters` of `o.printed.keywords`. -/
theorem baseKeywordsWithCounters_lki_affinityFilters (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.affinityFilters (g.baseKeywordsWithCounters o) =
      KeywordAbility.affinityFilters o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_affinityFilters o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.41a: A face-down non-LKI object's `baseKeywordsWithCounters`
never has Affinity (face-down masking hides printed Affinity and no keyword counter grants it). -/
theorem baseKeywordsWithCounters_faceDown_affinityFilters_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.affinityFilters (g.baseKeywordsWithCounters o) = #[] := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  exact keywordCounterAbilities_affinityFilters_empty o

/-- CR 708.2a / 122.1b / 702.41a: A face-down non-LKI object's `baseKeywordsWithCounters` has
`hasAffinity = false` and `affinityCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_no_affinity (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasAffinity (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.affinityCount (g.baseKeywordsWithCounters o) = 0 := by
  have hempty := baseKeywordsWithCounters_faceDown_affinityFilters_empty g o hlki hfd
  have hcnt : KeywordAbility.affinityCount (g.baseKeywordsWithCounters o) = 0 := by
    rw [KeywordAbility.affinityCount_eq_affinityFilters_size, hempty]; rfl
  refine ⟨?_, hcnt⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.affinityCount_pos_iff _).mpr h
  omega

/-- CR 613.1a,c / 122.1b / 702.41a–b: A face-up non-LKI object's `baseKeywordsWithCounters`
has `affinityFilters` equal to the Layer-3 text-changed `affinityFilters` of its Layer-1 base
card (and identical `affinityCount` and `hasAffinity`). -/
theorem baseKeywordsWithCounters_faceUp_affinityFilters (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.affinityFilters (g.baseKeywordsWithCounters o) =
      (KeywordAbility.affinityFilters (g.baseCard o).keywords).map
        (HasTextChange.applyTextChanges (g.evalLayer3 o)) := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.affinityFilters_merge, resolveProtectionKeywords_affinityFilters,
    keywordCounterAbilities_affinityFilters_empty, Array.append_empty]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · have htcs : g.evalLayer3 o = #[] := Array.isEmpty_iff.mp hemp
    rw [htcs, applyTextChanges_empty_objectFilter_fn]
    simp
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.affinityFilters_applyTextChanges]

/-- CR 613.1a,c / 122.1b / 702.41b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves the exact `affinityCount` of `(g.baseCard o).keywords`. -/
theorem baseKeywordsWithCounters_faceUp_affinityCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.affinityCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.affinityCount (g.baseCard o).keywords := by
  rw [KeywordAbility.affinityCount_eq_affinityFilters_size,
    KeywordAbility.affinityCount_eq_affinityFilters_size,
    baseKeywordsWithCounters_faceUp_affinityFilters g o hlki hfd, Array.size_map]

/-- CR 613.1a,c / 122.1b / 702.41a: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves `hasAffinity` of `(g.baseCard o).keywords`. -/
theorem baseKeywordsWithCounters_faceUp_hasAffinity (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasAffinity (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasAffinity (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.affinityCount_pos_iff, ← KeywordAbility.affinityCount_pos_iff,
    baseKeywordsWithCounters_faceUp_affinityCount g o hlki hfd]

/-- CR 113.7a / 702.41a–b: On an LKI snapshot, `Game.affinityFilters` evaluates directly to
`KeywordAbility.affinityFilters o.printed.keywords`. -/
theorem affinityFilters_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.affinityFilters o = KeywordAbility.affinityFilters o.printed.keywords := by
  unfold affinityFilters currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_affinityFilters o o.printed.keywords false

/-- CR 113.7a / 702.41a–b: On an LKI snapshot, `Game.hasAffinity` and `Game.affinityCount`
evaluate directly to `o.printed.keywords`. -/
theorem hasAffinity_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasAffinity o = KeywordAbility.hasAffinity o.printed.keywords ∧
    g.affinityCount o = KeywordAbility.affinityCount o.printed.keywords := by
  have hcnt : g.affinityCount o = KeywordAbility.affinityCount o.printed.keywords := by
    unfold affinityCount
    rw [KeywordAbility.affinityCount_eq_affinityFilters_size,
      KeywordAbility.affinityCount_eq_affinityFilters_size]
    exact congrArg Array.size (affinityFilters_lkiSnapshot g o hlki)
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasAffinity
  rw [← KeywordAbility.affinityCount_pos_iff, ← KeywordAbility.affinityCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 113.7a / 702.41a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `affinityFilters`, `hasAffinity`, and `affinityCount`
whenever `eo.toxic = 0` or `eo.keywords` already carries its toxic value (in fact unconditionally
since `lkiEventObjectAsGameObject` only ever appends `.toxic _`). -/
theorem affinityFilters_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.affinityFilters (lkiEventObjectAsGameObject eo) =
      KeywordAbility.affinityFilters eo.keywords := by
  have hlki : (lkiEventObjectAsGameObject eo).isLkiSnapshot = true := rfl
  rw [affinityFilters_lkiSnapshot g _ hlki]
  unfold lkiEventObjectAsGameObject
  dsimp only
  have hpush : ∀ ks, KeywordAbility.affinityFilters
      (if (decide (eo.toxic > 0) && KeywordAbility.toxicTotal ks == 0) = true
       then ks.push (.toxic eo.toxic) else ks) = KeywordAbility.affinityFilters ks := fun ks => by
    split
    · rw [affinityFilters_push]
    · rfl
  split
  · have hch : KeywordAbility.affinityFilters #[Keyword.changeling] = #[] := rfl
    rw [hpush, KeywordAbility.affinityFilters_merge, hch, Array.append_empty]
  · exact hpush eo.keywords

/-- CR 113.7a / 702.41a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `hasAffinity` and `affinityCount`. -/
theorem hasAffinity_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasAffinity (lkiEventObjectAsGameObject eo) = KeywordAbility.hasAffinity eo.keywords ∧
    g.affinityCount (lkiEventObjectAsGameObject eo) = KeywordAbility.affinityCount eo.keywords := by
  have hflts := affinityFilters_lkiEventObjectAsGameObject g eo
  have hcnt : g.affinityCount (lkiEventObjectAsGameObject eo) =
      KeywordAbility.affinityCount eo.keywords := by
    unfold affinityCount
    rw [KeywordAbility.affinityCount_eq_affinityFilters_size,
      KeywordAbility.affinityCount_eq_affinityFilters_size]
    exact congrArg Array.size hflts
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasAffinity
  rw [← KeywordAbility.affinityCount_pos_iff, ← KeywordAbility.affinityCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed Affinity (`affinityFilters = #[]`,
`hasAffinity = false`, `affinityCount = 0`). -/
theorem mkLayer6InitState_masked_no_affinity (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.affinityFilters
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasAffinity
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.affinityCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 := by
  unfold mkLayer6InitState
  simp only [↓reduceIte]
  split <;> simp [KeywordAbility.affinityFilters, KeywordAbility.hasAffinity,
    KeywordAbility.affinityCount]

/-- CR 613.1a,c,f / 702.41a–b: For any unmasked, unstripped object, `mkLayer6InitState`
preserves the exact `affinityCount` and `hasAffinity` of `bc.keywords` whenever tracking
keywords, and maps `affinityFilters` via `applyTextChanges oTcs`. -/
theorem mkLayer6InitState_faceUp_affinity (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.affinityFilters
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      (KeywordAbility.affinityFilters bc.keywords).map (HasTextChange.applyTextChanges oTcs) ∧
    KeywordAbility.affinityCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.affinityCount bc.keywords ∧
    KeywordAbility.hasAffinity
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasAffinity bc.keywords := by
  have hflts : KeywordAbility.affinityFilters
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      (KeywordAbility.affinityFilters bc.keywords).map (HasTextChange.applyTextChanges oTcs) := by
    unfold mkLayer6InitState
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (mode == .statics && !trackKw) = false := by
      cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [resolveProtectionKeywords_affinityFilters]
    split
    · rename_i hemp
      have htcs : oTcs = #[] := Array.isEmpty_iff.mp hemp
      subst htcs
      rw [applyTextChanges_empty_objectFilter_fn]
      simp
    · exact KeywordAbility.affinityFilters_applyTextChanges oTcs bc.keywords
  have hcnt : KeywordAbility.affinityCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.affinityCount bc.keywords := by
    rw [KeywordAbility.affinityCount_eq_affinityFilters_size,
      KeywordAbility.affinityCount_eq_affinityFilters_size, hflts, Array.size_map]
  refine ⟨hflts, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.affinityCount_pos_iff, ← KeywordAbility.affinityCount_pos_iff, hcnt]

/-- CR 613.1f / 702.41a: `"loses all abilities"` (`AbilityRemoval.all`) removes all Affinity
instances. -/
theorem applyLayer6Removal_all_no_affinity (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.affinityFilters (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasAffinity (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.affinityCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 := by
  simp [applyLayer6Removal, KeywordAbility.affinityFilters, KeywordAbility.hasAffinity,
    KeywordAbility.affinityCount]

private theorem filter_affinityFilters_of_keeps_affinity (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool)
    (hkeep : ∀ f, p (.affinity f) = true) :
    KeywordAbility.affinityFilters (ks.filter p) = KeywordAbility.affinityFilters ks := by
  apply Array.ext'
  rw [affinityFilters_eq_toList_filterMap, affinityFilters_eq_toList_filterMap, Array.toList_filter]
  induction ks.toList with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases k with
    | affinity f =>
      simp [hkeep f, affinityFilter?, ih]
    | _ =>
      split <;> exact ih

/-- CR 613.1f / 702.41a: `"loses indestructible"` leaves Affinity completely untouched. -/
theorem applyLayer6Removal_loseIndestructible_preserves_affinity (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.affinityFilters
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.affinityFilters st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · exact filter_affinityFilters_of_keeps_affinity st.kw _ (fun _ => rfl)
  · rfl

/-- CR 613.1f / 702.41a: `"loses [keywords]"` leaves Affinity completely untouched whenever `ks`
contains no Affinity keyword. -/
theorem applyLayer6Removal_loseKeywords_preserves_affinity (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasAffinity ks = false) :
    KeywordAbility.affinityFilters
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.affinityFilters st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · apply filter_affinityFilters_of_keeps_affinity
    intro f
    have hnotAff : ∀ r ∈ ks, ∀ f', r ≠ KeywordAbility.affinity f' := by
      intro r hr f' heq
      subst heq
      have hhas : KeywordAbility.hasAffinity ks = true :=
        (KeywordAbility.hasAffinity_iff_exists_mem ks).mpr ⟨f', hr⟩
      rw [hhas] at hno
      exact Bool.noConfusion hno
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro h
    rw [← Array.any_toList, List.any_eq_true] at h
    rcases h with ⟨r, hr, hmatch⟩
    have hrMem : r ∈ ks := Array.mem_toList_iff.mp hr
    cases r with
    | affinity f' =>
      exact hnotAff (.affinity f') hrMem f' rfl
    | hexproof q? =>
      cases q? <;> exact Bool.noConfusion hmatch
    | protection pq =>
      cases pq <;> exact Bool.noConfusion hmatch
    | _ =>
      exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.41b: Layer-6 ability removals never increase the count of Affinity
instances. -/
theorem applyLayer6Removal_affinityCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.affinityCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.affinityCount st.kw := by
  cases rem with
  | none => exact Nat.le_refl _
  | all => simp [applyLayer6Removal, KeywordAbility.affinityCount]
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_affinityCount_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_affinityCount_le st.kw _
    · exact Nat.le_refl _

/-- CR 613.1f / 702.41a: Any Layer-6 entry whose `addKw` contains Affinity grants Affinity
to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasAffinity_of_addAffinity (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasAffinity e.addKw = true) :
    KeywordAbility.hasAffinity (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode <;> simp only [↓reduceIte] <;>
    exact (KeywordAbility.merge_hasAffinity_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.41b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` appends `e.addKw`'s `affinityFilters` cumulatively onto `cur.kw` and adds
their `affinityCount`s. -/
theorem applyLayer6Entry_affinity_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.affinityFilters (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.affinityFilters cur.kw ++ KeywordAbility.affinityFilters e.addKw ∧
    KeywordAbility.affinityCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.affinityCount cur.kw + KeywordAbility.affinityCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact ⟨KeywordAbility.affinityFilters_merge cur.kw e.addKw,
      KeywordAbility.affinityCount_merge cur.kw e.addKw⟩

/-- CR 101.2 / 613.1f / 702.41b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases the count of Affinity instances. -/
theorem finalizeLayer6State_affinityCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.affinityCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.affinityCount st.kw := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.affinityCount st'.kw ≤ KeywordAbility.affinityCount st.kw := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_affinityCount_le true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

/-- CR 613.1f / 702.41a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasAffinity`. -/
theorem evalLayer6Fast_hasAffinity_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAffinity (g.evalLayer6Fast o).kw =
      KeywordAbility.hasAffinity (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasAffinity (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.41a–b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.affinityFilters`. -/
theorem evalLayer6Fast_affinityFilters_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.affinityFilters (g.evalLayer6Fast o).kw =
      KeywordAbility.affinityFilters (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.affinityFilters (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.41b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.affinityCount`. -/
theorem evalLayer6Fast_affinityCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.affinityCount (g.evalLayer6Fast o).kw =
      KeywordAbility.affinityCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.affinityCount (g.evalLayer6Fast_kw o)

/-- CR 113.7a / 613.1f / 702.41a: `Game.snapshot g o` records the exact Layer-6 Affinity
presence of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasAffinity_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasAffinity (g.snapshot o).keywords =
      KeywordAbility.hasAffinity (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.41a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Affinity presence. -/
theorem snapshot_hasAffinity_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAffinity (g.snapshot o).keywords =
      KeywordAbility.hasAffinity (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasAffinity_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.41a–b: `Game.snapshot g o` records the exact Layer-6 Affinity
filters of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_affinityFilters_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.affinityFilters (g.snapshot o).keywords =
      KeywordAbility.affinityFilters (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.41a–b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Affinity filters. -/
theorem snapshot_affinityFilters_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.affinityFilters (g.snapshot o).keywords =
      KeywordAbility.affinityFilters (g.evalLayer6 o).kw :=
  evalLayer6Fast_affinityFilters_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.41b: `Game.snapshot g o` records the exact Layer-6 Affinity
multiplicity of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_affinityCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.affinityCount (g.snapshot o).keywords =
      KeywordAbility.affinityCount (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.41b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Affinity multiplicity. -/
theorem snapshot_affinityCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.affinityCount (g.snapshot o).keywords =
      KeywordAbility.affinityCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_affinityCount_eq_evalLayer6 g o

end Game
end Mtg.Engine
