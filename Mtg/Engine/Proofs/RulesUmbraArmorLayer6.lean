import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.89 Umbra Armor AST, Parsing & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesUmbraArmorLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the
`Mtg.Engine.GameCore`-tier subrules of **CR 702.89 (Umbra armor)**
(`Game/Layers/Snapshot.lean` + `Proofs/RulesSimpleKeywordLayer6.lean`,
completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.89a** (AST, canonical Oracle name `"umbra armor"`, `MechanicKeyword.ofName?` /
  `SimpleKeyword.ofName?` / `KeywordAbility.ofSimpleName?`, `KeywordTag` matching and
  `hasTag` equivalence, `KeywordAbility.expand Keyword.umbraArmor` expanding exclusively
  to `.replacement none .umbraArmor` with zero triggered/activated/special/cost/spell
  components, Layer-3 text-change invariance of `Keyword.umbraArmor`,
  `StaticReplacementSpec.umbraArmor`, and keyword arrays, and LKI `EventObject` /
  `staticLkiHasKeyword` / `viewHasKeywordWith` consistency)
- **CR 702.89a / 616.1 / 614.6** (single-instance deduplication on the same Aura—
  one replacement per Aura applies under CR 616.1 so the original destruction does not
  also happen under CR 614.6: `isCumulative = false`, `KeywordAbility.add` / `merge` /
  `mergeAll` deduplication, `countSimple ... (.mechanic .umbraArmor) ≤ 1` preservation,
  and end-to-end Layer-6 `currentKeywords_umbraArmor_count_le_one` /
  `currentKeywords_umbraArmor_count`)
- **CR 122.1b** (absence of umbra armor keyword counters:
  `CounterKind.grantedKeyword?_ne_umbraArmor`,
  `keywordCounterAbilities_hasUmbraArmor_false`, and
  `keywordCounterAbilities_umbraArmor_count_zero`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (battlefield-only zone scope `keywordFunctionsInZone`, zero expanded triggers,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations for LKI
  snapshots, face-down objects, and face-up objects, `hasUmbraArmor_lkiSnapshot`,
  `hasUmbraArmor_lkiEventObjectAsGameObject`, `mkLayer6InitState`, `applyLayer6Removal`,
  `applyLayer6Entry`, `finalizeLayer6State`, `evalLayer6Loop`, `runLayer6Entries`,
  `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.snapshot`
  consistency).

Re-exported by `Mtg.Engine.Proofs.RulesUmbraArmor`, which adds the CR 702.89a /
614.6 / 616.1 / 701.8a / 702.12b / 702.26b destruction-replacement, non-commutativity,
and simultaneous-batch ordering contracts.
-/

namespace Mtg.Engine

/-! ### 1. CR 702.89a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.89a: Canonical Oracle text name of `MechanicKeyword.umbraArmor`. -/
theorem umbraArmor_oracleName : MechanicKeyword.umbraArmor.oracleName = "umbra armor" := rfl

/-- CR 702.89a: `MechanicKeyword.umbraArmor` belongs to `MechanicKeyword.all`. -/
theorem umbraArmor_mem_all : MechanicKeyword.umbraArmor ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .umbraArmor

/-- CR 702.89a: `MechanicKeyword.ofName?` parses `"umbra armor"` to `some .umbraArmor`. -/
theorem umbraArmor_ofName? : MechanicKeyword.ofName? "umbra armor" = some .umbraArmor := rfl

/-- CR 702.89a / 616.1 / 614.6: Umbra armor is modeled as non-cumulative
(`MechanicKeyword.isCumulative = false`) because one replacement per Aura applies under CR 616.1
and the replaced destruction does not also happen under CR 614.6. -/
theorem umbraArmor_not_cumulative : MechanicKeyword.umbraArmor.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.89a: Canonical Oracle text name of `SimpleKeyword.mechanic .umbraArmor`. -/
theorem umbraArmor_oracleName :
    (SimpleKeyword.mechanic .umbraArmor).oracleName = "umbra armor" := rfl

/-- CR 702.89a: `SimpleKeyword.mechanic .umbraArmor` belongs to `SimpleKeyword.all`. -/
theorem umbraArmor_mem_all : SimpleKeyword.mechanic .umbraArmor ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .umbraArmor)

/-- CR 702.89a: `SimpleKeyword.ofName?` parses `"umbra armor"` to
`some (.mechanic .umbraArmor)`. -/
theorem umbraArmor_ofName? :
    SimpleKeyword.ofName? "umbra armor" = some (.mechanic .umbraArmor) := by
  unfold SimpleKeyword.ofName?
  have htr : "umbra armor".trimAscii.copy = "umbra armor" :=
    trimAscii_copy_eq_self_of_ends_non_ws "umbra armor" (by decide) (by decide)
  have hlow : "umbra armor".map Char.toLower = "umbra armor" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.89a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Umbra armor"` to
`some (.mechanic .umbraArmor)`. -/
theorem umbraArmor_ofName?_title :
    SimpleKeyword.ofName? "Umbra armor" = some (.mechanic .umbraArmor) := by
  unfold SimpleKeyword.ofName?
  have htr : "Umbra armor".trimAscii.copy = "Umbra armor" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Umbra armor" (by decide) (by decide)
  have hlow : "Umbra armor".map Char.toLower = "umbra armor" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.89a / 616.1 / 614.6: Umbra armor is modeled as non-cumulative
(`SimpleKeyword.isCumulative = false`) because one replacement per Aura applies under CR 616.1
and the replaced destruction does not also happen under CR 614.6. -/
theorem umbraArmor_not_cumulative :
    (SimpleKeyword.mechanic .umbraArmor).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.89a: Layer-3 text-changing effects leave `Keyword.umbraArmor`
unchanged. -/
theorem applyTextChanges_umbraArmor (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.umbraArmor = Keyword.umbraArmor :=
  applyTextChanges_simple (.mechanic .umbraArmor) tcs

/-- CR 612.2 / 613.1c / 702.89a: Empty Layer-3 text-change list leaves
`StaticReplacementSpec.umbraArmor` unchanged. -/
theorem applyTextChanges_empty_staticReplacement_umbraArmor :
    HasTextChange.applyTextChanges (#[] : Array TextChange) StaticReplacementSpec.umbraArmor =
      StaticReplacementSpec.umbraArmor := rfl

end HasTextChange

/-- CR 612.1 / 612.2 / 207.2a / 702.1 / 702.89a: Text-changing effects leave
`Keyword.umbraArmor` unchanged. -/
theorem umbraArmor_textChange_id (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.umbraArmor = Keyword.umbraArmor :=
  HasTextChange.applyTextChanges_umbraArmor tcs

namespace KeywordAbility

/-- CR 702.89a: `KeywordAbility.ofSimpleName?` parses `"umbra armor"` to
`some Keyword.umbraArmor`. -/
theorem ofSimpleName?_umbraArmor :
    KeywordAbility.ofSimpleName? "umbra armor" = some Keyword.umbraArmor := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "umbra armor".trimAscii.copy = "umbra armor" :=
    trimAscii_copy_eq_self_of_ends_non_ws "umbra armor" (by decide) (by decide)
  have hlow : "umbra armor".map Char.toLower = "umbra armor" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.umbraArmor_ofName?]
  rfl

/-- CR 702.89a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Umbra armor"` to
`some Keyword.umbraArmor`. -/
theorem ofSimpleName?_umbraArmor_title :
    KeywordAbility.ofSimpleName? "Umbra armor" = some Keyword.umbraArmor := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Umbra armor".trimAscii.copy = "Umbra armor" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Umbra armor" (by decide) (by decide)
  have hlow : "Umbra armor".map Char.toLower = "umbra armor" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.umbraArmor_ofName?]
  rfl

/-- CR 702.89a: `Keyword.umbraArmor` matches `.simple (.mechanic .umbraArmor)`. -/
theorem matchesTag_umbraArmor :
    Keyword.umbraArmor.matchesTag (.simple (.mechanic .umbraArmor)) = true := rfl

/-- CR 702.89a: `Keyword.umbraArmor` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .umbraArmor`. -/
theorem matchesTag_umbraArmor_simple_iff (sk : SimpleKeyword) :
    Keyword.umbraArmor.matchesTag (.simple sk) = true ↔ sk = .mechanic .umbraArmor :=
  matchesTag_simple_simple_iff (.mechanic .umbraArmor) sk

/-- CR 702.89a: `Keyword.umbraArmor` never matches any parameterized keyword tag. -/
theorem matchesTag_umbraArmor_param (pt : ParamKeywordTag) :
    Keyword.umbraArmor.matchesTag (.param pt) = false := rfl

/-- CR 702.89a: A keyword `kw` matches the umbra armor tag `.simple (.mechanic .umbraArmor)` if
and only if `kw = Keyword.umbraArmor`. -/
theorem matchesTag_eq_simple_umbraArmor_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .umbraArmor)) = true ↔ kw = Keyword.umbraArmor := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .umbraArmor) = true ↔
      KeywordAbility.simple sk = Keyword.umbraArmor
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.89a: `KeywordAbility.hasTag ks (.simple (.mechanic .umbraArmor))` agrees with
`KeywordAbility.hasUmbraArmor ks`. -/
theorem hasTag_umbraArmor_eq_hasUmbraArmor (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .umbraArmor)) =
      KeywordAbility.hasUmbraArmor ks := by
  unfold KeywordAbility.hasTag KeywordAbility.hasUmbraArmor
  rw [← Array.any_toList, hasSimple_eq_any_list ks (.mechanic .umbraArmor)]
  have hfn : (fun k : KeywordAbility => k.matchesTag (.simple (.mechanic .umbraArmor))) =
      (fun k : KeywordAbility => k == Keyword.umbraArmor) := by
    funext k
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_umbraArmor_iff k).trans
        (keyword_beq_simple_iff k (.mechanic .umbraArmor)).symm)
  exact congrArg (List.any ks.toList) hfn

/-- CR 702.89a: Exact `KeywordAbility.expand Keyword.umbraArmor` definition: exclusively the
static replacement ability `"If enchanted permanent would be destroyed, instead remove all damage
marked on it and destroy this Aura."`. -/
theorem expand_umbraArmor :
    KeywordAbility.expand Keyword.umbraArmor =
      { staticAbilities := #[.replacement none .umbraArmor] } := rfl

/-- CR 702.89a: Umbra armor expands purely to its static replacement ability, with zero
triggered, activated, special-action, additional-cost, alternative-cost, or spell-instruction
components. -/
theorem expand_umbraArmor_static :
    (KeywordAbility.expand Keyword.umbraArmor).staticAbilities = #[.replacement none .umbraArmor] ∧
    (KeywordAbility.expand Keyword.umbraArmor).triggeredAbilities = #[] ∧
    (KeywordAbility.expand Keyword.umbraArmor).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.umbraArmor).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.umbraArmor).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.umbraArmor).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.umbraArmor).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.89a: Layer-3 text-changing effects neither add nor remove umbra armor
from any keyword array. -/
theorem hasUmbraArmor_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasUmbraArmor (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasUmbraArmor ks :=
  hasSimple_applyTextChanges (.mechanic .umbraArmor) tcs ks

/-- CR 612.2 / 613.1c / 702.89a: Layer-3 text-changing effects preserve the exact number of
umbra armor instances in any keyword array. -/
theorem countSimple_applyTextChanges_umbraArmor (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .umbraArmor) =
      KeywordAbility.countSimple ks (.mechanic .umbraArmor) :=
  countSimple_applyTextChanges (.mechanic .umbraArmor) tcs ks

/-! ### 2. CR 702.89a / 616.1 / 614.6 — Single-Instance Deduplication -/

/-- CR 702.89a / 616.1 / 614.6: Umbra armor is modeled as non-cumulative
(`KeywordAbility.isCumulative = false`) because one replacement per Aura applies under CR 616.1
and the replaced destruction does not also happen under CR 614.6. -/
theorem umbraArmor_not_cumulative : Keyword.umbraArmor.isCumulative = false := rfl

/-- `KeywordAbility.hasUmbraArmor ks = true` if and only if `Keyword.umbraArmor ∈ ks`. -/
theorem hasUmbraArmor_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasUmbraArmor ks = true ↔ Keyword.umbraArmor ∈ ks :=
  hasSimple_iff_mem (.mechanic .umbraArmor) ks

/-- `0 < KeywordAbility.countSimple ks (.mechanic .umbraArmor)` if and only if
`KeywordAbility.hasUmbraArmor ks = true`. -/
theorem countSimple_umbraArmor_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .umbraArmor) ↔
      KeywordAbility.hasUmbraArmor ks = true :=
  countSimple_pos_iff (.mechanic .umbraArmor) ks

/-- CR 702.89a / 616.1 / 614.6: Adding `Keyword.umbraArmor` to a keyword array that already has
umbra armor is a no-op. -/
theorem add_umbraArmor_of_hasUmbraArmor {ks : Array KeywordAbility}
    (h : KeywordAbility.hasUmbraArmor ks = true) :
    KeywordAbility.add ks Keyword.umbraArmor = ks :=
  add_simple_of_hasSimple (.mechanic .umbraArmor) rfl h

/-- Adding `Keyword.umbraArmor` guarantees `hasUmbraArmor = true`. -/
theorem add_umbraArmor_hasUmbraArmor (ks : Array KeywordAbility) :
    KeywordAbility.hasUmbraArmor (KeywordAbility.add ks Keyword.umbraArmor) = true :=
  add_simple_hasSimple (.mechanic .umbraArmor) rfl ks

/-- CR 702.89a / 616.1 / 614.6: Adding `Keyword.umbraArmor` twice is identical to adding it once. -/
theorem add_umbraArmor_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.umbraArmor) Keyword.umbraArmor =
      KeywordAbility.add ks Keyword.umbraArmor :=
  add_umbraArmor_of_hasUmbraArmor (add_umbraArmor_hasUmbraArmor ks)

/-- Adding any keyword `k` yields `hasUmbraArmor = true` iff `ks` already had umbra armor or
`k = Keyword.umbraArmor`. -/
theorem add_hasUmbraArmor_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasUmbraArmor (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasUmbraArmor ks = true ∨ k = Keyword.umbraArmor :=
  add_hasSimple_iff (.mechanic .umbraArmor) ks k

/-- CR 702.89a / 616.1 / 614.6: Merging two umbra armor instances deduplicates to a single
entry. -/
theorem merge_umbraArmor_dedup :
    KeywordAbility.merge #[Keyword.umbraArmor] #[Keyword.umbraArmor] =
      #[Keyword.umbraArmor] :=
  merge_simple_dup (.mechanic .umbraArmor) rfl

/-- CR 702.89a / 616.1 / 614.6: Merging `#[Keyword.umbraArmor]` into an array that already has
umbra armor is a no-op. -/
theorem merge_umbraArmor_of_hasUmbraArmor {ks : Array KeywordAbility}
    (h : KeywordAbility.hasUmbraArmor ks = true) :
    KeywordAbility.merge ks #[Keyword.umbraArmor] = ks :=
  merge_simple_of_hasSimple (.mechanic .umbraArmor) rfl h

/-- Merging two keyword arrays has umbra armor iff either input array has umbra armor. -/
theorem merge_hasUmbraArmor_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasUmbraArmor (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasUmbraArmor a = true ∨ KeywordAbility.hasUmbraArmor b = true :=
  merge_hasSimple_iff (.mechanic .umbraArmor) a b

/-- CR 702.89a / 616.1 / 614.6: Adding `Keyword.umbraArmor` to an array with at most one umbra
armor instance produces exactly one umbra armor instance. -/
theorem countSimple_add_umbraArmor_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .umbraArmor) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.umbraArmor)
      (.mechanic .umbraArmor) = 1 :=
  countSimple_add_simple_of_le_one (.mechanic .umbraArmor) rfl hle

/-- CR 702.89a / 616.1 / 614.6: Adding any keyword `k` to an array with at most one umbra armor
instance preserves `countSimple ... (.mechanic .umbraArmor) ≤ 1`. -/
theorem countSimple_add_umbraArmor_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .umbraArmor) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .umbraArmor) ≤ 1 :=
  countSimple_add_le_one (.mechanic .umbraArmor) rfl ks k hle

/-- CR 702.89a / 616.1 / 614.6: Merging any keyword array `b` into an array `a` with at most one
umbra armor instance never exceeds one umbra armor instance. -/
theorem countSimple_merge_umbraArmor_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .umbraArmor) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .umbraArmor) ≤ 1 :=
  countSimple_merge_le_one (.mechanic .umbraArmor) rfl a b hle

/-- `KeywordAbility.mergeAll kss` has umbra armor iff some input array in `kss` has umbra
armor. -/
theorem mergeAll_hasUmbraArmor_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasUmbraArmor (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasUmbraArmor ks = true :=
  mergeAll_hasSimple_iff (.mechanic .umbraArmor) kss

/-- CR 702.89a / 616.1 / 614.6: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.umbraArmor` instance, regardless of how many umbra armor entries appear across
`kss`. -/
theorem countSimple_mergeAll_umbraArmor_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .umbraArmor) ≤ 1 :=
  countSimple_mergeAll_le_one (.mechanic .umbraArmor) rfl kss

end KeywordAbility

/-! ### 3. CR 113.7a — LKI `EventObject` Consistency & `viewHasKeywordWith` -/

namespace EventObject

/-- CR 113.7a / 702.89a: `EventObject.hasSimpleKeyword o (.mechanic .umbraArmor)` agrees with
`KeywordAbility.hasUmbraArmor o.keywords`. -/
theorem hasSimpleKeyword_umbraArmor_eq_hasUmbraArmor (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .umbraArmor) = KeywordAbility.hasUmbraArmor o.keywords := rfl

/-- CR 113.7a / 702.89a: `o.hasSimpleKeyword (.mechanic .umbraArmor) = true` iff
`Keyword.umbraArmor ∈ o.keywords`. -/
theorem hasSimpleKeyword_umbraArmor_iff_mem (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .umbraArmor) = true ↔ Keyword.umbraArmor ∈ o.keywords :=
  KeywordAbility.hasUmbraArmor_iff_mem o.keywords

/-- CR 113.7a / 702.89a: Reconstructing a `CardDef` from an `EventObject` with `printed = none`
preserves umbra armor. -/
theorem hasSimpleKeyword_umbraArmor_toCardDef_none (o : EventObject) (hpr : o.printed = none) :
    o.toCardDef.hasSimpleKeyword (.mechanic .umbraArmor) =
      o.hasSimpleKeyword (.mechanic .umbraArmor) := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasUmbraArmor (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasUmbraArmor kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasUmbraArmor
      rw [KeywordAbility.hasSimple_push kws _ (.mechanic .umbraArmor)]
      change (KeywordAbility.hasUmbraArmor kws || false) = KeywordAbility.hasUmbraArmor kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasUmbraArmor
      (if o.changeling = true then KeywordAbility.merge o.keywords #[Keyword.changeling]
       else o.keywords) = KeywordAbility.hasUmbraArmor o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasUmbraArmor_iff]
      have hne : KeywordAbility.hasUmbraArmor #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasUmbraArmor
        rw [KeywordAbility.hasSimple_eq_any_list _ (.mechanic .umbraArmor)]; rfl
      simp [hne]
  change KeywordAbility.hasUmbraArmor o.toCardDef.keywords =
    KeywordAbility.hasUmbraArmor o.keywords
  unfold EventObject.toCardDef
  simp only [hpr]
  rw [htoxic, hch]

/-- CR 113.7a / 702.89a: Reconstructing a `CardDef` from an `EventObject` with `printed = some c`
yields `c.hasSimpleKeyword (.mechanic .umbraArmor)`. -/
theorem hasSimpleKeyword_umbraArmor_toCardDef_some (o : EventObject) (c : CardDef)
    (hpr : o.printed = some c) :
    o.toCardDef.hasSimpleKeyword (.mechanic .umbraArmor) =
      c.hasSimpleKeyword (.mechanic .umbraArmor) := by
  unfold EventObject.toCardDef
  simp [hpr]

end EventObject

/-! ### 4. CR 122.1b — No Umbra Armor Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.umbraArmor`. -/
theorem grantedKeyword?_ne_umbraArmor (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.umbraArmor :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.umbraArmor rfl

end CounterKind

namespace EvalExpr

/-- CR 113.7a / 702.89a: Evaluating an `ObjectPred.hasKeyword` umbra armor test against any LKI
`EventObject` view agrees with `KeywordAbility.hasUmbraArmor eo.keywords`. -/
theorem viewHasKeywordWith_lki_umbraArmor (ops : CharacteristicOps) (g : Game)
    (eo : EventObject) :
    viewHasKeywordWith ops g (.lki eo) (.simple (.mechanic .umbraArmor)) =
      KeywordAbility.hasUmbraArmor eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_umbraArmor_eq_hasUmbraArmor]
  cases KeywordAbility.hasUmbraArmor eo.keywords <;> rfl

/-- CR 113.7a / 702.89a: Evaluating an `ObjectPred.hasKeyword` umbra armor test against any live
LKI-snapshot `GameObject` view (`o.isLkiSnapshot = true`) agrees with
`KeywordAbility.hasUmbraArmor o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_umbraArmor (ops : CharacteristicOps) (g : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops g (.live o) (.simple (.mechanic .umbraArmor)) =
      KeywordAbility.hasUmbraArmor o.printed.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  simp only [hlki, ↓reduceIte]
  unfold Game.staticLkiHasKeyword
  rw [KeywordAbility.hasTag_umbraArmor_eq_hasUmbraArmor]
  cases KeywordAbility.hasUmbraArmor o.printed.keywords <;> rfl

end EvalExpr

namespace Game

/-- CR 113.7a / 702.89a: `staticLkiHasKeyword` for the umbra armor tag agrees with
`KeywordAbility.hasUmbraArmor` on the LKI snapshot's frozen keywords. -/
theorem staticLkiHasKeyword_umbraArmor (o : GameObject) :
    staticLkiHasKeyword o (.simple (.mechanic .umbraArmor)) =
      KeywordAbility.hasUmbraArmor o.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_umbraArmor_eq_hasUmbraArmor]
  cases KeywordAbility.hasUmbraArmor o.printed.keywords <;> rfl

/-- CR 122.1b / 702.89a: Keyword counters on `o` never grant `Keyword.umbraArmor`. -/
theorem keywordCounterAbilities_hasUmbraArmor_false (o : GameObject) :
    KeywordAbility.hasUmbraArmor (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .umbraArmor)
    CounterKind.grantedKeyword?_ne_umbraArmor o

/-- CR 122.1b / 702.89a: `keywordCounterAbilities o` always contains zero `Keyword.umbraArmor`
instances. -/
theorem keywordCounterAbilities_umbraArmor_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .umbraArmor) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .umbraArmor)
    CounterKind.grantedKeyword?_ne_umbraArmor o

/-! ### 5. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Zone Scope, LKI, Face-Down, Snapshot & Layer 6 -/

/-- CR 113.6 / 702.89a / 702.178b: Umbra armor functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_umbraArmor (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.umbraArmor = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.89a: Umbra armor is a static ability and produces no triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_umbraArmor_empty :
    expandedKeywordTriggers #[Keyword.umbraArmor] = #[] := rfl

/-- CR 702.89a: Any multiplicity of `Keyword.umbraArmor` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_umbraArmor_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.umbraArmor) = #[] :=
  expandedKeywordTriggers_replicate_empty Keyword.umbraArmor rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.umbraArmor`. -/
theorem resolveProtectionKeywords_hasUmbraArmor (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasUmbraArmor (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasUmbraArmor ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .umbraArmor) src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.umbraArmor`. -/
theorem resolveProtectionKeywords_countSimple_umbraArmor (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
      (.mechanic .umbraArmor) =
      KeywordAbility.countSimple ks (.mechanic .umbraArmor) :=
  resolveProtectionKeywords_countSimple (.mechanic .umbraArmor) src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.89a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the snapshot's
recorded umbra armor status. -/
theorem baseKeywordsWithCounters_lki_hasUmbraArmor (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasUmbraArmor (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasUmbraArmor o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .umbraArmor) g o hlki

/-- CR 708.2a / 122.1b / 702.89a: A face-down masked non-LKI object has no umbra armor in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants umbra
armor). -/
theorem baseKeywordsWithCounters_faceDown_hasUmbraArmor (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasUmbraArmor (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .umbraArmor)
    CounterKind.grantedKeyword?_ne_umbraArmor g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.89a: A face-up non-LKI object has umbra armor in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has umbra armor (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasUmbraArmor (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasUmbraArmor (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasUmbraArmor (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .umbraArmor)
    CounterKind.grantedKeyword?_ne_umbraArmor g o hlki hfd

/-- CR 113.7a / 702.89a: On an LKI snapshot, `Game.hasUmbraArmor` evaluates directly to
`KeywordAbility.hasUmbraArmor o.printed.keywords`. -/
theorem hasUmbraArmor_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasUmbraArmor o = KeywordAbility.hasUmbraArmor o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .umbraArmor) g o hlki

/-- CR 113.7a / 702.89a: Reconstructing an `EventObject` snapshot via
`lkiEventObjectAsGameObject` preserves umbra armor in `Game.hasUmbraArmor`. -/
theorem hasUmbraArmor_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasUmbraArmor (lkiEventObjectAsGameObject eo prepared) =
      eo.hasSimpleKeyword (.mechanic .umbraArmor) := by
  rw [hasUmbraArmor_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasUmbraArmor (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasUmbraArmor kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasUmbraArmor
      rw [KeywordAbility.hasSimple_push kws _ (.mechanic .umbraArmor)]
      change (KeywordAbility.hasUmbraArmor kws || false) = KeywordAbility.hasUmbraArmor kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasUmbraArmor
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasUmbraArmor eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasUmbraArmor_iff]
      have hne : KeywordAbility.hasUmbraArmor #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasUmbraArmor
        rw [KeywordAbility.hasSimple_eq_any_list _ (.mechanic .umbraArmor)]; rfl
      simp [hne]
  change KeywordAbility.hasUmbraArmor (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasUmbraArmor eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 613.1f / 702.89a: `"loses all abilities"` (`AbilityRemoval.all`) removes umbra armor in
Layer 6. -/
theorem applyLayer6Removal_all_hasUmbraArmor (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasUmbraArmor (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .umbraArmor) trackKw isOnBf st

/-- CR 613.1f / 702.89a: `"loses indestructible"` leaves umbra armor untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasUmbraArmor (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasUmbraArmor
      (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasUmbraArmor st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .umbraArmor) (by decide)
    trackKw isOnBf st

/-- CR 613.1f / 702.89a: `"loses [keywords]"` removes umbra armor in Layer 6 when
`Keyword.umbraArmor ∈ ks`. -/
theorem applyLayer6Removal_loseUmbraArmor_hasUmbraArmor (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.umbraArmor ∈ ks) :
    KeywordAbility.hasUmbraArmor
      (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .umbraArmor) isOnBf ks st hmem

/-- CR 613.1f / 702.89a: `"loses [keywords]"` leaves umbra armor untouched when
`Keyword.umbraArmor ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_umbraArmor (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.umbraArmor ∉ ks) :
    KeywordAbility.hasUmbraArmor
      (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasUmbraArmor st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .umbraArmor) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.89a: Layer-6 ability removals never increase the count of umbra armor
instances. -/
theorem applyLayer6Removal_countSimple_umbraArmor_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw
      (.mechanic .umbraArmor) ≤
      KeywordAbility.countSimple st.kw (.mechanic .umbraArmor) :=
  applyLayer6Removal_countSimple_le (.mechanic .umbraArmor) trackKw isOnBf rem st

/-- CR 613.1f / 702.89a: Any Layer-6 entry whose `addKw` contains umbra armor grants umbra armor
in `Layer6State.kw` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasUmbraArmor_of_addUmbraArmor (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasUmbraArmor e.addKw = true) :
    KeywordAbility.hasUmbraArmor (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .umbraArmor) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.89a / 616.1 / 614.6: Applying any Layer-6 entry preserves the single-instance
umbra armor bound `countSimple ... (.mechanic .umbraArmor) ≤ 1`. -/
theorem applyLayer6Entry_countSimple_umbraArmor_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .umbraArmor) ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw
      (.mechanic .umbraArmor) ≤ 1 :=
  applyLayer6Entry_countSimple_le_one (.mechanic .umbraArmor) rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.89a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasUmbraArmor`. -/
theorem evalLayer6Fast_hasUmbraArmor_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasUmbraArmor (g.evalLayer6Fast o).kw =
      KeywordAbility.hasUmbraArmor (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasUmbraArmor (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed umbra armor. -/
theorem mkLayer6InitState_masked_hasUmbraArmor (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasUmbraArmor
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .umbraArmor) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.89a: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasUmbraArmor bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasUmbraArmor (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasUmbraArmor
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasUmbraArmor bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .umbraArmor) mode true
    (fun h => Bool.noConfusion h.2) o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.89a: `mkLayer6InitState` produces at most as many umbra armor instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_umbraArmor_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw (.mechanic .umbraArmor) ≤
      KeywordAbility.countSimple bc.keywords (.mechanic .umbraArmor) :=
  mkLayer6InitState_countSimple_le (.mechanic .umbraArmor) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.89a: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of umbra armor instances. -/
theorem finalizeLayer6State_countSimple_umbraArmor_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      (.mechanic .umbraArmor) ≤
      KeywordAbility.countSimple st.kw (.mechanic .umbraArmor) :=
  finalizeLayer6State_countSimple_le (.mechanic .umbraArmor) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.89a / 616.1 / 614.6: The Layer-6 dependency/timestamp fixpoint loop
`evalLayer6Loop` preserves `countSimple ... (.mechanic .umbraArmor) ≤ 1` across arbitrary numbers
of grants, counters, and removals. -/
theorem evalLayer6Loop_countSimple_umbraArmor_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .umbraArmor) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .umbraArmor) ≤ 1 :=
  evalLayer6Loop_countSimple_le_one (.mechanic .umbraArmor) rfl mode trackKw isOnBf tsOf
    entryApplies fuel rem cur hle

/-- CR 613.1f / 702.89a / 616.1 / 614.6: `runLayer6Entries` preserves
`countSimple ... (.mechanic .umbraArmor) ≤ 1` whenever `initState` has at most one umbra armor
instance and `finalize` does not increase umbra armor count. -/
theorem runLayer6Entries_countSimple_umbraArmor_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .umbraArmor) ≤
      KeywordAbility.countSimple s.kw (.mechanic .umbraArmor))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .umbraArmor) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .umbraArmor) ≤ 1 :=
  runLayer6Entries_countSimple_le_one (.mechanic .umbraArmor) rfl needStaticsTs mode trackKw
    isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.89a / 616.1 / 614.6: Full Layer-6 evaluation (`evalLayer6Aux`) produces at
most one umbra armor instance on any object whose base card (or LKI snapshot) has at most one
printed umbra armor instance (`hle`), regardless of Auras, Equipment, static abilities, or
continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_umbraArmor_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .umbraArmor) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .umbraArmor) ≤ 1 :=
  evalLayer6Aux_countSimple_le_one (.mechanic .umbraArmor) rfl g needStaticsTs mode fuel o hle

/-- CR 613.1f / 702.89a / 616.1 / 614.6: `Game.evalLayer6Fast g o` contains at most one
`Keyword.umbraArmor` instance whenever `o`'s base card (or LKI snapshot) has at most one printed
umbra armor instance (`hle`). -/
theorem evalLayer6Fast_umbraArmor_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .umbraArmor) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw (.mechanic .umbraArmor) ≤ 1 :=
  evalLayer6Fast_countSimple_le_one (.mechanic .umbraArmor) rfl g o hle

/-- CR 613.1f / 702.89a / 616.1 / 614.6: `Game.evalLayer6 g o` contains at most one
`Keyword.umbraArmor` instance whenever `o`'s base card (or LKI snapshot) has at most one printed
umbra armor instance (`hle`). -/
theorem evalLayer6_umbraArmor_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .umbraArmor) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw (.mechanic .umbraArmor) ≤ 1 :=
  evalLayer6_countSimple_le_one (.mechanic .umbraArmor) rfl g o hle

/-- CR 613.1f / 702.89a / 616.1 / 614.6: `Game.currentKeywords g o` contains at most one
`Keyword.umbraArmor` instance whenever `o`'s base card (or LKI snapshot) has at most one printed
umbra armor instance (`hle`). -/
theorem currentKeywords_umbraArmor_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .umbraArmor) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .umbraArmor) ≤ 1 :=
  currentKeywords_countSimple_le_one (.mechanic .umbraArmor) rfl g o hle

/-- CR 613.1f / 702.89a / 616.1 / 614.6: Exact umbra armor instance count in
`Game.currentKeywords g o` (`1` if `g.hasUmbraArmor o = true` and `0` if
`g.hasUmbraArmor o = false`) whenever `o`'s base card (or LKI snapshot) has at most one printed
umbra armor instance (`hle`). -/
theorem currentKeywords_umbraArmor_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .umbraArmor) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .umbraArmor) =
      if g.hasUmbraArmor o then 1 else 0 :=
  currentKeywords_countSimple (.mechanic .umbraArmor) rfl g o hle

/-- CR 113.7a / 613.1f / 702.89a: `Game.snapshot g o` records the exact Layer-6 umbra armor
status of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasUmbraArmor_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .umbraArmor) =
      KeywordAbility.hasUmbraArmor (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.89a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on umbra armor. -/
theorem snapshot_hasUmbraArmor_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .umbraArmor) =
      KeywordAbility.hasUmbraArmor (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasUmbraArmor_eq_evalLayer6 g o

end Game

end Mtg.Engine
