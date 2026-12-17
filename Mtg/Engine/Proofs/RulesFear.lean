import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.36 Fear Rule Proofs (`Mtg.Engine.Proofs.RulesFear`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.36 (Fear)** and its interactions with CR 105.2c, CR 113.6,
CR 113.7a, CR 122.1b, CR 305.7, CR 612.2 / 613.1c, CR 613.1f, and CR 708.2a:

- **CR 702.36a** (evasion ability, AST / canonical name / `ofName?` / tag
  matching / direct empty `KeywordAbility.expand` / zero expanded triggers /
  Layer-3 text-change invariance, including immunity to color-word text changes)
- **CR 702.36c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .fear ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_fear_count_le_one` / `currentKeywords_fear_count` whenever
  the base card or LKI snapshot has at most one printed fear instance)
- **CR 122.1b** (no keyword counter grants fear:
  `CounterKind.grantedKeyword?_ne_fear`,
  `keywordCounterAbilities_hasFear_false`, and
  `keywordCounterAbilities_fear_count_zero`)
- **CR 113.6 / 113.7a / 305.7 / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasFear_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` fear semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.36b & CR 105.2c** (combat blocking evasion in `Game.canBlock`: a
  creature with fear can't be blocked except by artifact creatures and/or black
  creatures, colorless exclusion for colorless non-artifact blockers, necessity
  `canBlock_fear_requires_artifact_or_black_creature`, exact conjunct
  characterization `canBlock_fear_clause_iff`, asymmetry showing a blocker's own
  fear imposes no restriction when the attacker lacks fear, and sufficiency of
  artifact or black blockers for the fear conjunct regardless of the attacker's
  colors).
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ColorSet` & Array Helpers for `Keyword.fear` -/

private theorem colorSet_contains_black_of_isColorless {s : ColorSet}
    (h : s.isColorless = true) : s.contains .black = false := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
      simp [ColorSet.isColorless, ColorSet.count] at h <;> rfl

/-! ### 1. CR 702.36a — Evasion Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.36a: Canonical Oracle text name of `SimpleKeyword.fear`. -/
theorem fear_oracleName : SimpleKeyword.fear.oracleName = "fear" := rfl

/-- CR 702.36a: `SimpleKeyword.fear` belongs to `SimpleKeyword.all`. -/
theorem fear_mem_all : SimpleKeyword.fear ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all .fear

/-- CR 702.36a: `SimpleKeyword.ofName?` parses `"fear"` to `some .fear`. -/
theorem fear_ofName? : SimpleKeyword.ofName? "fear" = some .fear := by
  unfold SimpleKeyword.ofName?
  have htr : "fear".trimAscii.copy = "fear" :=
    trimAscii_copy_eq_self_of_no_ws "fear" (by decide)
  have hlow : "fear".map Char.toLower = "fear" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.36a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Fear"` to `some .fear`. -/
theorem fear_ofName?_title : SimpleKeyword.ofName? "Fear" = some .fear := by
  unfold SimpleKeyword.ofName?
  have htr : "Fear".trimAscii.copy = "Fear" :=
    trimAscii_copy_eq_self_of_no_ws "Fear" (by decide)
  have hlow : "Fear".map Char.toLower = "fear" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.36c: Multiple instances of fear on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem fear_not_cumulative : SimpleKeyword.fear.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.36a: Layer-3 text-changing effects (including color-word text changes)
leave `Keyword.fear` unchanged. -/
theorem applyTextChanges_fear (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.fear = Keyword.fear :=
  applyTextChanges_simple .fear tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.36a: `Keyword.fear` matches the simple keyword tag `.simple sk` if and only if
`sk = .fear`. -/
theorem matchesTag_fear_simple_iff (sk : SimpleKeyword) :
    Keyword.fear.matchesTag (.simple sk) = true ↔ sk = .fear :=
  matchesTag_simple_simple_iff .fear sk

/-- CR 702.36a: `Keyword.fear` never matches any parameterized keyword tag. -/
theorem matchesTag_fear_param (pt : ParamKeywordTag) :
    Keyword.fear.matchesTag (.param pt) = false :=
  matchesTag_simple_param .fear (by decide) pt

/-- CR 702.36a: Fear is a direct evasion ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_fear_empty :
    KeywordAbility.expand Keyword.fear = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.36a: Layer-3 text-changing effects neither add nor remove fear from
any keyword array. -/
theorem hasFear_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasFear (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasFear ks :=
  hasSimple_applyTextChanges .fear tcs ks

/-- CR 612.2 / 613.1c / 702.36a: Layer-3 text-changing effects preserve the exact number of fear
instances in any keyword array. -/
theorem countSimple_applyTextChanges_fear (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .fear =
      KeywordAbility.countSimple ks .fear :=
  countSimple_applyTextChanges .fear tcs ks

/-! ### 2. CR 702.36c — Redundancy & Deduplication of Multiple Fear Instances -/

/-- CR 702.36c: Multiple instances of fear on the same creature are redundant. -/
theorem fear_not_cumulative : Keyword.fear.isCumulative = false := rfl

/-- `KeywordAbility.hasFear ks = true` if and only if `Keyword.fear ∈ ks`. -/
theorem hasFear_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasFear ks = true ↔ Keyword.fear ∈ ks :=
  hasSimple_iff_mem .fear ks

/-- `0 < KeywordAbility.countSimple ks .fear` if and only if `KeywordAbility.hasFear ks = true`. -/
theorem countSimple_fear_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .fear ↔ KeywordAbility.hasFear ks = true :=
  countSimple_pos_iff .fear ks

/-- CR 702.36c: Adding `Keyword.fear` to a keyword array that already has fear is a no-op. -/
theorem add_fear_of_hasFear {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFear ks = true) :
    KeywordAbility.add ks Keyword.fear = ks :=
  add_simple_of_hasSimple .fear rfl h

/-- Adding `Keyword.fear` guarantees `hasFear = true`. -/
theorem add_fear_hasFear (ks : Array KeywordAbility) :
    KeywordAbility.hasFear (KeywordAbility.add ks Keyword.fear) = true :=
  add_simple_hasSimple .fear rfl ks

/-- Adding any keyword `k` yields `hasFear = true` iff `ks` already had fear or
`k = Keyword.fear`. -/
theorem add_hasFear_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasFear (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasFear ks = true ∨ k = Keyword.fear :=
  add_hasSimple_iff .fear ks k

/-- CR 702.36c: Merging two fear instances deduplicates to a single instance. -/
theorem merge_fear_dup :
    KeywordAbility.merge #[Keyword.fear] #[Keyword.fear] = #[Keyword.fear] :=
  merge_simple_dup .fear rfl

/-- CR 702.36c: Merging `#[Keyword.fear]` into an array that already has fear is a no-op. -/
theorem merge_fear_of_hasFear {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFear ks = true) :
    KeywordAbility.merge ks #[Keyword.fear] = ks :=
  merge_simple_of_hasSimple .fear rfl h

/-- Merging two keyword arrays has fear iff either input array has fear. -/
theorem merge_hasFear_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasFear (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasFear a = true ∨ KeywordAbility.hasFear b = true :=
  merge_hasSimple_iff .fear a b

/-- CR 702.36c: Adding `Keyword.fear` to an array with at most one fear instance produces exactly
one fear instance (never two). -/
theorem countSimple_add_fear_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .fear ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.fear) .fear = 1 :=
  countSimple_add_simple_of_le_one .fear rfl hle

/-- CR 702.36c: Adding any keyword `k` to an array with at most one fear instance preserves
`countSimple ... .fear ≤ 1`. -/
theorem countSimple_add_fear_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .fear ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .fear ≤ 1 :=
  countSimple_add_le_one .fear rfl ks k hle

/-- CR 702.36c: Merging any keyword array `b` (even containing repeated fear entries) into an array
`a` with at most one fear instance never exceeds one fear instance. -/
theorem countSimple_merge_fear_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .fear ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .fear ≤ 1 :=
  countSimple_merge_le_one .fear rfl a b hle

/-- `KeywordAbility.mergeAll kss` has fear iff some input array in `kss` has fear. -/
theorem mergeAll_hasFear_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasFear (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasFear ks = true :=
  mergeAll_hasSimple_iff .fear kss

/-- CR 702.36c: `KeywordAbility.mergeAll kss` unconditionally contains at most one `Keyword.fear`
instance, regardless of how many fear entries appear across `kss`. -/
theorem countSimple_mergeAll_fear_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .fear ≤ 1 :=
  countSimple_mergeAll_le_one .fear rfl kss

end KeywordAbility

/-! ### 3. CR 122.1b — No Fear Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the 15 CR 122.1b keyword counters grants `Keyword.fear`. -/
theorem grantedKeyword?_ne_fear (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.fear :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.fear rfl

end CounterKind

namespace Game

/-- CR 122.1b / 702.36a: Keyword counters on `o` never grant `Keyword.fear`. -/
theorem keywordCounterAbilities_hasFear_false (o : GameObject) :
    KeywordAbility.hasFear (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false .fear
    CounterKind.grantedKeyword?_ne_fear o

/-- CR 122.1b / 702.36c: `keywordCounterAbilities o` always contains zero `Keyword.fear`
instances. -/
theorem keywordCounterAbilities_fear_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .fear = 0 :=
  keywordCounterAbilities_countSimple_zero .fear
    CounterKind.grantedKeyword?_ne_fear o

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.36a / 702.178b: Fear functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_fear (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.fear = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.36a: Any multiplicity of `Keyword.fear` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_fear_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.fear) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .fear) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.fear`. -/
theorem resolveProtectionKeywords_hasFear (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasFear (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasFear ks :=
  resolveProtectionKeywords_hasSimple .fear src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.fear`. -/
theorem resolveProtectionKeywords_countSimple_fear (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .fear =
      KeywordAbility.countSimple ks .fear :=
  resolveProtectionKeywords_countSimple .fear src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.36a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the snapshot's
recorded fear status. -/
theorem baseKeywordsWithCounters_lki_hasFear (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasFear (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFear o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .fear g o hlki

/-- CR 708.2a / 122.1b / 702.36a: A face-down masked non-LKI object has no fear in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants fear). -/
theorem baseKeywordsWithCounters_faceDown_hasFear (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasFear (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false .fear
    CounterKind.grantedKeyword?_ne_fear g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.36a: A face-up non-LKI object has fear in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has fear (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasFear (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasFear (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFear (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter .fear
    CounterKind.grantedKeyword?_ne_fear g o hlki hfd

/-- CR 113.7a / 702.36a: On an LKI snapshot, `Game.hasFear` evaluates directly to
`KeywordAbility.hasFear o.printed.keywords`. -/
theorem hasFear_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasFear o = KeywordAbility.hasFear o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .fear g o hlki

/-- CR 613.1f / 702.36a: `"loses all abilities"` (`AbilityRemoval.all`) removes fear. -/
theorem applyLayer6Removal_all_hasFear (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasFear (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .fear trackKw isOnBf st

/-- CR 613.1f / 702.36a: `"loses indestructible"` leaves fear untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasFear (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasFear (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasFear st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .fear (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.36a: `"loses [keywords]"` removes fear when `Keyword.fear ∈ ks`. -/
theorem applyLayer6Removal_loseFear_hasFear (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.fear ∈ ks) :
    KeywordAbility.hasFear (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .fear isOnBf ks st hmem

/-- CR 613.1f / 702.36a: `"loses [keywords]"` leaves fear untouched when `Keyword.fear ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_fear (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.fear ∉ ks) :
    KeywordAbility.hasFear (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasFear st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .fear trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.36c: Layer-6 ability removals never increase the count of fear instances. -/
theorem applyLayer6Removal_countSimple_fear_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .fear ≤
      KeywordAbility.countSimple st.kw .fear :=
  applyLayer6Removal_countSimple_le .fear trackKw isOnBf rem st

/-- CR 613.1f / 702.36a: Any Layer-6 entry whose `addKw` contains fear grants fear to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasFear_of_addFear (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasFear e.addKw = true) :
    KeywordAbility.hasFear (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .fear mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.36c: Applying any Layer-6 entry preserves the single-instance fear bound
`countSimple ... .fear ≤ 1`. -/
theorem applyLayer6Entry_countSimple_fear_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .fear ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .fear ≤ 1 :=
  applyLayer6Entry_countSimple_le_one .fear rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.36a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasFear`. -/
theorem evalLayer6Fast_hasFear_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFear (g.evalLayer6Fast o).kw =
      KeywordAbility.hasFear (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasFear (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed fear. -/
theorem mkLayer6InitState_masked_hasFear (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasFear
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .fear mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.36c: `mkLayer6InitState` produces at most as many fear instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_fear_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .fear ≤
      KeywordAbility.countSimple bc.keywords .fear :=
  mkLayer6InitState_countSimple_le .fear mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 613.1f / 702.36c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords` filtering)
never increases the count of fear instances. -/
theorem finalizeLayer6State_countSimple_fear_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw .fear ≤
      KeywordAbility.countSimple st.kw .fear :=
  finalizeLayer6State_countSimple_le .fear g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.36c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .fear ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_fear_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .fear ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .fear ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .fear rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.36c: `runLayer6Entries` preserves `countSimple ... .fear ≤ 1` whenever
`initState` has at most one fear instance and `finalize` does not increase fear count. -/
theorem runLayer6Entries_countSimple_fear_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .fear ≤
      KeywordAbility.countSimple s.kw .fear)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .fear ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .fear ≤ 1 :=
  runLayer6Entries_countSimple_le_one .fear rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.36c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one fear
instance on any object whose base card (or LKI snapshot) has at most one printed fear instance
(`hle`), regardless of Auras, Equipment, static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_fear_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .fear ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .fear ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .fear rfl g needStaticsTs mode fuel o hle

/-- CR 702.36c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.fear` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed fear instance (`hle`). -/
theorem evalLayer6Fast_fear_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .fear ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .fear ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .fear rfl g o hle

/-- CR 702.36c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.fear` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed fear instance (`hle`). -/
theorem evalLayer6_fear_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .fear ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .fear ≤ 1 :=
  evalLayer6_countSimple_le_one .fear rfl g o hle

/-- CR 702.36c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.fear` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed fear instance (`hle`). -/
theorem currentKeywords_fear_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .fear ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .fear ≤ 1 :=
  currentKeywords_countSimple_le_one .fear rfl g o hle

/-- CR 702.36c / 613.1f: Exact fear-instance count in `Game.currentKeywords g o` (`1` if
`g.hasFear o = true` and `0` if `g.hasFear o = false`) whenever `o`'s base card (or LKI snapshot)
has at most one printed fear instance (`hle`). -/
theorem currentKeywords_fear_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .fear ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .fear =
      if g.hasFear o then 1 else 0 :=
  currentKeywords_countSimple .fear rfl g o hle

/-! ### 5. CR 702.36b & CR 105.2c — Combat Blocking Evasion (`Game.canBlock`) -/

/-- CR 702.36b: A creature with fear can't be blocked by a non-artifact, non-black creature
(regardless of the attacker's colors or whether `blocker` shares a non-black color with
`attacker`). -/
theorem canBlock_false_of_fear_nonartifact_nonblack (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFear attacker = true)
    (hnonart : g.isArtifact blocker = false)
    (hnonblack : (g.colors blocker).contains .black = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hnonart, hnonblack]

/-- CR 702.36b / 105.2c: A colorless non-artifact creature (including Devoid or face-down
creatures) can't block any creature with fear, because colorless is not a color (and in
particular not black). -/
theorem canBlock_false_of_fear_colorless_blocker_nonartifact (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFear attacker = true)
    (hcol : (g.colors blocker).isColorless = true)
    (hnonart : g.isArtifact blocker = false) :
    g.canBlock blocker attacker = false :=
  canBlock_false_of_fear_nonartifact_nonblack g blocker attacker hatk hnonart
    (colorSet_contains_black_of_isColorless hcol)

/-- CR 702.36b (necessity): Every legal blocker of an attacking creature with fear must be an
artifact or black. -/
theorem canBlock_fear_artifact_or_black (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFear attacker = true) :
    g.isArtifact blocker = true ∨ (g.colors blocker).contains .black = true := by
  cases hart : g.isArtifact blocker with
  | true => exact Or.inl rfl
  | false =>
    cases hblk : (g.colors blocker).contains .black with
    | true => exact Or.inr rfl
    | false =>
      exact absurd
        ((canBlock_false_of_fear_nonartifact_nonblack g blocker attacker hatk hart hblk) ▸ h)
        Bool.noConfusion

/-- CR 702.36b (full necessity): Every legal blocker of an attacking creature with fear is a
creature that is either an artifact creature or a black creature. -/
theorem canBlock_fear_requires_artifact_or_black_creature (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFear attacker = true) :
    g.isCreature blocker = true ∧
      (g.isArtifact blocker = true ∨ (g.colors blocker).contains .black = true) := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  exact ⟨hcr, canBlock_fear_artifact_or_black g blocker attacker h hatk⟩

/-- CR 702.36b (exact conjunct characterization): The fear evasion conjunct in `Game.canBlock`
holds if and only if whenever `attacker` has fear, `blocker` is an artifact or is black. (This
characterizes only the fear conjunct; other blocking legality conditions and evasions in
`Game.canBlock` still apply.) -/
theorem canBlock_fear_clause_iff (g : Game) (blocker attacker : GameObject) :
    (!g.hasFear attacker || g.isArtifact blocker ||
      (g.colors blocker).contains .black) = true ↔
      (g.hasFear attacker = true →
        g.isArtifact blocker = true ∨ (g.colors blocker).contains .black = true) := by
  cases g.hasFear attacker <;>
    cases g.isArtifact blocker <;>
    cases (g.colors blocker).contains .black <;>
    decide

/-- CR 702.36b (asymmetry): Unlike shadow, fear is one-directional — a blocker's own fear imposes
no blocking restriction when `attacker` does not have fear (the fear conjunct in `Game.canBlock`
holds vacuously). -/
theorem canBlock_fear_clause_of_no_attacker_fear (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFear attacker = false) :
    (!g.hasFear attacker || g.isArtifact blocker ||
      (g.colors blocker).contains .black) = true := by
  simp [hatk]

/-- CR 702.36b: Any artifact blocker satisfies the fear conjunct in `Game.canBlock` regardless of
its colors (including colorless or non-black artifact creatures) or the attacker's colors. -/
theorem canBlock_fear_clause_of_artifact_blocker (g : Game)
    (blocker attacker : GameObject)
    (hart : g.isArtifact blocker = true) :
    (!g.hasFear attacker || g.isArtifact blocker ||
      (g.colors blocker).contains .black) = true := by
  simp [hart]

/-- CR 702.36b: Any black blocker (monocolored or multicolored) satisfies the fear conjunct in
`Game.canBlock` regardless of whether it is an artifact or what colors the attacker has. -/
theorem canBlock_fear_clause_of_black_blocker (g : Game)
    (blocker attacker : GameObject)
    (hblack : (g.colors blocker).contains .black = true) :
    (!g.hasFear attacker || g.isArtifact blocker ||
      (g.colors blocker).contains .black) = true := by
  simp [hblack]

end Game
end Mtg.Engine
