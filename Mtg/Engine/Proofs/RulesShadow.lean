import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.28 Shadow Rule Proofs (`Mtg.Engine.Proofs.RulesShadow`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.28 (Shadow)** and its interactions with CR 113.6, CR 113.7a,
CR 122.1b, CR 612.2 / 613.1c, CR 613.1f, and CR 708.2a:

- **CR 702.28a** (evasion ability, AST / canonical name / tag matching / direct
  empty `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance)
- **CR 702.28c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... .shadow ≤ 1`
  preservation, and end-to-end Layer-6 `currentKeywords_shadow_count_le_one` /
  `currentKeywords_shadow_count` whenever the base card or LKI snapshot has at
  most one printed shadow instance)
- **CR 122.1b** (shadow keyword counters: `CounterKind.shadow.grantedKeyword?`,
  `keywordCounterAbilities_hasShadow_iff`, and single-instance deduplication
  across arbitrary positive shadow-counter counts)
- **CR 113.6 / 113.7a / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasShadow_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` shadow semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.28b** (symmetric blocking evasion & restriction in `Game.canBlock`:
  a creature with shadow can't be blocked by creatures without shadow, a
  creature with shadow can't block creatures without shadow, necessity
  `canBlock_shadow_eq`, contrapositive `canBlock_false_of_shadow_ne`, and exact
  equivalence `canBlock_shadow_clause_iff`).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.shadow` -/

/-! ### 1. CR 702.28a — Evasion Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.28a: Canonical Oracle text name of `SimpleKeyword.shadow`. -/
theorem shadow_oracleName : SimpleKeyword.shadow.oracleName = "shadow" := rfl

/-- CR 702.28a: `SimpleKeyword.shadow` belongs to the canonical `SimpleKeyword.all` list. -/
theorem shadow_mem_all : SimpleKeyword.shadow ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.28c: Multiple instances of shadow on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem shadow_not_cumulative : SimpleKeyword.shadow.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.28a: Layer-3 text-changing effects leave `Keyword.shadow`
unchanged. -/
theorem applyTextChanges_shadow (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.shadow = Keyword.shadow :=
  applyTextChanges_simple .shadow tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.28a: `Keyword.shadow` matches the simple keyword tag `.simple sk` if and only if
`sk = .shadow`. -/
theorem matchesTag_shadow_simple_iff (sk : SimpleKeyword) :
    Keyword.shadow.matchesTag (.simple sk) = true ↔ sk = .shadow :=
  matchesTag_simple_simple_iff .shadow sk

/-- CR 702.28a: `Keyword.shadow` never matches any parameterized keyword tag. -/
theorem matchesTag_shadow_param (pt : ParamKeywordTag) :
    Keyword.shadow.matchesTag (.param pt) = false :=
  matchesTag_simple_param .shadow (by decide) pt

/-- CR 702.28a: Shadow is a direct evasion ability with an empty `KeywordAbility.expand`
(no expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_shadow_empty :
    KeywordAbility.expand Keyword.shadow = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.28a: Layer-3 text-changing effects neither add nor remove
shadow from any keyword array. -/
theorem hasShadow_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasShadow (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasShadow ks :=
  hasSimple_applyTextChanges .shadow tcs ks

/-- CR 612.2 / 613.1c / 702.28a: Layer-3 text-changing effects preserve the exact number of
shadow instances in any keyword array. -/
theorem countSimple_applyTextChanges_shadow (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .shadow =
      KeywordAbility.countSimple ks .shadow :=
  countSimple_applyTextChanges .shadow tcs ks

/-! ### 2. CR 702.28c — Redundancy & Deduplication of Multiple Shadow Instances -/

/-- CR 702.28c: Multiple instances of shadow on the same creature are redundant. -/
theorem shadow_not_cumulative : Keyword.shadow.isCumulative = false := rfl

/-- `KeywordAbility.hasShadow ks = true` if and only if `Keyword.shadow ∈ ks`. -/
theorem hasShadow_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasShadow ks = true ↔ Keyword.shadow ∈ ks :=
  hasSimple_iff_mem .shadow ks

/-- `0 < KeywordAbility.countSimple ks .shadow` if and only if `KeywordAbility.hasShadow ks = true`. -/
theorem countSimple_shadow_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .shadow ↔ KeywordAbility.hasShadow ks = true :=
  countSimple_pos_iff .shadow ks

/-- CR 702.28c: Adding `Keyword.shadow` to a keyword array that already has shadow is a no-op. -/
theorem add_shadow_of_hasShadow {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShadow ks = true) :
    KeywordAbility.add ks Keyword.shadow = ks :=
  add_simple_of_hasSimple .shadow rfl h

/-- Adding `Keyword.shadow` guarantees `hasShadow = true`. -/
theorem add_shadow_hasShadow (ks : Array KeywordAbility) :
    KeywordAbility.hasShadow (KeywordAbility.add ks Keyword.shadow) = true :=
  add_simple_hasSimple .shadow rfl ks

/-- Adding any keyword `k` yields `hasShadow = true` iff `ks` already had shadow or `k = Keyword.shadow`. -/
theorem add_hasShadow_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShadow (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasShadow ks = true ∨ k = Keyword.shadow :=
  add_hasSimple_iff .shadow ks k

/-- CR 702.28c: Merging two shadow instances deduplicates to a single instance. -/
theorem merge_shadow_dup :
    KeywordAbility.merge #[Keyword.shadow] #[Keyword.shadow] = #[Keyword.shadow] :=
  merge_simple_dup .shadow rfl

/-- CR 702.28c: Merging `#[Keyword.shadow]` into an array that already has shadow is a no-op. -/
theorem merge_shadow_of_hasShadow {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShadow ks = true) :
    KeywordAbility.merge ks #[Keyword.shadow] = ks :=
  merge_simple_of_hasSimple .shadow rfl h

/-- Merging two keyword arrays has shadow iff either input array has shadow. -/
theorem merge_hasShadow_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasShadow (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasShadow a = true ∨ KeywordAbility.hasShadow b = true :=
  merge_hasSimple_iff .shadow a b

/-- CR 702.28c: Adding `Keyword.shadow` to an array with at most one shadow instance produces
exactly one shadow instance (never two). -/
theorem countSimple_add_shadow_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .shadow ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.shadow) .shadow = 1 :=
  countSimple_add_simple_of_le_one .shadow rfl hle

/-- CR 702.28c: Adding any keyword `k` to an array with at most one shadow instance preserves
`countSimple ... .shadow ≤ 1`. -/
theorem countSimple_add_shadow_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .shadow ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .shadow ≤ 1 :=
  countSimple_add_le_one .shadow rfl ks k hle

/-- CR 702.28c: Merging any keyword array `b` (even containing repeated shadow entries) into an
array `a` with at most one shadow instance never exceeds one shadow instance. -/
theorem countSimple_merge_shadow_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .shadow ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .shadow ≤ 1 :=
  countSimple_merge_le_one .shadow rfl a b hle

/-- `KeywordAbility.mergeAll kss` has shadow iff some input array in `kss` has shadow. -/
theorem mergeAll_hasShadow_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasShadow (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasShadow ks = true :=
  mergeAll_hasSimple_iff .shadow kss

/-- CR 702.28c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.shadow` instance, regardless of how many shadow entries appear across `kss`. -/
theorem countSimple_mergeAll_shadow_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .shadow ≤ 1 :=
  countSimple_mergeAll_le_one .shadow rfl kss

end KeywordAbility

/-! ### 3. CR 122.1b — Shadow Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.28a: A shadow counter grants `Keyword.shadow`. -/
theorem shadow_grantedKeyword? :
    CounterKind.shadow.grantedKeyword? = some Keyword.shadow := rfl

/-- CR 122.1b: Only `CounterKind.shadow` grants `Keyword.shadow` among all counter kinds. -/
theorem grantedKeyword?_eq_shadow_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.shadow ↔ k = .shadow := by
  cases k <;> simp [grantedKeyword?, Keyword.shadow]

/-- CR 122.1b: `(.shadow, Keyword.shadow)` is present in `CounterKind.keywordCounters`. -/
theorem shadow_mem_keywordCounters :
    (CounterKind.shadow, Keyword.shadow) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?, Keyword.shadow]

end CounterKind

namespace Game

/-- CR 122.1b / 702.28a: `keywordCounterAbilities o` grants `Keyword.shadow` if and only if
`o` has at least one shadow counter. -/
theorem keywordCounterAbilities_hasShadow_iff (o : GameObject) :
    KeywordAbility.hasShadow (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .shadow :=
  keywordCounterAbilities_hasSimple_iff .shadow .shadow rfl
    CounterKind.grantedKeyword?_eq_shadow_iff CounterKind.shadow_mem_keywordCounters o

/-- CR 122.1b / 702.28c: Regardless of how many shadow counters are on `o`,
`keywordCounterAbilities o` contains `1` shadow instance when `o` has at least one shadow
counter and `0` otherwise. -/
theorem keywordCounterAbilities_shadow_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .shadow =
      if 0 < o.status.counterCount .shadow then 1 else 0 :=
  keywordCounterAbilities_countSimple_of_counter .shadow .shadow rfl
    CounterKind.grantedKeyword?_eq_shadow_iff CounterKind.shadow_mem_keywordCounters o

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.28a / 702.178b: Shadow functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_shadow (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.shadow = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.28a: Any multiplicity of `Keyword.shadow` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_shadow_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.shadow) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .shadow) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.shadow`. -/
theorem resolveProtectionKeywords_hasShadow (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasShadow (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasShadow ks :=
  resolveProtectionKeywords_hasSimple .shadow src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.shadow`. -/
theorem resolveProtectionKeywords_countSimple_shadow (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .shadow =
      KeywordAbility.countSimple ks .shadow :=
  resolveProtectionKeywords_countSimple .shadow src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.28a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded shadow status. -/
theorem baseKeywordsWithCounters_lki_hasShadow (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasShadow (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasShadow o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .shadow g o hlki

/-- CR 708.2a / 122.1b / 702.28a: A face-down masked non-LKI object has no printed shadow in
`baseKeywordsWithCounters`; it has shadow there iff it has a shadow counter. -/
theorem baseKeywordsWithCounters_faceDown_hasShadow_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasShadow (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .shadow :=
  baseKeywordsWithCounters_faceDown_hasSimple_of_counter .shadow .shadow rfl
    CounterKind.grantedKeyword?_eq_shadow_iff CounterKind.shadow_mem_keywordCounters g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.28a: A face-up non-LKI object has shadow in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has shadow or it has a
shadow counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasShadow_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasShadow (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasShadow (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .shadow :=
  baseKeywordsWithCounters_faceUp_hasSimple_of_counter .shadow .shadow rfl
    CounterKind.grantedKeyword?_eq_shadow_iff CounterKind.shadow_mem_keywordCounters g o hlki hfd

/-- CR 113.7a / 702.28a: On an LKI snapshot, `Game.hasShadow` evaluates directly to
`KeywordAbility.hasShadow o.printed.keywords`. -/
theorem hasShadow_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasShadow o = KeywordAbility.hasShadow o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .shadow g o hlki

/-- CR 613.1f / 702.28a: `"loses all abilities"` (`AbilityRemoval.all`) removes shadow. -/
theorem applyLayer6Removal_all_hasShadow (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasShadow (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .shadow trackKw isOnBf st

/-- CR 613.1f / 702.28a: `"loses indestructible"` leaves shadow untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasShadow (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasShadow (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasShadow st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .shadow (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.28a: `"loses [keywords]"` removes shadow when `Keyword.shadow ∈ ks`. -/
theorem applyLayer6Removal_loseShadow_hasShadow (isOnBf : Bool) (ks : Array KeywordAbility)
    (st : Layer6State) (hmem : Keyword.shadow ∈ ks) :
    KeywordAbility.hasShadow (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .shadow isOnBf ks st hmem

/-- CR 613.1f / 702.28a: `"loses [keywords]"` leaves shadow untouched when `Keyword.shadow ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_shadow (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.shadow ∉ ks) :
    KeywordAbility.hasShadow (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasShadow st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .shadow trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.28c: Layer-6 ability removals never increase the count of shadow instances. -/
theorem applyLayer6Removal_countSimple_shadow_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .shadow ≤
      KeywordAbility.countSimple st.kw .shadow :=
  applyLayer6Removal_countSimple_le .shadow trackKw isOnBf rem st

/-- CR 613.1f / 702.28a: Any Layer-6 entry whose `addKw` contains shadow grants shadow to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasShadow_of_addShadow (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasShadow e.addKw = true) :
    KeywordAbility.hasShadow (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .shadow mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.28c: Applying any Layer-6 entry preserves the single-instance shadow
bound `countSimple ... .shadow ≤ 1`. -/
theorem applyLayer6Entry_countSimple_shadow_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .shadow ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .shadow ≤ 1 :=
  applyLayer6Entry_countSimple_le_one .shadow rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.28a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasShadow`. -/
theorem evalLayer6Fast_hasShadow_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasShadow (g.evalLayer6Fast o).kw =
      KeywordAbility.hasShadow (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasShadow (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed shadow. -/
theorem mkLayer6InitState_masked_hasShadow (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasShadow
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .shadow mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.28c: `mkLayer6InitState` produces at most as many shadow instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_shadow_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .shadow ≤
      KeywordAbility.countSimple bc.keywords .shadow :=
  mkLayer6InitState_countSimple_le .shadow mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 613.1f / 702.28c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of shadow instances. -/
theorem finalizeLayer6State_countSimple_shadow_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw .shadow ≤
      KeywordAbility.countSimple st.kw .shadow :=
  finalizeLayer6State_countSimple_le .shadow g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.28c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .shadow ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_shadow_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .shadow ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .shadow ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .shadow rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.28c: `runLayer6Entries` preserves `countSimple ... .shadow ≤ 1` whenever
`initState` has at most one shadow instance and `finalize` does not increase shadow count. -/
theorem runLayer6Entries_countSimple_shadow_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .shadow ≤
      KeywordAbility.countSimple s.kw .shadow)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .shadow ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .shadow ≤ 1 :=
  runLayer6Entries_countSimple_le_one .shadow rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.28c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
shadow instance on any object whose base card (or LKI snapshot) has at most one printed shadow
instance, regardless of shadow counters, Auras, Equipment, static abilities, or continuous
effects in `g`. -/
theorem evalLayer6Aux_countSimple_shadow_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .shadow ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .shadow ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .shadow rfl g needStaticsTs mode fuel o hle

/-- CR 702.28c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.shadow`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shadow instance. -/
theorem evalLayer6Fast_shadow_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .shadow ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .shadow ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .shadow rfl g o hle

/-- CR 702.28c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.shadow`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shadow instance. -/
theorem evalLayer6_shadow_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .shadow ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .shadow ≤ 1 :=
  evalLayer6_countSimple_le_one .shadow rfl g o hle

/-- CR 702.28c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.shadow`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shadow instance. -/
theorem currentKeywords_shadow_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .shadow ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .shadow ≤ 1 :=
  currentKeywords_countSimple_le_one .shadow rfl g o hle

/-- CR 702.28c / 613.1f: Exact shadow-instance count in `Game.currentKeywords g o` (`1` if
`g.hasShadow o = true` and `0` if `g.hasShadow o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed shadow instance (`hle`). -/
theorem currentKeywords_shadow_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .shadow ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .shadow =
      if g.hasShadow o then 1 else 0 :=
  currentKeywords_countSimple .shadow rfl g o hle

/-! ### 5. CR 702.28b — Symmetric Combat Blocking Evasion & Restriction (`Game.canBlock`) -/

/-- CR 702.28b (part 1): A creature with shadow can't be blocked by creatures without shadow. -/
theorem canBlock_false_of_shadow_attacker_without (g : Game) (blocker attacker : GameObject)
    (hatk : g.hasShadow attacker = true)
    (hblk : g.hasShadow blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hblk]

/-- CR 702.28b (part 2): A creature with shadow can't block creatures without shadow. -/
theorem canBlock_false_of_shadow_blocker_without (g : Game) (blocker attacker : GameObject)
    (hblk : g.hasShadow blocker = true)
    (hatk : g.hasShadow attacker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hblk]

/-- CR 702.28b (necessity): Every legal `(blocker, attacker)` pair under `Game.canBlock`
must agree on `hasShadow` (either both have shadow or neither has shadow). -/
theorem canBlock_shadow_eq (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true) :
    g.hasShadow blocker = g.hasShadow attacker := by
  cases hblk : g.hasShadow blocker <;> cases hatk : g.hasShadow attacker
  · rfl
  · exact absurd (canBlock_false_of_shadow_attacker_without g blocker attacker hatk hblk ▸ h)
      Bool.noConfusion
  · exact absurd (canBlock_false_of_shadow_blocker_without g blocker attacker hblk hatk ▸ h)
      Bool.noConfusion
  · rfl

/-- CR 702.28b (contrapositive): Any mismatch in shadow status prevents blocking. -/
theorem canBlock_false_of_shadow_ne (g : Game) (blocker attacker : GameObject)
    (hne : g.hasShadow blocker ≠ g.hasShadow attacker) :
    g.canBlock blocker attacker = false := by
  cases h : g.canBlock blocker attacker with
  | false => rfl
  | true => exact absurd (canBlock_shadow_eq g blocker attacker h) hne

/-- CR 702.28b (exact clause characterization): The symmetric shadow evasion/restriction
clause in `Game.canBlock` holds if and only if `blocker` and `attacker` have the same shadow
status — permitting shadow-blocks-shadow and non-shadow-blocks-non-shadow while forbidding
both mixed cases. -/
theorem canBlock_shadow_clause_iff (g : Game) (blocker attacker : GameObject) :
    ((!(g.hasShadow attacker) || g.hasShadow blocker) &&
      (!(g.hasShadow blocker) || g.hasShadow attacker)) = true ↔
      g.hasShadow blocker = g.hasShadow attacker := by
  cases g.hasShadow blocker <;> cases g.hasShadow attacker <;> decide

end Game
end Mtg.Engine
