import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.3 Defender Rule Proofs (`Mtg.Engine.Proofs.RulesDefender`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.3 (Defender)** and its interactions with CR 113.6, CR 113.7a,
CR 122.1b, CR 302.6, CR 305.7, CR 506.3, CR 508.1a, CR 508.1c, CR 609.4,
CR 612.2 / 613.1c, CR 613.1f, and CR 708.2a:

- **CR 702.3a** (static ability, AST / canonical name / `ofName?` / tag
  matching / direct empty `KeywordAbility.expand` / zero expanded triggers /
  Layer-3 text-change invariance)
- **CR 702.3c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .defender ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_defender_count_le_one` / `currentKeywords_defender_count`
  whenever the base card or LKI snapshot has at most one printed defender
  instance)
- **CR 122.1b** (no keyword counter grants defender:
  `CounterKind.grantedKeyword?_ne_defender`,
  `keywordCounterAbilities_hasDefender_false`, and
  `keywordCounterAbilities_defender_count_zero`)
- **CR 113.6 / 113.7a / 305.7 / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasDefender_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` defender semantics
  and `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.3b, CR 609.4, CR 506.3 & CR 508.1a/c** (attacking restriction in
  `Game.canAttack` and `"can attack as though it didn't have defender"`
  override in `Game.mayAttackDespiteDefender`: CR 702.3b prohibits a creature
  with defender from attacking — checked as a CR 508.1c restriction — while
  CR 609.4 `"as though"` effects modeled by `Game.mayAttackDespiteDefender`
  treat the creature as not having defender for attacking; covers
  empty-battlefield non-override, soundness of self-scoped and scope-matching
  `.attackDespiteDefender` battlefield statics, prohibition
  `canAttack_false_of_defender`, necessity
  `canAttack_defender_requires_override` and
  `canAttack_defender_requires_creature_and_override`, exact conjunct
  characterization `canAttack_defender_clause_iff`, and sufficiency of lacking
  defender or having an active override for the defender conjunct).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.defender` -/

private theorem objectId_beq_self (id : ObjectId) : (id == id) = true := by
  cases id with
  | mk r => exact beq_self_eq_true r

/-! ### 1. CR 702.3a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.3a: Canonical Oracle text name of `SimpleKeyword.defender`. -/
theorem defender_oracleName : SimpleKeyword.defender.oracleName = "defender" := rfl

/-- CR 702.3a: `SimpleKeyword.defender` belongs to `SimpleKeyword.all`. -/
theorem defender_mem_all : SimpleKeyword.defender ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all .defender

/-- CR 702.3a: `SimpleKeyword.ofName?` parses `"defender"` to `some .defender`. -/
theorem defender_ofName? : SimpleKeyword.ofName? "defender" = some .defender := by
  unfold SimpleKeyword.ofName?
  have htr : "defender".trimAscii.copy = "defender" :=
    trimAscii_copy_eq_self_of_no_ws "defender" (by decide)
  have hlow : "defender".map Char.toLower = "defender" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.3a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Defender"` to
`some .defender`. -/
theorem defender_ofName?_title : SimpleKeyword.ofName? "Defender" = some .defender := by
  unfold SimpleKeyword.ofName?
  have htr : "Defender".trimAscii.copy = "Defender" :=
    trimAscii_copy_eq_self_of_no_ws "Defender" (by decide)
  have hlow : "Defender".map Char.toLower = "defender" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.3c: Multiple instances of defender on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem defender_not_cumulative : SimpleKeyword.defender.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.3a: Layer-3 text-changing effects leave `Keyword.defender`
unchanged. -/
theorem applyTextChanges_defender (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.defender = Keyword.defender :=
  applyTextChanges_simple .defender tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.3a: `Keyword.defender` matches the simple keyword tag `.simple sk` if and only if
`sk = .defender`. -/
theorem matchesTag_defender_simple_iff (sk : SimpleKeyword) :
    Keyword.defender.matchesTag (.simple sk) = true ↔ sk = .defender :=
  matchesTag_simple_simple_iff .defender sk

/-- CR 702.3a: `Keyword.defender` never matches any parameterized keyword tag. -/
theorem matchesTag_defender_param (pt : ParamKeywordTag) :
    Keyword.defender.matchesTag (.param pt) = false :=
  matchesTag_simple_param .defender (by decide) pt

/-- CR 702.3a: Defender is a direct static ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_defender_empty :
    KeywordAbility.expand Keyword.defender = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.3a: Layer-3 text-changing effects neither add nor remove defender
from any keyword array. -/
theorem hasDefender_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasDefender (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasDefender ks :=
  hasSimple_applyTextChanges .defender tcs ks

/-- CR 612.2 / 613.1c / 702.3a: Layer-3 text-changing effects preserve the exact number of
defender instances in any keyword array. -/
theorem countSimple_applyTextChanges_defender (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .defender =
      KeywordAbility.countSimple ks .defender :=
  countSimple_applyTextChanges .defender tcs ks

/-! ### 2. CR 702.3c — Redundancy & Deduplication of Multiple Defender Instances -/

/-- CR 702.3c: Multiple instances of defender on the same creature are redundant. -/
theorem defender_not_cumulative : Keyword.defender.isCumulative = false := rfl

/-- `KeywordAbility.hasDefender ks = true` if and only if `Keyword.defender ∈ ks`. -/
theorem hasDefender_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasDefender ks = true ↔ Keyword.defender ∈ ks :=
  hasSimple_iff_mem .defender ks

/-- `0 < KeywordAbility.countSimple ks .defender` if and only if
`KeywordAbility.hasDefender ks = true`. -/
theorem countSimple_defender_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .defender ↔ KeywordAbility.hasDefender ks = true :=
  countSimple_pos_iff .defender ks

/-- CR 702.3c: Adding `Keyword.defender` to a keyword array that already has defender is a
no-op. -/
theorem add_defender_of_hasDefender {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDefender ks = true) :
    KeywordAbility.add ks Keyword.defender = ks :=
  add_simple_of_hasSimple .defender rfl h

/-- Adding `Keyword.defender` guarantees `hasDefender = true`. -/
theorem add_defender_hasDefender (ks : Array KeywordAbility) :
    KeywordAbility.hasDefender (KeywordAbility.add ks Keyword.defender) = true :=
  add_simple_hasSimple .defender rfl ks

/-- Adding any keyword `k` yields `hasDefender = true` iff `ks` already had defender or
`k = Keyword.defender`. -/
theorem add_hasDefender_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDefender (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasDefender ks = true ∨ k = Keyword.defender :=
  add_hasSimple_iff .defender ks k

/-- CR 702.3c: Merging two defender instances deduplicates to a single instance. -/
theorem merge_defender_dup :
    KeywordAbility.merge #[Keyword.defender] #[Keyword.defender] = #[Keyword.defender] :=
  merge_simple_dup .defender rfl

/-- CR 702.3c: Merging `#[Keyword.defender]` into an array that already has defender is a
no-op. -/
theorem merge_defender_of_hasDefender {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDefender ks = true) :
    KeywordAbility.merge ks #[Keyword.defender] = ks :=
  merge_simple_of_hasSimple .defender rfl h

/-- Merging two keyword arrays has defender iff either input array has defender. -/
theorem merge_hasDefender_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasDefender (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasDefender a = true ∨ KeywordAbility.hasDefender b = true :=
  merge_hasSimple_iff .defender a b

/-- CR 702.3c: Adding `Keyword.defender` to an array with at most one defender instance produces
exactly one defender instance (never two). -/
theorem countSimple_add_defender_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .defender ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.defender) .defender = 1 :=
  countSimple_add_simple_of_le_one .defender rfl hle

/-- CR 702.3c: Adding any keyword `k` to an array with at most one defender instance preserves
`countSimple ... .defender ≤ 1`. -/
theorem countSimple_add_defender_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .defender ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .defender ≤ 1 :=
  countSimple_add_le_one .defender rfl ks k hle

/-- CR 702.3c: Merging any keyword array `b` (even containing repeated defender entries) into an
array `a` with at most one defender instance never exceeds one defender instance. -/
theorem countSimple_merge_defender_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .defender ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .defender ≤ 1 :=
  countSimple_merge_le_one .defender rfl a b hle

/-- `KeywordAbility.mergeAll kss` has defender iff some input array in `kss` has defender. -/
theorem mergeAll_hasDefender_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasDefender (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasDefender ks = true :=
  mergeAll_hasSimple_iff .defender kss

/-- CR 702.3c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.defender` instance, regardless of how many defender entries appear across `kss`. -/
theorem countSimple_mergeAll_defender_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .defender ≤ 1 :=
  countSimple_mergeAll_le_one .defender rfl kss

end KeywordAbility

/-! ### 3. CR 122.1b — No Defender Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.defender`. -/
theorem grantedKeyword?_ne_defender (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.defender :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.defender rfl

end CounterKind

namespace Game

/-- CR 122.1b / 702.3a: Keyword counters on `o` never grant `Keyword.defender`. -/
theorem keywordCounterAbilities_hasDefender_false (o : GameObject) :
    KeywordAbility.hasDefender (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false .defender
    CounterKind.grantedKeyword?_ne_defender o

/-- CR 122.1b / 702.3c: `keywordCounterAbilities o` always contains zero `Keyword.defender`
instances. -/
theorem keywordCounterAbilities_defender_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .defender = 0 :=
  keywordCounterAbilities_countSimple_zero .defender
    CounterKind.grantedKeyword?_ne_defender o

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.3a / 702.178b: Defender functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_defender (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.defender = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.3a: Any multiplicity of `Keyword.defender` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_defender_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.defender) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .defender) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.defender`. -/
theorem resolveProtectionKeywords_hasDefender (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasDefender (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasDefender ks :=
  resolveProtectionKeywords_hasSimple .defender src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.defender`. -/
theorem resolveProtectionKeywords_countSimple_defender (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .defender =
      KeywordAbility.countSimple ks .defender :=
  resolveProtectionKeywords_countSimple .defender src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.3a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the snapshot's
recorded defender status. -/
theorem baseKeywordsWithCounters_lki_hasDefender (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasDefender (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDefender o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .defender g o hlki

/-- CR 708.2a / 122.1b / 702.3a: A face-down masked non-LKI object has no defender in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
defender). -/
theorem baseKeywordsWithCounters_faceDown_hasDefender (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasDefender (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false .defender
    CounterKind.grantedKeyword?_ne_defender g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.3a: A face-up non-LKI object has defender in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has defender (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasDefender (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasDefender (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDefender (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter .defender
    CounterKind.grantedKeyword?_ne_defender g o hlki hfd

/-- CR 113.7a / 702.3a: On an LKI snapshot, `Game.hasDefender` evaluates directly to
`KeywordAbility.hasDefender o.printed.keywords`. -/
theorem hasDefender_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasDefender o = KeywordAbility.hasDefender o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .defender g o hlki

/-- CR 613.1f / 702.3a: `"loses all abilities"` (`AbilityRemoval.all`) removes defender. -/
theorem applyLayer6Removal_all_hasDefender (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasDefender (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .defender trackKw isOnBf st

/-- CR 613.1f / 702.3a: `"loses indestructible"` leaves defender untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasDefender (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasDefender (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasDefender st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .defender (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.3a: `"loses [keywords]"` removes defender when `Keyword.defender ∈ ks`. -/
theorem applyLayer6Removal_loseDefender_hasDefender (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.defender ∈ ks) :
    KeywordAbility.hasDefender (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      false :=
  applyLayer6Removal_loseSimple_hasSimple .defender isOnBf ks st hmem

/-- CR 613.1f / 702.3a: `"loses [keywords]"` leaves defender untouched when
`Keyword.defender ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_defender (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.defender ∉ ks) :
    KeywordAbility.hasDefender (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasDefender st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .defender trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.3c: Layer-6 ability removals never increase the count of defender
instances. -/
theorem applyLayer6Removal_countSimple_defender_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .defender ≤
      KeywordAbility.countSimple st.kw .defender :=
  applyLayer6Removal_countSimple_le .defender trackKw isOnBf rem st

/-- CR 613.1f / 702.3a: Any Layer-6 entry whose `addKw` contains defender grants defender to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasDefender_of_addDefender (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasDefender e.addKw = true) :
    KeywordAbility.hasDefender (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .defender mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.3c: Applying any Layer-6 entry preserves the single-instance defender bound
`countSimple ... .defender ≤ 1`. -/
theorem applyLayer6Entry_countSimple_defender_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .defender ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .defender ≤
      1 :=
  applyLayer6Entry_countSimple_le_one .defender rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.3a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasDefender`. -/
theorem evalLayer6Fast_hasDefender_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasDefender (g.evalLayer6Fast o).kw =
      KeywordAbility.hasDefender (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasDefender (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed defender. -/
theorem mkLayer6InitState_masked_hasDefender (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDefender
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .defender mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.3c: `mkLayer6InitState` produces at most as many defender instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_defender_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .defender ≤
      KeywordAbility.countSimple bc.keywords .defender :=
  mkLayer6InitState_countSimple_le .defender mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 613.1f / 702.3c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords` filtering)
never increases the count of defender instances. -/
theorem finalizeLayer6State_countSimple_defender_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      .defender ≤
      KeywordAbility.countSimple st.kw .defender :=
  finalizeLayer6State_countSimple_le .defender g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.3c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .defender ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_defender_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .defender ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .defender ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .defender rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.3c: `runLayer6Entries` preserves `countSimple ... .defender ≤ 1` whenever
`initState` has at most one defender instance and `finalize` does not increase defender
count. -/
theorem runLayer6Entries_countSimple_defender_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .defender ≤
      KeywordAbility.countSimple s.kw .defender)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .defender ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .defender ≤ 1 :=
  runLayer6Entries_countSimple_le_one .defender rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.3c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one defender
instance on any object whose base card (or LKI snapshot) has at most one printed defender
instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous effects in
`g`. -/
theorem evalLayer6Aux_countSimple_defender_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .defender ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .defender ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .defender rfl g needStaticsTs mode fuel o hle

/-- CR 702.3c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.defender`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed defender instance
(`hle`). -/
theorem evalLayer6Fast_defender_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .defender ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .defender ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .defender rfl g o hle

/-- CR 702.3c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.defender` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed defender instance (`hle`). -/
theorem evalLayer6_defender_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .defender ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .defender ≤ 1 :=
  evalLayer6_countSimple_le_one .defender rfl g o hle

/-- CR 702.3c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.defender`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed defender instance
(`hle`). -/
theorem currentKeywords_defender_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .defender ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .defender ≤ 1 :=
  currentKeywords_countSimple_le_one .defender rfl g o hle

/-- CR 702.3c / 613.1f: Exact defender-instance count in `Game.currentKeywords g o` (`1` if
`g.hasDefender o = true` and `0` if `g.hasDefender o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed defender instance (`hle`). -/
theorem currentKeywords_defender_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .defender ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .defender =
      if g.hasDefender o then 1 else 0 :=
  currentKeywords_countSimple .defender rfl g o hle

/-! ### 5. CR 702.3b, CR 609.4, CR 506.3 & CR 508.1a/c — Attacking Restriction & Override (`Game.canAttack`) -/

private theorem mem_battlefieldAndEmblems_of_mem_battlefield_def (g : Game) (src : GameObject)
    (hbf : src ∈ g.battlefield) : src ∈ g.battlefieldAndEmblems := by
  unfold Game.battlefieldAndEmblems
  by_cases hemp : (g.zoneObjects .command).isEmpty = true
  · simp [hemp, hbf]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    suffices ∀ (xs : List GameObject) (acc : Array GameObject),
        src ∈ acc →
        src ∈ xs.foldl (fun acc o => if Game.isCommandActiveCard o (g.baseCard o) then acc.push o else acc) acc from
      this (g.zoneObjects .command).toList g.battlefield hbf
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · exact Array.mem_push.mpr (Or.inl hacc)
      · exact hacc

/-- CR 609.4 / 702.3b: When the battlefield and active command zone are empty, no static
`.attackDespiteDefender` rule is active in `Game.mayAttackDespiteDefender`, so it returns `false`. -/
theorem mayAttackDespiteDefender_false_of_empty_battlefield (g : Game) (o : GameObject)
    (hemp : g.battlefield.isEmpty = true)
    (hcmd : (g.zoneObjects .command).isEmpty = true) :
    g.mayAttackDespiteDefender o = false := by
  have hsz : g.battlefield.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : g.battlefield = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hbe : g.battlefieldAndEmblems = #[] := by
    unfold battlefieldAndEmblems
    simp [hcmd, hnil]
  unfold mayAttackDespiteDefender anyBattlefieldStaticRule
  rw [hbe]
  simp

/-- CR 609.4 / 702.3b: If battlefield permanent `src` with `o.id = src.id` has an active
self-scoped `"can attack as though it didn't have defender"` static ability
(`.ruleModifying cond? (.combat (.attackDespiteDefender .self))`), then
`Game.mayAttackDespiteDefender g o = true`. -/
theorem mayAttackDespiteDefender_of_self_static (g : Game) (o src : GameObject)
    (cond? : Option Condition)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.attackDespiteDefender .self)) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hid : o.id = src.id) :
    g.mayAttackDespiteDefender o = true := by
  unfold mayAttackDespiteDefender anyBattlefieldStaticRule
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨src, Array.mem_toList_iff.mpr (mem_battlefieldAndEmblems_of_mem_battlefield_def g src hbf), ?_⟩
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨StaticAbility.ruleModifying cond? (.combat (.attackDespiteDefender .self)),
    Array.mem_toList_iff.mpr hab, ?_⟩
  dsimp only [StaticAbility.anyRuleWithScope]
  rw [RuleModification.flatten.eq_def]
  dsimp only
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨.combat (.attackDespiteDefender .self), by simp, ?_⟩
  dsimp only [ruleScopeMatches]
  rw [hcond, hid, objectId_beq_self]
  rfl

/-- CR 609.4 / 702.3b: If any battlefield permanent `src` has an active scope-matching
`"can attack as though they didn't have defender"` static ability
(`.ruleModifying cond? (.combat (.attackDespiteDefender (.matching sc)))`) whose scope matches
`o`, then `Game.mayAttackDespiteDefender g o = true`. -/
theorem mayAttackDespiteDefender_of_matching_static (g : Game) (o src : GameObject)
    (cond? : Option Condition) (sc : ObjectFilter)
    (hbf : src ∈ g.battlefield)
    (hab : StaticAbility.ruleModifying cond? (.combat (.attackDespiteDefender (.matching sc))) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) c) =
      true)
    (hmatch : g.matchesStaticScopeFull src ((g.controllerOf src).getD src.owner) o sc = true) :
    g.mayAttackDespiteDefender o = true := by
  unfold mayAttackDespiteDefender anyBattlefieldStaticRule
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨src, Array.mem_toList_iff.mpr (mem_battlefieldAndEmblems_of_mem_battlefield_def g src hbf), ?_⟩
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨StaticAbility.ruleModifying cond? (.combat (.attackDespiteDefender (.matching sc))),
    Array.mem_toList_iff.mpr hab, ?_⟩
  dsimp only [StaticAbility.anyRuleWithScope]
  rw [RuleModification.flatten.eq_def]
  dsimp only
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨.combat (.attackDespiteDefender (.matching sc)), by simp, ?_⟩
  dsimp only [ruleScopeMatches]
  rw [hcond, hmatch]
  rfl

/-- CR 702.3b / 508.1c: A creature with defender can't attack; in `Game.canAttack`, when
`g.hasDefender o = true` and no CR 609.4 `Game.mayAttackDespiteDefender` override applies,
`g.canAttack o = false`. -/
theorem canAttack_false_of_defender (g : Game) (o : GameObject)
    (hdef : g.hasDefender o = true)
    (hno : g.mayAttackDespiteDefender o = false) :
    g.canAttack o = false := by
  unfold canAttack
  simp [hdef, hno]

/-- CR 702.3b / 609.4 (necessity): Any permanent with defender that `Game.canAttack` permits to
attack must have an active CR 609.4 `Game.mayAttackDespiteDefender` override. -/
theorem canAttack_defender_requires_override (g : Game) (o : GameObject)
    (h : g.canAttack o = true)
    (hdef : g.hasDefender o = true) :
    g.mayAttackDespiteDefender o = true := by
  cases hov : g.mayAttackDespiteDefender o with
  | true => rfl
  | false =>
    exact absurd ((canAttack_false_of_defender g o hdef hov) ▸ h) Bool.noConfusion

/-- CR 506.3 / 508.1a / 302.6 / 508.1c / 609.4 / 702.3b: Any permanent with defender that
`Game.canAttack` permits to attack must be a creature (CR 506.3), on the battlefield, controlled
by the active player, untapped, and free of summoning sickness (CR 508.1a / 302.6), and must have
an active CR 609.4 `Game.mayAttackDespiteDefender` override bypassing the CR 702.3b / 508.1c
defender restriction. (Other `Game.canAttack` checks such as `activeCombatAttackerPred?` and
static `.cantAttack` / `.cantAttackUnless` rules still apply.) -/
theorem canAttack_defender_requires_creature_and_override (g : Game) (o : GameObject)
    (h : g.canAttack o = true)
    (hdef : g.hasDefender o = true) :
    o.isOnBattlefield = true ∧
      g.isCreature o = true ∧
      g.controlledBy o g.activePlayer = true ∧
      o.status.tapped = false ∧
      g.hasSummoningSickness o = false ∧
      g.mayAttackDespiteDefender o = true := by
  have hbf : o.isOnBattlefield = true := by
    cases h1 : o.isOnBattlefield with
    | true => rfl
    | false =>
      have hf : g.canAttack o = false := by unfold canAttack; simp [h1]
      exact absurd (hf ▸ h) Bool.noConfusion
  have hcr : g.isCreature o = true := by
    cases h1 : g.isCreature o with
    | true => rfl
    | false =>
      have hf : g.canAttack o = false := by unfold canAttack; simp [h1]
      exact absurd (hf ▸ h) Bool.noConfusion
  have hctrl : g.controlledBy o g.activePlayer = true := by
    cases h1 : g.controlledBy o g.activePlayer with
    | true => rfl
    | false =>
      have hf : g.canAttack o = false := by unfold canAttack; simp [h1]
      exact absurd (hf ▸ h) Bool.noConfusion
  have huntap : o.status.tapped = false := by
    cases h1 : o.status.tapped with
    | false => rfl
    | true =>
      have hf : g.canAttack o = false := by unfold canAttack; simp [h1]
      exact absurd (hf ▸ h) Bool.noConfusion
  have hnosick : g.hasSummoningSickness o = false := by
    cases h1 : g.hasSummoningSickness o with
    | false => rfl
    | true =>
      have hf : g.canAttack o = false := by unfold canAttack; simp [h1]
      exact absurd (hf ▸ h) Bool.noConfusion
  exact ⟨hbf, hcr, hctrl, huntap, hnosick, canAttack_defender_requires_override g o h hdef⟩

/-- CR 702.3b / 609.4 (exact conjunct characterization): The defender conjunct in `Game.canAttack`
holds if and only if whenever `o` has defender, `Game.mayAttackDespiteDefender` permits `o` to
attack as though it didn't have defender (CR 609.4). (This characterizes only the defender
conjunct; other attacking legality conditions in `Game.canAttack` — CR 506.3 creature type,
CR 508.1a battlefield presence, active-player control, untapped status, and summoning sickness,
and other CR 508.1c static attack restrictions — still apply.) -/
theorem canAttack_defender_clause_iff (g : Game) (o : GameObject) :
    (!g.hasDefender o || g.mayAttackDespiteDefender o) = true ↔
      (g.hasDefender o = true → g.mayAttackDespiteDefender o = true) := by
  cases g.hasDefender o <;> cases g.mayAttackDespiteDefender o <;> decide

/-- CR 702.3b: When `o` does not have defender, the defender conjunct in `Game.canAttack` holds
vacuously (regardless of `Game.mayAttackDespiteDefender`). -/
theorem canAttack_defender_clause_of_no_defender (g : Game) (o : GameObject)
    (hdef : g.hasDefender o = false) :
    (!g.hasDefender o || g.mayAttackDespiteDefender o) = true := by
  simp [hdef]

/-- CR 609.4 / 702.3b: When an active CR 609.4 `"as though"` effect causes
`Game.mayAttackDespiteDefender g o = true`, the defender conjunct in `Game.canAttack` holds even
when `g.hasDefender o = true`. -/
theorem canAttack_defender_clause_of_override (g : Game) (o : GameObject)
    (hov : g.mayAttackDespiteDefender o = true) :
    (!g.hasDefender o || g.mayAttackDespiteDefender o) = true := by
  simp [hov]

end Game
end Mtg.Engine
