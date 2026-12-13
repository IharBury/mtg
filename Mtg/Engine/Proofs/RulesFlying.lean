import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.9 Flying Rule Proofs (`Mtg.Engine.Proofs.RulesFlying`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.9 (Flying)** and its interactions with CR 113.6, CR 113.7a,
CR 122.1b, CR 305.7, CR 506.3, CR 509.1b, CR 612.2 / 613.1c, CR 613.1f,
CR 702.17b, and CR 708.2a:

- **CR 702.9a** (evasion ability, AST / canonical name / `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?` / tag matching / direct empty
  `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance / `EventObject.hasFlying` LKI consistency)
- **CR 702.9c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .flying ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_flying_count_le_one` / `currentKeywords_flying_count`
  whenever the base card or LKI snapshot has at most one printed flying
  instance)
- **CR 122.1b** (flying keyword counters: `CounterKind.flying.grantedKeyword?`,
  `CounterKind.grantedKeyword?_eq_flying_iff`,
  `CounterKind.flying_mem_keywordCounters`,
  `keywordCounterAbilities_hasFlying_iff`, and single-instance deduplication
  across arbitrary positive flying-counter counts in
  `keywordCounterAbilities_flying_count`)
- **CR 113.6 / 113.7a / 305.7 / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasFlying_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` flying semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.9b, CR 702.17b, CR 506.3 & CR 509.1b** (combat blocking evasion in
  `Game.canBlock`: a creature with flying can't be blocked by creatures without
  flying or reach, necessity `canBlock_flying_requires_flying_or_reach` and
  `canBlock_flying_requires_creature_and_flying_or_reach`, exact conjunct
  characterization `canBlock_flying_clause_iff`, asymmetry showing a blocker's
  own flying imposes no restriction in the flying evasion conjunct when the
  attacker lacks flying, and sufficiency of a flying or reach blocker for the
  flying evasion conjunct).
-/

namespace Mtg.Engine

/-! ### 1. CR 702.9a — Evasion Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.9a: Canonical Oracle text name of `SimpleKeyword.flying`. -/
theorem flying_oracleName : SimpleKeyword.flying.oracleName = "flying" := rfl

/-- CR 702.9a: `SimpleKeyword.flying` belongs to `SimpleKeyword.all`. -/
theorem flying_mem_all : SimpleKeyword.flying ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.9a: `SimpleKeyword.ofName?` parses `"flying"` to `some .flying`. -/
theorem flying_ofName? : SimpleKeyword.ofName? "flying" = some .flying := by
  unfold SimpleKeyword.ofName?
  have htr : "flying".trimAscii.copy = "flying" :=
    trimAscii_copy_eq_self_of_no_ws "flying" (by decide)
  have hlow : "flying".map Char.toLower = "flying" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.9a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Flying"` to
`some .flying`. -/
theorem flying_ofName?_title : SimpleKeyword.ofName? "Flying" = some .flying := by
  unfold SimpleKeyword.ofName?
  have htr : "Flying".trimAscii.copy = "Flying" :=
    trimAscii_copy_eq_self_of_no_ws "Flying" (by decide)
  have hlow : "Flying".map Char.toLower = "flying" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.9c: Multiple instances of flying on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem flying_not_cumulative : SimpleKeyword.flying.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.9a: Layer-3 text-changing effects leave `Keyword.flying`
unchanged. -/
theorem applyTextChanges_flying (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.flying = Keyword.flying :=
  applyTextChanges_simple .flying tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.9a: `KeywordAbility.ofSimpleName?` parses `"flying"` to `some Keyword.flying`. -/
theorem ofSimpleName?_flying : KeywordAbility.ofSimpleName? "flying" = some Keyword.flying := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "flying".trimAscii.copy = "flying" :=
    trimAscii_copy_eq_self_of_no_ws "flying" (by decide)
  have hlow : "flying".map Char.toLower = "flying" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.flying_ofName?]
  rfl

/-- CR 702.9a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Flying"` to
`some Keyword.flying`. -/
theorem ofSimpleName?_flying_title :
    KeywordAbility.ofSimpleName? "Flying" = some Keyword.flying := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Flying".trimAscii.copy = "Flying" :=
    trimAscii_copy_eq_self_of_no_ws "Flying" (by decide)
  have hlow : "Flying".map Char.toLower = "flying" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.flying_ofName?]
  rfl

/-- CR 702.9a: `Keyword.flying` matches the simple keyword tag `.simple sk` if and only if
`sk = .flying`. -/
theorem matchesTag_flying_simple_iff (sk : SimpleKeyword) :
    Keyword.flying.matchesTag (.simple sk) = true ↔ sk = .flying :=
  matchesTag_simple_simple_iff .flying sk

/-- CR 702.9a: `Keyword.flying` never matches any parameterized keyword tag. -/
theorem matchesTag_flying_param (pt : ParamKeywordTag) :
    Keyword.flying.matchesTag (.param pt) = false := rfl

/-- CR 702.9a: Flying is a direct evasion ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_flying_empty :
    KeywordAbility.expand Keyword.flying = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.9a: Layer-3 text-changing effects neither add nor remove flying
from any keyword array. -/
theorem hasFlying_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasFlying (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasFlying ks :=
  hasSimple_applyTextChanges .flying tcs ks

/-- CR 612.2 / 613.1c / 702.9a: Layer-3 text-changing effects preserve the exact number of
flying instances in any keyword array. -/
theorem countSimple_applyTextChanges_flying (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .flying =
      KeywordAbility.countSimple ks .flying :=
  countSimple_applyTextChanges .flying tcs ks

/-! ### 2. CR 702.9c — Redundancy & Deduplication of Multiple Flying Instances -/

/-- CR 702.9c: Multiple instances of flying on the same creature are redundant. -/
theorem flying_not_cumulative : Keyword.flying.isCumulative = false := rfl

/-- `KeywordAbility.hasFlying ks = true` if and only if `Keyword.flying ∈ ks`. -/
theorem hasFlying_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasFlying ks = true ↔ Keyword.flying ∈ ks :=
  hasSimple_iff_mem .flying ks

/-- `0 < KeywordAbility.countSimple ks .flying` if and only if `KeywordAbility.hasFlying ks = true`. -/
theorem countSimple_flying_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .flying ↔ KeywordAbility.hasFlying ks = true :=
  countSimple_pos_iff .flying ks

/-- CR 702.9c: Adding `Keyword.flying` to a keyword array that already has flying is a no-op. -/
theorem add_flying_of_hasFlying {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlying ks = true) :
    KeywordAbility.add ks Keyword.flying = ks :=
  add_simple_of_hasSimple .flying rfl h

/-- Adding `Keyword.flying` guarantees `hasFlying = true`. -/
theorem add_flying_hasFlying (ks : Array KeywordAbility) :
    KeywordAbility.hasFlying (KeywordAbility.add ks Keyword.flying) = true :=
  add_simple_hasSimple .flying rfl ks

/-- Adding any keyword `k` yields `hasFlying = true` iff `ks` already had flying or
`k = Keyword.flying`. -/
theorem add_hasFlying_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasFlying (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasFlying ks = true ∨ k = Keyword.flying :=
  add_hasSimple_iff .flying ks k

/-- CR 702.9c: Merging two flying instances deduplicates to a single instance. -/
theorem merge_flying_dup :
    KeywordAbility.merge #[Keyword.flying] #[Keyword.flying] = #[Keyword.flying] :=
  merge_simple_dup .flying rfl

/-- CR 702.9c: Merging `#[Keyword.flying]` into an array that already has flying is a no-op. -/
theorem merge_flying_of_hasFlying {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlying ks = true) :
    KeywordAbility.merge ks #[Keyword.flying] = ks :=
  merge_simple_of_hasSimple .flying rfl h

/-- Merging two keyword arrays has flying iff either input array has flying. -/
theorem merge_hasFlying_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasFlying (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasFlying a = true ∨ KeywordAbility.hasFlying b = true :=
  merge_hasSimple_iff .flying a b

/-- CR 702.9c: Adding `Keyword.flying` to an array with at most one flying instance produces
exactly one flying instance (never two). -/
theorem countSimple_add_flying_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .flying ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.flying) .flying = 1 :=
  countSimple_add_simple_of_le_one .flying rfl hle

/-- CR 702.9c: Adding any keyword `k` to an array with at most one flying instance preserves
`countSimple ... .flying ≤ 1`. -/
theorem countSimple_add_flying_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .flying ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .flying ≤ 1 :=
  countSimple_add_le_one .flying rfl ks k hle

/-- CR 702.9c: Merging any keyword array `b` (even containing repeated flying entries) into an
array `a` with at most one flying instance never exceeds one flying instance. -/
theorem countSimple_merge_flying_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .flying ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .flying ≤ 1 :=
  countSimple_merge_le_one .flying rfl a b hle

/-- `KeywordAbility.mergeAll kss` has flying iff some input array in `kss` has flying. -/
theorem mergeAll_hasFlying_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasFlying (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasFlying ks = true :=
  mergeAll_hasSimple_iff .flying kss

/-- CR 702.9c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.flying` instance, regardless of how many flying entries appear across `kss`. -/
theorem countSimple_mergeAll_flying_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .flying ≤ 1 :=
  countSimple_mergeAll_le_one .flying rfl kss

end KeywordAbility

namespace EventObject

/-- CR 702.9a / 113.7a: `EventObject.hasFlying` agrees with `KeywordAbility.hasFlying` on the
snapshot's recorded `keywords` array. -/
theorem hasFlying_eq_hasFlying (o : EventObject) :
    o.hasFlying = KeywordAbility.hasFlying o.keywords := rfl

/-- CR 702.9a / 113.7a: `EventObject.hasFlying o = true` if and only if
`Keyword.flying ∈ o.keywords`. -/
theorem hasFlying_iff_mem (o : EventObject) :
    o.hasFlying = true ↔ Keyword.flying ∈ o.keywords :=
  KeywordAbility.hasFlying_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Flying Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.9a: A flying counter grants `Keyword.flying`. -/
theorem flying_grantedKeyword? :
    CounterKind.flying.grantedKeyword? = some Keyword.flying := rfl

/-- CR 122.1b: Only `CounterKind.flying` grants `Keyword.flying` among all counter kinds. -/
theorem grantedKeyword?_eq_flying_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.flying ↔ k = .flying := by
  cases k <;> simp [grantedKeyword?, Keyword.flying]

/-- CR 122.1b: `(.flying, Keyword.flying)` is present in `CounterKind.keywordCounters`. -/
theorem flying_mem_keywordCounters :
    (CounterKind.flying, Keyword.flying) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?, Keyword.flying]

end CounterKind

namespace Game

/-- CR 122.1b / 702.9a: `keywordCounterAbilities o` grants `Keyword.flying` if and only if
`o` has at least one flying counter. -/
theorem keywordCounterAbilities_hasFlying_iff (o : GameObject) :
    KeywordAbility.hasFlying (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .flying :=
  keywordCounterAbilities_hasSimple_iff .flying .flying rfl
    CounterKind.grantedKeyword?_eq_flying_iff CounterKind.flying_mem_keywordCounters o

/-- CR 122.1b / 702.9c: Regardless of how many flying counters are on `o`,
`keywordCounterAbilities o` contains `1` flying instance when `o` has at least one flying
counter and `0` otherwise. -/
theorem keywordCounterAbilities_flying_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .flying =
      if 0 < o.status.counterCount .flying then 1 else 0 :=
  keywordCounterAbilities_countSimple_of_counter .flying .flying rfl
    CounterKind.grantedKeyword?_eq_flying_iff CounterKind.flying_mem_keywordCounters o

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.9a: Flying functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_flying (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.flying = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.9a: Any multiplicity of `Keyword.flying` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_flying_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.flying) = #[] :=
  expandedKeywordTriggers_replicate_empty Keyword.flying rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.flying`. -/
theorem resolveProtectionKeywords_hasFlying (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasFlying (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasFlying ks :=
  resolveProtectionKeywords_hasSimple .flying src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.flying`. -/
theorem resolveProtectionKeywords_countSimple_flying (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .flying =
      KeywordAbility.countSimple ks .flying :=
  resolveProtectionKeywords_countSimple .flying src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.9a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded flying status. -/
theorem baseKeywordsWithCounters_lki_hasFlying (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasFlying (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFlying o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .flying g o hlki

/-- CR 708.2a / 122.1b / 702.9a: A face-down masked non-LKI object has no printed flying in
`baseKeywordsWithCounters`; it has flying there iff it has a flying counter. -/
theorem baseKeywordsWithCounters_faceDown_hasFlying_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasFlying (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .flying :=
  baseKeywordsWithCounters_faceDown_hasSimple_of_counter .flying .flying rfl
    CounterKind.grantedKeyword?_eq_flying_iff CounterKind.flying_mem_keywordCounters g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.9a: A face-up non-LKI object has flying in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has flying or it has a
flying counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasFlying_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasFlying (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasFlying (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .flying :=
  baseKeywordsWithCounters_faceUp_hasSimple_of_counter .flying .flying rfl
    CounterKind.grantedKeyword?_eq_flying_iff CounterKind.flying_mem_keywordCounters g o hlki hfd

/-- CR 113.7a / 702.9a: On an LKI snapshot, `Game.hasFlying` evaluates directly to
`KeywordAbility.hasFlying o.printed.keywords`. -/
theorem hasFlying_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasFlying o = KeywordAbility.hasFlying o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .flying g o hlki

/-- CR 613.1f / 702.9a: `"loses all abilities"` (`AbilityRemoval.all`) removes flying. -/
theorem applyLayer6Removal_all_hasFlying (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasFlying (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .flying trackKw isOnBf st

/-- CR 613.1f / 702.9a: `"loses indestructible"` leaves flying untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasFlying (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasFlying (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasFlying st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .flying (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.9a: `"loses [keywords]"` removes flying when `Keyword.flying ∈ ks`. -/
theorem applyLayer6Removal_loseFlying_hasFlying (isOnBf : Bool) (ks : Array KeywordAbility)
    (st : Layer6State) (hmem : Keyword.flying ∈ ks) :
    KeywordAbility.hasFlying (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .flying isOnBf ks st hmem

/-- CR 613.1f / 702.9a: `"loses [keywords]"` leaves flying untouched when
`Keyword.flying ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_flying (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.flying ∉ ks) :
    KeywordAbility.hasFlying (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasFlying st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .flying trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.9c: Layer-6 ability removals never increase the count of flying instances. -/
theorem applyLayer6Removal_countSimple_flying_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .flying ≤
      KeywordAbility.countSimple st.kw .flying :=
  applyLayer6Removal_countSimple_le .flying trackKw isOnBf rem st

/-- CR 613.1f / 702.9a: Any Layer-6 entry whose `addKw` contains flying grants flying to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasFlying_of_addFlying (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasFlying e.addKw = true) :
    KeywordAbility.hasFlying (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .flying mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.9c: Applying any Layer-6 entry preserves the single-instance flying bound
`countSimple ... .flying ≤ 1`. -/
theorem applyLayer6Entry_countSimple_flying_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .flying ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .flying ≤
      1 :=
  applyLayer6Entry_countSimple_le_one .flying rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.9a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasFlying`. -/
theorem evalLayer6Fast_hasFlying_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFlying (g.evalLayer6Fast o).kw =
      KeywordAbility.hasFlying (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasFlying (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed flying. -/
theorem mkLayer6InitState_masked_hasFlying (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasFlying
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .flying mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.9c: `mkLayer6InitState` produces at most as many flying instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_flying_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .flying ≤
      KeywordAbility.countSimple bc.keywords .flying :=
  mkLayer6InitState_countSimple_le .flying mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 613.1f / 702.9c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of flying instances. -/
theorem finalizeLayer6State_countSimple_flying_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw .flying ≤
      KeywordAbility.countSimple st.kw .flying :=
  finalizeLayer6State_countSimple_le .flying g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

/-- CR 613.1f / 702.9c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .flying ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_flying_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .flying ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .flying ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .flying rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur
    hle

/-- CR 613.1f / 702.9c: `runLayer6Entries` preserves `countSimple ... .flying ≤ 1` whenever
`initState` has at most one flying instance and `finalize` does not increase flying count. -/
theorem runLayer6Entries_countSimple_flying_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .flying ≤
      KeywordAbility.countSimple s.kw .flying)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .flying ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .flying ≤ 1 :=
  runLayer6Entries_countSimple_le_one .flying rfl needStaticsTs mode trackKw isOnBf oObjTs
    mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.9c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one flying
instance on any object whose base card (or LKI snapshot) has at most one printed flying
instance (`hle`), regardless of flying counters, Auras, Equipment, static abilities, or
continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_flying_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .flying ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .flying ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .flying rfl g needStaticsTs mode fuel o hle

/-- CR 702.9c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.flying`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed flying instance
(`hle`). -/
theorem evalLayer6Fast_flying_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .flying ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .flying ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .flying rfl g o hle

/-- CR 702.9c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.flying` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed flying instance (`hle`). -/
theorem evalLayer6_flying_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .flying ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .flying ≤ 1 :=
  evalLayer6_countSimple_le_one .flying rfl g o hle

/-- CR 702.9c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.flying`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed flying instance
(`hle`). -/
theorem currentKeywords_flying_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .flying ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .flying ≤ 1 :=
  currentKeywords_countSimple_le_one .flying rfl g o hle

/-- CR 702.9c / 613.1f: Exact flying-instance count in `Game.currentKeywords g o` (`1` if
`g.hasFlying o = true` and `0` if `g.hasFlying o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed flying instance (`hle`). -/
theorem currentKeywords_flying_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .flying ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .flying =
      if g.hasFlying o then 1 else 0 :=
  currentKeywords_countSimple .flying rfl g o hle

/-! ### 5. CR 702.9b, CR 702.17b, CR 506.3 & CR 509.1b — Combat Blocking Evasion (`Game.canBlock`) -/

/-- CR 702.9b / 509.1b: A creature with flying can't be blocked by a creature with neither flying
nor reach. -/
theorem canBlock_false_of_flying_without_flying_or_reach (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false)
    (hblkReach : g.hasReach blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hblkFly, hblkReach]

/-- CR 702.9b / 702.17b / 509.1b (necessity): Every legal blocker of an attacking creature with
flying under `Game.canBlock` must have flying or reach. -/
theorem canBlock_flying_requires_flying_or_reach (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFlying attacker = true) :
    g.hasFlying blocker = true ∨ g.hasReach blocker = true := by
  cases hfly : g.hasFlying blocker with
  | true => exact Or.inl rfl
  | false =>
    cases hreach : g.hasReach blocker with
    | true => exact Or.inr rfl
    | false =>
      exact absurd
        ((canBlock_false_of_flying_without_flying_or_reach g blocker attacker hatk hfly hreach) ▸ h)
        Bool.noConfusion

/-- CR 506.3 / 509.1b / 702.9b / 702.17b: Every legal blocker of an attacking creature with
flying under `Game.canBlock` is a creature (CR 506.3) with flying or reach
(CR 702.9b / 702.17b / 509.1b). (Other `Game.canBlock` checks — such as battlefield presence,
defending-team control, untapped/unblocked status, card-specific `creaturesWithoutFlyingCantBlock`
and `leftoverFlyingRestriction`, and other evasion/blocking restrictions — still apply.) -/
theorem canBlock_flying_requires_creature_and_flying_or_reach (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFlying attacker = true) :
    g.isCreature blocker = true ∧
      (g.hasFlying blocker = true ∨ g.hasReach blocker = true) := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  exact ⟨hcr, canBlock_flying_requires_flying_or_reach g blocker attacker h hatk⟩

/-- CR 702.9b / 702.17b (exact conjunct characterization): The flying evasion conjunct in
`Game.canBlock` holds if and only if whenever `attacker` has flying, `blocker` has flying or
reach. (This characterizes only the CR 702.9b flying evasion conjunct; other `Game.canBlock`
checks — including card-specific `creaturesWithoutFlyingCantBlock` and
`leftoverFlyingRestriction` as well as other blocking restrictions and evasions — still apply.) -/
theorem canBlock_flying_clause_iff (g : Game) (blocker attacker : GameObject) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true ↔
      (g.hasFlying attacker = true →
        g.hasFlying blocker = true ∨ g.hasReach blocker = true) := by
  cases g.hasFlying attacker <;>
    cases g.hasFlying blocker <;>
    cases g.hasReach blocker <;>
    decide

/-- CR 702.9b (vacuous case / asymmetry): Unlike shadow, flying is one-directional — when
`attacker` does not have flying, the CR 702.9b flying evasion conjunct in `Game.canBlock` holds
vacuously regardless of whether `blocker` has flying (so a blocker's own flying imposes no
restriction in this conjunct). (Separate `Game.canBlock` checks — such as card-specific
`leftoverFlyingRestriction`, `creaturesWithoutFlyingCantBlock`, and other blocking restrictions —
still apply.) -/
theorem canBlock_flying_clause_of_no_attacker_flying (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = false) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hatk]

/-- CR 702.9b (second sentence — "A creature with flying can block a creature with or without
flying"): Any blocker with flying satisfies the flying evasion conjunct in `Game.canBlock`
regardless of whether `attacker` has flying. (Other `Game.canBlock` checks — such as
card-specific `leftoverFlyingRestriction`, `creaturesWithoutFlyingCantBlock`, and other blocking
restrictions/evasions — still apply.) -/
theorem canBlock_flying_clause_of_flying_blocker (g : Game)
    (blocker attacker : GameObject)
    (hfly : g.hasFlying blocker = true) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hfly]

/-- CR 702.9b / 702.17b: Any blocker with reach satisfies the flying evasion conjunct in
`Game.canBlock` even when `attacker` has flying and `blocker` does not. (Other `Game.canBlock`
checks — including `creaturesWithoutFlyingCantBlock` and other blocking restrictions/evasions —
still apply.) -/
theorem canBlock_flying_clause_of_reach_blocker (g : Game)
    (blocker attacker : GameObject)
    (hreach : g.hasReach blocker = true) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hreach]

end Game
end Mtg.Engine
