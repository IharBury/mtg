import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.17 Reach Rule Proofs (`Mtg.Engine.Proofs.RulesReach`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.17 (Reach)** and its interactions with CR 101.2, CR 113.6,
CR 113.7a, CR 122.1b, CR 305.7, CR 506.3, CR 509.1b, CR 612.2 / 613.1c,
CR 613.1a,f, CR 702.9a–b, and CR 708.2a:

- **CR 702.17a** (static ability, AST / canonical name / `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?` / tag matching / direct empty
  `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance / `EventObject.hasSimpleKeyword ... .reach` LKI consistency)
- **CR 702.17c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .reach ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_reach_count_le_one` / `currentKeywords_reach_count`
  whenever the base card or LKI snapshot has at most one printed reach
  instance)
- **CR 122.1b** (reach keyword counters: `CounterKind.reach.oracleName`,
  `CounterKind.reach.grantedKeyword?`,
  `CounterKind.grantedKeyword?_eq_reach_iff`,
  `CounterKind.reach_mem_keywordCounters`,
  `keywordCounterAbilities_hasReach_iff`, and single-instance deduplication
  across arbitrary positive reach-counter counts in
  `keywordCounterAbilities_reach_count`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a** (battlefield-only
  zone scope, `resolveProtectionKeywords` and `baseKeywordsWithCounters`
  characterizations for LKI snapshots, face-down permanents, and face-up
  permanents, `hasReach_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` reach semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.17a–b, CR 702.9a–b, CR 506.3 & CR 509.1b** (combat blocking with
  reach and distinction from flying in `Game.canBlock`: a blocker with reach
  satisfies the CR 702.9b / 702.17b flying evasion conjunct even without flying;
  when the attacker has flying and the blocker lacks flying, that conjunct holds
  iff `g.hasReach blocker = true`; a creature with neither flying nor reach
  cannot block a flying attacker, and every legal non-flying blocker of a flying
  attacker is a creature (CR 506.3) with reach (CR 702.17b / 702.9b / 509.1b);
  because reach is a static ability rather than an evasion ability (CR 702.17a),
  the flying/reach conjunct imposes no restriction when the attacker lacks
  flying even if the attacker has reach; and reach does not grant flying under
  flying-specific blocking restrictions such as `creaturesWithoutFlyingCantBlock`
  or `leftoverFlyingRestriction`).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.reach` -/

/-! ### 1. CR 702.17a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.17a: Canonical Oracle text name of `SimpleKeyword.reach`. -/
theorem reach_oracleName : SimpleKeyword.reach.oracleName = "reach" := rfl

/-- CR 702.17a: `SimpleKeyword.reach` belongs to `SimpleKeyword.all`. -/
theorem reach_mem_all : SimpleKeyword.reach ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.17a: `SimpleKeyword.ofName?` parses `"reach"` to `some .reach`. -/
theorem reach_ofName? : SimpleKeyword.ofName? "reach" = some .reach := by
  unfold SimpleKeyword.ofName?
  have htr : "reach".trimAscii.copy = "reach" :=
    trimAscii_copy_eq_self_of_no_ws "reach" (by decide)
  have hlow : "reach".map Char.toLower = "reach" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.17a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Reach"` to
`some .reach`. -/
theorem reach_ofName?_title : SimpleKeyword.ofName? "Reach" = some .reach := by
  unfold SimpleKeyword.ofName?
  have htr : "Reach".trimAscii.copy = "Reach" :=
    trimAscii_copy_eq_self_of_no_ws "Reach" (by decide)
  have hlow : "Reach".map Char.toLower = "reach" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.17c: Multiple instances of reach on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem reach_not_cumulative : SimpleKeyword.reach.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.17a: Layer-3 text-changing effects leave `Keyword.reach`
unchanged. -/
theorem applyTextChanges_reach (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.reach = Keyword.reach :=
  applyTextChanges_simple .reach tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.17a: `KeywordAbility.ofSimpleName?` parses `"reach"` to `some Keyword.reach`. -/
theorem ofSimpleName?_reach : KeywordAbility.ofSimpleName? "reach" = some Keyword.reach := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "reach".trimAscii.copy = "reach" :=
    trimAscii_copy_eq_self_of_no_ws "reach" (by decide)
  have hlow : "reach".map Char.toLower = "reach" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.reach_ofName?]
  rfl

/-- CR 702.17a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Reach"` to
`some Keyword.reach`. -/
theorem ofSimpleName?_reach_title :
    KeywordAbility.ofSimpleName? "Reach" = some Keyword.reach := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Reach".trimAscii.copy = "Reach" :=
    trimAscii_copy_eq_self_of_no_ws "Reach" (by decide)
  have hlow : "Reach".map Char.toLower = "reach" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.reach_ofName?]
  rfl

/-- CR 702.17a: `Keyword.reach` matches the simple keyword tag `.simple sk` if and only if
`sk = .reach`. -/
theorem matchesTag_reach_simple_iff (sk : SimpleKeyword) :
    Keyword.reach.matchesTag (.simple sk) = true ↔ sk = .reach :=
  matchesTag_simple_simple_iff .reach sk

/-- CR 702.17a: `Keyword.reach` never matches any parameterized keyword tag. -/
theorem matchesTag_reach_param (pt : ParamKeywordTag) :
    Keyword.reach.matchesTag (.param pt) = false :=
  matchesTag_simple_param .reach (by decide) pt

/-- CR 702.17a: Reach is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_reach_empty :
    KeywordAbility.expand Keyword.reach = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.17a: Layer-3 text-changing effects neither add nor remove reach
from any keyword array. -/
theorem hasReach_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasReach (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasReach ks :=
  hasSimple_applyTextChanges .reach tcs ks

/-- CR 612.2 / 613.1c / 702.17a: Layer-3 text-changing effects preserve the exact number of
reach instances in any keyword array. -/
theorem countSimple_applyTextChanges_reach (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .reach =
      KeywordAbility.countSimple ks .reach :=
  countSimple_applyTextChanges .reach tcs ks

/-! ### 2. CR 702.17c — Redundancy & Deduplication of Multiple Reach Instances -/

/-- CR 702.17c: Multiple instances of reach on the same creature are redundant. -/
theorem reach_not_cumulative : Keyword.reach.isCumulative = false := rfl

/-- `KeywordAbility.hasReach ks = true` if and only if `Keyword.reach ∈ ks`. -/
theorem hasReach_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasReach ks = true ↔ Keyword.reach ∈ ks :=
  hasSimple_iff_mem .reach ks

/-- `0 < KeywordAbility.countSimple ks .reach` if and only if `KeywordAbility.hasReach ks = true`. -/
theorem countSimple_reach_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .reach ↔ KeywordAbility.hasReach ks = true :=
  countSimple_pos_iff .reach ks

/-- CR 702.17c: Adding `Keyword.reach` to a keyword array that already has reach is a no-op. -/
theorem add_reach_of_hasReach {ks : Array KeywordAbility}
    (h : KeywordAbility.hasReach ks = true) :
    KeywordAbility.add ks Keyword.reach = ks :=
  add_simple_of_hasSimple .reach rfl h

/-- Adding `Keyword.reach` guarantees `hasReach = true`. -/
theorem add_reach_hasReach (ks : Array KeywordAbility) :
    KeywordAbility.hasReach (KeywordAbility.add ks Keyword.reach) = true :=
  add_simple_hasSimple .reach rfl ks

/-- Adding any keyword `k` yields `hasReach = true` iff `ks` already had reach or
`k = Keyword.reach`. -/
theorem add_hasReach_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasReach (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasReach ks = true ∨ k = Keyword.reach :=
  add_hasSimple_iff .reach ks k

/-- CR 702.17c: Merging two reach instances deduplicates to a single instance. -/
theorem merge_reach_dup :
    KeywordAbility.merge #[Keyword.reach] #[Keyword.reach] = #[Keyword.reach] :=
  merge_simple_dup .reach rfl

/-- CR 702.17c: Merging `#[Keyword.reach]` into an array that already has reach is a no-op. -/
theorem merge_reach_of_hasReach {ks : Array KeywordAbility}
    (h : KeywordAbility.hasReach ks = true) :
    KeywordAbility.merge ks #[Keyword.reach] = ks :=
  merge_simple_of_hasSimple .reach rfl h

/-- Merging two keyword arrays has reach iff either input array has reach. -/
theorem merge_hasReach_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasReach (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasReach a = true ∨ KeywordAbility.hasReach b = true :=
  merge_hasSimple_iff .reach a b

/-- CR 702.17c: Adding `Keyword.reach` to an array with at most one reach instance produces
exactly one reach instance (never two). -/
theorem countSimple_add_reach_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .reach ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.reach) .reach = 1 :=
  countSimple_add_simple_of_le_one .reach rfl hle

/-- CR 702.17c: Adding any keyword `k` to an array with at most one reach instance preserves
`countSimple ... .reach ≤ 1`. -/
theorem countSimple_add_reach_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .reach ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .reach ≤ 1 :=
  countSimple_add_le_one .reach rfl ks k hle

/-- CR 702.17c: Merging any keyword array `b` (even containing repeated reach entries) into an
array `a` with at most one reach instance never exceeds one reach instance. -/
theorem countSimple_merge_reach_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .reach ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .reach ≤ 1 :=
  countSimple_merge_le_one .reach rfl a b hle

/-- `KeywordAbility.mergeAll kss` has reach iff some input array in `kss` has reach. -/
theorem mergeAll_hasReach_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasReach (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasReach ks = true :=
  mergeAll_hasSimple_iff .reach kss

/-- CR 702.17c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.reach` instance, regardless of how many reach entries appear across `kss`. -/
theorem countSimple_mergeAll_reach_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .reach ≤ 1 :=
  countSimple_mergeAll_le_one .reach rfl kss

end KeywordAbility

namespace EventObject

/-- CR 702.17a / 113.7a: `EventObject.hasSimpleKeyword o .reach` agrees with
`KeywordAbility.hasReach` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_reach_eq_hasReach (o : EventObject) :
    o.hasSimpleKeyword .reach = KeywordAbility.hasReach o.keywords := rfl

/-- CR 702.17a / 113.7a: `EventObject.hasSimpleKeyword o .reach = true` if and only if
`Keyword.reach ∈ o.keywords`. -/
theorem hasSimpleKeyword_reach_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .reach = true ↔ Keyword.reach ∈ o.keywords :=
  KeywordAbility.hasReach_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Reach Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.17a: Canonical Oracle name of `CounterKind.reach`. -/
theorem reach_oracleName : CounterKind.reach.oracleName = "reach" := rfl

/-- CR 122.1b / 702.17a: A reach counter grants `Keyword.reach`. -/
theorem reach_grantedKeyword? :
    CounterKind.reach.grantedKeyword? = some Keyword.reach := rfl

/-- CR 122.1b: Only `CounterKind.reach` grants `Keyword.reach` among all counter kinds. -/
theorem grantedKeyword?_eq_reach_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.reach ↔ k = .reach := by
  cases k <;> simp [grantedKeyword?, Keyword.reach]

/-- CR 122.1b: `(.reach, Keyword.reach)` is present in `CounterKind.keywordCounters`. -/
theorem reach_mem_keywordCounters :
    (CounterKind.reach, Keyword.reach) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?, Keyword.reach]

end CounterKind

namespace Game

/-- CR 122.1b / 702.17a: `keywordCounterAbilities o` grants `Keyword.reach` if and only if
`o` has at least one reach counter. -/
theorem keywordCounterAbilities_hasReach_iff (o : GameObject) :
    KeywordAbility.hasReach (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .reach :=
  keywordCounterAbilities_hasSimple_iff .reach .reach rfl
    CounterKind.grantedKeyword?_eq_reach_iff CounterKind.reach_mem_keywordCounters o

/-- CR 122.1b / 702.17c: Regardless of how many reach counters are on `o`,
`keywordCounterAbilities o` contains `1` reach instance when `o` has at least one reach
counter and `0` otherwise. -/
theorem keywordCounterAbilities_reach_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .reach =
      if 0 < o.status.counterCount .reach then 1 else 0 :=
  keywordCounterAbilities_countSimple_of_counter .reach .reach rfl
    CounterKind.grantedKeyword?_eq_reach_iff CounterKind.reach_mem_keywordCounters o

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.17a: Reach functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_reach (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.reach = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.17a: Any multiplicity of `Keyword.reach` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_reach_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.reach) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .reach) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.reach`. -/
theorem resolveProtectionKeywords_hasReach (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasReach (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasReach ks :=
  resolveProtectionKeywords_hasSimple .reach src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.reach`. -/
theorem resolveProtectionKeywords_countSimple_reach (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .reach =
      KeywordAbility.countSimple ks .reach :=
  resolveProtectionKeywords_countSimple .reach src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.17a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded reach status. -/
theorem baseKeywordsWithCounters_lki_hasReach (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasReach (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasReach o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .reach g o hlki

/-- CR 708.2a / 122.1b / 702.17a: A face-down masked non-LKI object has no printed reach in
`baseKeywordsWithCounters`; it has reach there iff it has a reach counter. -/
theorem baseKeywordsWithCounters_faceDown_hasReach_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasReach (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .reach :=
  baseKeywordsWithCounters_faceDown_hasSimple_of_counter .reach .reach rfl
    CounterKind.grantedKeyword?_eq_reach_iff CounterKind.reach_mem_keywordCounters g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.17a: A face-up non-LKI object has reach in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has reach or it has a
reach counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasReach_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasReach (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasReach (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .reach :=
  baseKeywordsWithCounters_faceUp_hasSimple_of_counter .reach .reach rfl
    CounterKind.grantedKeyword?_eq_reach_iff CounterKind.reach_mem_keywordCounters g o hlki hfd

/-- CR 113.7a / 702.17a: On an LKI snapshot, `Game.hasReach` evaluates directly to
`KeywordAbility.hasReach o.printed.keywords`. -/
theorem hasReach_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasReach o = KeywordAbility.hasReach o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .reach g o hlki

/-- CR 613.1f / 702.17a: `"loses all abilities"` (`AbilityRemoval.all`) removes reach. -/
theorem applyLayer6Removal_all_hasReach (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasReach (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .reach trackKw isOnBf st

/-- CR 613.1f / 702.17a: `"loses indestructible"` leaves reach untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasReach (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasReach (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasReach st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .reach (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.17a: `"loses [keywords]"` removes reach when `Keyword.reach ∈ ks`. -/
theorem applyLayer6Removal_loseReach_hasReach (isOnBf : Bool) (ks : Array KeywordAbility)
    (st : Layer6State) (hmem : Keyword.reach ∈ ks) :
    KeywordAbility.hasReach (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .reach isOnBf ks st hmem

/-- CR 613.1f / 702.17a: `"loses [keywords]"` leaves reach untouched when
`Keyword.reach ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_reach (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.reach ∉ ks) :
    KeywordAbility.hasReach (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasReach st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .reach trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.17c: Layer-6 ability removals never increase the count of reach instances. -/
theorem applyLayer6Removal_countSimple_reach_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .reach ≤
      KeywordAbility.countSimple st.kw .reach :=
  applyLayer6Removal_countSimple_le .reach trackKw isOnBf rem st

/-- CR 613.1f / 702.17a: Any Layer-6 entry whose `addKw` contains reach grants reach to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasReach_of_addReach (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasReach e.addKw = true) :
    KeywordAbility.hasReach (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .reach mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.17c: Applying any Layer-6 entry preserves the single-instance reach bound
`countSimple ... .reach ≤ 1`. -/
theorem applyLayer6Entry_countSimple_reach_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .reach ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .reach ≤
      1 :=
  applyLayer6Entry_countSimple_le_one .reach rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.17a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasReach`. -/
theorem evalLayer6Fast_hasReach_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasReach (g.evalLayer6Fast o).kw =
      KeywordAbility.hasReach (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasReach (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed reach. -/
theorem mkLayer6InitState_masked_hasReach (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasReach
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .reach mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.17c: `mkLayer6InitState` produces at most as many reach instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_reach_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .reach ≤
      KeywordAbility.countSimple bc.keywords .reach :=
  mkLayer6InitState_countSimple_le .reach mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.17c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of reach instances. -/
theorem finalizeLayer6State_countSimple_reach_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw .reach ≤
      KeywordAbility.countSimple st.kw .reach :=
  finalizeLayer6State_countSimple_le .reach g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.17c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .reach ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_reach_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .reach ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .reach ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .reach rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.17c: `runLayer6Entries` preserves `countSimple ... .reach ≤ 1` whenever
`initState` has at most one reach instance and `finalize` does not increase reach count. -/
theorem runLayer6Entries_countSimple_reach_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .reach ≤
      KeywordAbility.countSimple s.kw .reach)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .reach ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .reach ≤ 1 :=
  runLayer6Entries_countSimple_le_one .reach rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.17c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one reach
instance on any object whose base card (or LKI snapshot) has at most one printed reach
instance (`hle`), regardless of reach counters, Auras, Equipment, static abilities, or
continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_reach_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .reach ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .reach ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .reach rfl g needStaticsTs mode fuel o hle

/-- CR 702.17c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.reach`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed reach instance
(`hle`). -/
theorem evalLayer6Fast_reach_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .reach ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .reach ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .reach rfl g o hle

/-- CR 702.17c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.reach` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed reach instance (`hle`). -/
theorem evalLayer6_reach_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .reach ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .reach ≤ 1 :=
  evalLayer6_countSimple_le_one .reach rfl g o hle

/-- CR 702.17c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.reach`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed reach instance
(`hle`). -/
theorem currentKeywords_reach_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .reach ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .reach ≤ 1 :=
  currentKeywords_countSimple_le_one .reach rfl g o hle

/-- CR 702.17c / 613.1f: Exact reach-instance count in `Game.currentKeywords g o` (`1` if
`g.hasReach o = true` and `0` if `g.hasReach o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed reach instance (`hle`). -/
theorem currentKeywords_reach_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .reach ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .reach =
      if g.hasReach o then 1 else 0 :=
  currentKeywords_countSimple .reach rfl g o hle

/-! ### 5. CR 702.17a–b, CR 702.9a–b, CR 506.3 & CR 509.1b — Combat Blocking & Non-Flying Distinction (`Game.canBlock`) -/

/-- CR 702.17b / 702.9b: Any blocker with reach satisfies the CR 702.9b / 702.17b flying evasion
conjunct in `Game.canBlock`, regardless of whether `attacker` or `blocker` has flying. (Other
`Game.canBlock` checks — such as battlefield presence, defending-team control, untapped/unblocked
status, card-specific `creaturesWithoutFlyingCantBlock`, and other blocking restrictions/evasions —
still apply.) -/
theorem canBlock_reach_satisfies_flying_clause (g : Game) (blocker attacker : GameObject)
    (hreach : g.hasReach blocker = true) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hreach]

/-- CR 702.17b / 702.9b: A non-flying blocker with reach satisfies the flying evasion conjunct in
`Game.canBlock` against an attacking creature with flying. (Other `Game.canBlock` checks — such as
`creaturesWithoutFlyingCantBlock` and other blocking restrictions/evasions — still apply.) -/
theorem canBlock_reach_without_flying_satisfies_flying_clause (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false)
    (hreach : g.hasReach blocker = true) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hatk, hblkFly, hreach]

/-- CR 702.17b / 702.9b (exact characterization of reach's contribution): When `attacker` has
flying and `blocker` does not have flying, the CR 702.9b / 702.17b flying evasion conjunct in
`Game.canBlock` holds if and only if `blocker` has reach. (Other `Game.canBlock` checks —
including `creaturesWithoutFlyingCantBlock` and other blocking restrictions/evasions — still
apply.) -/
theorem canBlock_reach_clause_iff_of_flying_attacker_non_flying_blocker (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true ↔
      g.hasReach blocker = true := by
  simp [hatk, hblkFly]

/-- CR 702.17b / 702.9b / 509.1b: An attacking creature with flying can't be blocked by a creature
with neither flying nor reach. -/
theorem canBlock_false_of_flying_attacker_without_reach_and_flying (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false)
    (hblkReach : g.hasReach blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hblkFly, hblkReach]

/-- CR 702.17b / 702.9b / 509.1b (necessity): Every legal non-flying blocker of an attacking
creature with flying under `Game.canBlock` must have reach. -/
theorem canBlock_non_flying_blocker_of_flying_requires_reach (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false) :
    g.hasReach blocker = true := by
  cases hreach : g.hasReach blocker with
  | true => rfl
  | false =>
    exact absurd
      ((canBlock_false_of_flying_attacker_without_reach_and_flying g blocker attacker hatk hblkFly
        hreach) ▸ h)
      Bool.noConfusion

/-- CR 506.3 / 509.1b / 702.17b / 702.9b: Every legal non-flying blocker of an attacking creature
with flying under `Game.canBlock` is a creature (CR 506.3) with reach
(CR 702.17b / 702.9b / 509.1b). (Other `Game.canBlock` checks — such as battlefield presence,
defending-team control, untapped/unblocked status, card-specific `creaturesWithoutFlyingCantBlock`,
and other blocking restrictions/evasions — still apply.) -/
theorem canBlock_non_flying_blocker_of_flying_requires_creature_and_reach (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false) :
    g.isCreature blocker = true ∧ g.hasReach blocker = true := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  exact ⟨hcr,
    canBlock_non_flying_blocker_of_flying_requires_reach g blocker attacker h hatk hblkFly⟩

/-- CR 702.17a–b / 702.9b (reach is a static ability, not an evasion ability): When `attacker`
does not have flying, the CR 702.9b / 702.17b flying/reach conjunct in `Game.canBlock` holds
vacuously regardless of whether `attacker` or `blocker` has reach. (Other `Game.canBlock` checks —
such as other evasion abilities and card-specific static blocking restrictions — still apply.) -/
theorem canBlock_reach_clause_of_no_attacker_flying (g : Game) (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = false) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hatk]

/-- CR 702.17a / 702.9a / 509.1b (reach does not grant flying): Under an active
`"creatures without flying can't block"` restriction (`g.creaturesWithoutFlyingCantBlock = true`),
a blocker without flying cannot block (`g.canBlock blocker attacker = false`), even if it has
reach (`g.hasReach blocker` is unconstrained). -/
theorem canBlock_false_of_creaturesWithoutFlyingCantBlock_without_flying (g : Game)
    (blocker attacker : GameObject)
    (hrule : g.creaturesWithoutFlyingCantBlock = true)
    (hblkFly : g.hasFlying blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hrule, hblkFly]

/-- CR 702.17a / 702.9a / 509.1b (reach is distinct from flying): A blocker without flying
satisfies the `"creatures with flying can't ... block"` restriction conjunct in `Game.canBlock`
even if it has reach (`g.hasReach blocker` is unconstrained). (Other `Game.canBlock` checks —
such as other blocking restrictions and evasions — still apply.) -/
theorem canBlock_leftoverFlyingRestriction_clause_of_no_flying_blocker (g : Game)
    (blocker attacker : GameObject)
    (hblkFly : g.hasFlying blocker = false) :
    (!(g.hasFlying blocker &&
      match g.controllerOf attacker with
      | some p => g.leftoverFlyingRestriction p
      | none => false)) = true := by
  simp [hblkFly]

end Game
end Mtg.Engine
