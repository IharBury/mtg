import Mtg.Engine.Game.Layers.Layer56
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.61 Split Second AST, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesSplitSecondLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.61 (Split second)** (`Game/Layers/Layer56.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.61a** (AST, canonical name, `SimpleKeyword.ofName?`, `KeywordAbility.ofSimpleName?`,
  tag matching, empty `KeywordAbility.expand`, zero expanded triggers, Layer-3 text-change
  invariance, and `EventObject.hasSimpleKeyword ... .splitSecond` LKI consistency)
- **CR 702.61c** (redundancy of multiple instances, `countSimple ... .splitSecond ≤ 1`, and
  `currentKeywords_splitSecond_count_le_one` / `currentKeywords_splitSecond_count`)
- **CR 122.1b** (absence of split second keyword counters)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a** (zone-scope characterization in
  `keywordFunctionsInZone`, `resolveProtectionKeywords`, `baseKeywordsWithCounters`,
  `hasSplitSecond_lkiSnapshot`, `mkLayer6InitState`, `applyLayer6Removal` / `applyLayer6Entry` /
  `finalizeLayer6State` / `evalLayer6Aux`, and `evalLayer6Fast` vs. `evalLayer6` agreement).

Re-exported by `Mtg.Engine.Proofs.RulesSplitSecond`, which adds stack-only `splitSecondOnStack`,
casting/non-mana-activation blocking, and CR 702.61b exception theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.splitSecond` -/

/-! ### 1. CR 702.61a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.61a: Canonical Oracle text name of `SimpleKeyword.splitSecond`. -/
theorem splitSecond_oracleName : SimpleKeyword.splitSecond.oracleName = "split second" := rfl

/-- CR 702.61a: `SimpleKeyword.splitSecond` belongs to `SimpleKeyword.all`. -/
theorem splitSecond_mem_all : SimpleKeyword.splitSecond ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all .splitSecond

/-- CR 702.61a: `SimpleKeyword.ofName?` parses `"split second"` to `some .splitSecond`. -/
theorem splitSecond_ofName? : SimpleKeyword.ofName? "split second" = some .splitSecond := by
  unfold SimpleKeyword.ofName?
  have htr : "split second".trimAscii.copy = "split second" :=
    trimAscii_copy_eq_self_of_ends_non_ws "split second" (by decide) (by decide)
  have hlow : "split second".map Char.toLower = "split second" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.61a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Split second"` to
`some .splitSecond`. -/
theorem splitSecond_ofName?_title :
    SimpleKeyword.ofName? "Split second" = some .splitSecond := by
  unfold SimpleKeyword.ofName?
  have htr : "Split second".trimAscii.copy = "Split second" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Split second" (by decide) (by decide)
  have hlow : "Split second".map Char.toLower = "split second" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.61c: Multiple instances of split second on the same spell are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem splitSecond_not_cumulative : SimpleKeyword.splitSecond.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.61a: Layer-3 text-changing effects leave `Keyword.splitSecond`
unchanged. -/
theorem applyTextChanges_splitSecond (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.splitSecond = Keyword.splitSecond :=
  applyTextChanges_simple .splitSecond tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.61a: `KeywordAbility.ofSimpleName?` parses `"split second"` to
`some Keyword.splitSecond`. -/
theorem ofSimpleName?_splitSecond :
    KeywordAbility.ofSimpleName? "split second" = some Keyword.splitSecond := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "split second".trimAscii.copy = "split second" :=
    trimAscii_copy_eq_self_of_ends_non_ws "split second" (by decide) (by decide)
  have hlow : "split second".map Char.toLower = "split second" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.splitSecond_ofName?]
  rfl

/-- CR 702.61a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Split second"`
to `some Keyword.splitSecond`. -/
theorem ofSimpleName?_splitSecond_title :
    KeywordAbility.ofSimpleName? "Split second" = some Keyword.splitSecond := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Split second".trimAscii.copy = "Split second" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Split second" (by decide) (by decide)
  have hlow : "Split second".map Char.toLower = "split second" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.splitSecond_ofName?]
  rfl

/-- CR 702.61a: `Keyword.splitSecond` matches the simple keyword tag `.simple sk` if and only
if `sk = .splitSecond`. -/
theorem matchesTag_splitSecond_simple_iff (sk : SimpleKeyword) :
    Keyword.splitSecond.matchesTag (.simple sk) = true ↔ sk = .splitSecond :=
  matchesTag_simple_simple_iff .splitSecond sk

/-- CR 702.61a: `Keyword.splitSecond` never matches any parameterized keyword tag. -/
theorem matchesTag_splitSecond_param (pt : ParamKeywordTag) :
    Keyword.splitSecond.matchesTag (.param pt) = false :=
  matchesTag_simple_param .splitSecond (by decide) pt

/-- CR 702.61a: Split second is a direct static ability with an empty `KeywordAbility.expand`
(no expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_splitSecond_empty :
    KeywordAbility.expand Keyword.splitSecond = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.61a: Layer-3 text-changing effects neither add nor remove split
second from any keyword array. -/
theorem hasSplitSecond_applyTextChanges (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasSplitSecond ks :=
  hasSimple_applyTextChanges .splitSecond tcs ks

/-- CR 612.2 / 613.1c / 702.61a: Layer-3 text-changing effects preserve the exact number of
split second instances in any keyword array. -/
theorem countSimple_applyTextChanges_splitSecond (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .splitSecond =
      KeywordAbility.countSimple ks .splitSecond :=
  countSimple_applyTextChanges .splitSecond tcs ks

/-! ### 2. CR 702.61c — Redundancy & Deduplication of Multiple Split Second Instances -/

/-- CR 702.61c: Multiple instances of split second on the same spell are redundant. -/
theorem splitSecond_not_cumulative : Keyword.splitSecond.isCumulative = false := rfl

/-- `KeywordAbility.hasSplitSecond ks = true` if and only if `Keyword.splitSecond ∈ ks`. -/
theorem hasSplitSecond_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond ks = true ↔ Keyword.splitSecond ∈ ks :=
  hasSimple_iff_mem .splitSecond ks

/-- `0 < KeywordAbility.countSimple ks .splitSecond` if and only if
`KeywordAbility.hasSplitSecond ks = true`. -/
theorem countSimple_splitSecond_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .splitSecond ↔ KeywordAbility.hasSplitSecond ks = true :=
  countSimple_pos_iff .splitSecond ks

/-- CR 702.61c: Adding `Keyword.splitSecond` to a keyword array that already has split second
is a no-op. -/
theorem add_splitSecond_of_hasSplitSecond {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSplitSecond ks = true) :
    KeywordAbility.add ks Keyword.splitSecond = ks :=
  add_simple_of_hasSimple .splitSecond rfl h

/-- Adding `Keyword.splitSecond` guarantees `hasSplitSecond = true`. -/
theorem add_splitSecond_hasSplitSecond (ks : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond (KeywordAbility.add ks Keyword.splitSecond) = true :=
  add_simple_hasSimple .splitSecond rfl ks

/-- Adding any keyword `k` yields `hasSplitSecond = true` iff `ks` already had split second or
`k = Keyword.splitSecond`. -/
theorem add_hasSplitSecond_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasSplitSecond (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasSplitSecond ks = true ∨ k = Keyword.splitSecond :=
  add_hasSimple_iff .splitSecond ks k

/-- CR 702.61c: Merging two split second instances deduplicates to a single instance. -/
theorem merge_splitSecond_dup :
    KeywordAbility.merge #[Keyword.splitSecond] #[Keyword.splitSecond] =
      #[Keyword.splitSecond] :=
  merge_simple_dup .splitSecond rfl

/-- CR 702.61c: Merging `#[Keyword.splitSecond]` into an array that already has split second is
a no-op. -/
theorem merge_splitSecond_of_hasSplitSecond {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSplitSecond ks = true) :
    KeywordAbility.merge ks #[Keyword.splitSecond] = ks :=
  merge_simple_of_hasSimple .splitSecond rfl h

/-- Merging two keyword arrays has split second iff either input array has split second. -/
theorem merge_hasSplitSecond_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasSplitSecond (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasSplitSecond a = true ∨ KeywordAbility.hasSplitSecond b = true :=
  merge_hasSimple_iff .splitSecond a b

/-- CR 702.61c: Adding `Keyword.splitSecond` to an array with at most one split second instance
produces exactly one split second instance (never two). -/
theorem countSimple_add_splitSecond_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .splitSecond ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.splitSecond) .splitSecond = 1 :=
  countSimple_add_simple_of_le_one .splitSecond rfl hle

/-- CR 702.61c: Adding any keyword `k` to an array with at most one split second instance
preserves `countSimple ... .splitSecond ≤ 1`. -/
theorem countSimple_add_splitSecond_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .splitSecond ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .splitSecond ≤ 1 :=
  countSimple_add_le_one .splitSecond rfl ks k hle

/-- CR 702.61c: Merging any keyword array `b` (even containing repeated split second entries)
into an array `a` with at most one split second instance never exceeds one split second
instance. -/
theorem countSimple_merge_splitSecond_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .splitSecond ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .splitSecond ≤ 1 :=
  countSimple_merge_le_one .splitSecond rfl a b hle

/-- `KeywordAbility.mergeAll kss` has split second iff some input array in `kss` has split
second. -/
theorem mergeAll_hasSplitSecond_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasSplitSecond (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasSplitSecond ks = true :=
  mergeAll_hasSimple_iff .splitSecond kss

/-- CR 702.61c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.splitSecond` instance, regardless of how many split second entries appear across
`kss`. -/
theorem countSimple_mergeAll_splitSecond_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .splitSecond ≤ 1 :=
  countSimple_mergeAll_le_one .splitSecond rfl kss

end KeywordAbility

namespace EventObject

/-- CR 702.61a / 113.7a: `EventObject.hasSimpleKeyword o .splitSecond` agrees with
`KeywordAbility.hasSplitSecond` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_splitSecond_eq_hasSplitSecond (o : EventObject) :
    o.hasSimpleKeyword .splitSecond = KeywordAbility.hasSplitSecond o.keywords := rfl

/-- CR 702.61a / 113.7a: `EventObject.hasSimpleKeyword o .splitSecond = true` if and only if
`Keyword.splitSecond ∈ o.keywords`. -/
theorem hasSimpleKeyword_splitSecond_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .splitSecond = true ↔ Keyword.splitSecond ∈ o.keywords :=
  KeywordAbility.hasSplitSecond_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — No Split Second Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.splitSecond`. -/
theorem grantedKeyword?_ne_splitSecond (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.splitSecond :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.splitSecond rfl

end CounterKind

namespace Game

/-- CR 122.1b / 702.61a: Keyword counters on `o` never grant `Keyword.splitSecond`. -/
theorem keywordCounterAbilities_hasSplitSecond_false (o : GameObject) :
    KeywordAbility.hasSplitSecond (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false .splitSecond
    CounterKind.grantedKeyword?_ne_splitSecond o

/-- CR 122.1b / 702.61c: `keywordCounterAbilities o` always contains zero `Keyword.splitSecond`
instances. -/
theorem keywordCounterAbilities_splitSecond_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .splitSecond = 0 :=
  keywordCounterAbilities_countSimple_zero .splitSecond
    CounterKind.grantedKeyword?_ne_splitSecond o

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.61a / 702.178b: Among non-battlefield zones, `keywordFunctionsInZone`
enables `Keyword.splitSecond` strictly on the stack (`zk = .stack`), while returning `true` for
`.battlefield` as the general battlefield-zone default. Runtime Split Second enforcement in
`Game.splitSecondOnStack` restricts the lock strictly to spells on `g.stack` per CR 702.61a. -/
theorem keywordFunctionsInZone_splitSecond_iff (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.splitSecond = true ↔
      zk = .battlefield ∨ zk = .stack := by
  cases zk <;> decide

/-- CR 113.6 / 702.61a / 702.178b: `Keyword.splitSecond` functions on the stack in
`keywordFunctionsInZone`. -/
theorem keywordFunctionsInZone_splitSecond_stack :
    keywordFunctionsInZone .stack Keyword.splitSecond = true := rfl

/-- CR 113.6 / 702.61a / 702.178b: `Keyword.splitSecond` does not function in non-stack
off-battlefield zones (`hand`, `graveyard`, `library`, `exile`, `command`, `ante`, `outside`). -/
theorem keywordFunctionsInZone_splitSecond_offStack_offBattlefield (zk : ZoneKind)
    (hbf : zk ≠ .battlefield) (hst : zk ≠ .stack) :
    keywordFunctionsInZone zk Keyword.splitSecond = false := by
  cases zk with
  | battlefield => exact absurd rfl hbf
  | stack => exact absurd rfl hst
  | hand | graveyard | library | exile | command | ante | outside => rfl

/-- CR 702.61a: Any multiplicity of `Keyword.splitSecond` expands to zero triggered abilities
in `expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_splitSecond_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.splitSecond) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .splitSecond) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.splitSecond`. -/
theorem resolveProtectionKeywords_hasSplitSecond (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasSplitSecond (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasSplitSecond ks :=
  resolveProtectionKeywords_hasSimple .splitSecond src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.splitSecond`. -/
theorem resolveProtectionKeywords_countSimple_splitSecond (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
        .splitSecond =
      KeywordAbility.countSimple ks .splitSecond :=
  resolveProtectionKeywords_countSimple .splitSecond src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.61a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded split second status. -/
theorem baseKeywordsWithCounters_lki_hasSplitSecond (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasSplitSecond (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasSplitSecond o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .splitSecond g o hlki

/-- CR 708.2a / 122.1b / 702.61a: A face-down masked non-LKI object has no split second in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants split
second). -/
theorem baseKeywordsWithCounters_faceDown_hasSplitSecond (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasSplitSecond (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false .splitSecond
    CounterKind.grantedKeyword?_ne_splitSecond g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.61a: A face-up non-LKI object has split second in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has split second
(regardless of Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasSplitSecond (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasSplitSecond (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasSplitSecond (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter .splitSecond
    CounterKind.grantedKeyword?_ne_splitSecond g o hlki hfd

/-- CR 113.7a / 702.61a: On an LKI snapshot, `Game.hasSplitSecond` evaluates directly to
`KeywordAbility.hasSplitSecond o.printed.keywords`. -/
theorem hasSplitSecond_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasSplitSecond o = KeywordAbility.hasSplitSecond o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .splitSecond g o hlki

/-- CR 613.1f / 702.61a: `"loses all abilities"` (`AbilityRemoval.all`) removes split
second. -/
theorem applyLayer6Removal_all_hasSplitSecond (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasSplitSecond (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .splitSecond trackKw isOnBf st

/-- CR 613.1f / 702.61a: `"loses indestructible"` leaves split second untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasSplitSecond (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasSplitSecond (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasSplitSecond st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .splitSecond (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.61a: `"loses [keywords]"` removes split second when
`Keyword.splitSecond ∈ ks`. -/
theorem applyLayer6Removal_loseSplitSecond_hasSplitSecond (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.splitSecond ∈ ks) :
    KeywordAbility.hasSplitSecond
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .splitSecond isOnBf ks st hmem

/-- CR 613.1f / 702.61a: `"loses [keywords]"` leaves split second untouched when
`Keyword.splitSecond ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_splitSecond (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.splitSecond ∉ ks) :
    KeywordAbility.hasSplitSecond
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasSplitSecond st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .splitSecond trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.61c: Layer-6 ability removals never increase the count of split second
instances. -/
theorem applyLayer6Removal_countSimple_splitSecond_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .splitSecond ≤
      KeywordAbility.countSimple st.kw .splitSecond :=
  applyLayer6Removal_countSimple_le .splitSecond trackKw isOnBf rem st

/-- CR 613.1f / 702.61a: Any Layer-6 entry whose `addKw` contains split second grants split
second to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasSplitSecond_of_addSplitSecond (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasSplitSecond e.addKw = true) :
    KeywordAbility.hasSplitSecond (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .splitSecond mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.61c: Applying any Layer-6 entry preserves the single-instance split second
bound `countSimple ... .splitSecond ≤ 1`. -/
theorem applyLayer6Entry_countSimple_splitSecond_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .splitSecond ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw
        .splitSecond ≤ 1 :=
  applyLayer6Entry_countSimple_le_one .splitSecond rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.61a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasSplitSecond`. -/
theorem evalLayer6Fast_hasSplitSecond_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasSplitSecond (g.evalLayer6Fast o).kw =
      KeywordAbility.hasSplitSecond (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasSplitSecond (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed split second. -/
theorem mkLayer6InitState_masked_hasSplitSecond (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasSplitSecond
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .splitSecond mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.61c: `mkLayer6InitState` produces at most as many split second instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_splitSecond_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .splitSecond ≤
      KeywordAbility.countSimple bc.keywords .splitSecond :=
  mkLayer6InitState_countSimple_le .splitSecond mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 613.1f / 702.61c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of split second instances. -/
theorem finalizeLayer6State_countSimple_splitSecond_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      .splitSecond ≤
      KeywordAbility.countSimple st.kw .splitSecond :=
  finalizeLayer6State_countSimple_le .splitSecond g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.61c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .splitSecond ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_splitSecond_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .splitSecond ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .splitSecond ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .splitSecond rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.61c: `runLayer6Entries` preserves `countSimple ... .splitSecond ≤ 1`
whenever `initState` has at most one split second instance and `finalize` does not increase
split second count. -/
theorem runLayer6Entries_countSimple_splitSecond_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .splitSecond ≤
      KeywordAbility.countSimple s.kw .splitSecond)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .splitSecond ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .splitSecond ≤ 1 :=
  runLayer6Entries_countSimple_le_one .splitSecond rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.61c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one split
second instance on any object whose base card (or LKI snapshot) has at most one printed split
second instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous
effects in `g`. -/
theorem evalLayer6Aux_countSimple_splitSecond_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .splitSecond ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .splitSecond ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .splitSecond rfl g needStaticsTs mode fuel o hle

/-- CR 702.61c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.splitSecond`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed split second
instance (`hle`). -/
theorem evalLayer6Fast_splitSecond_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .splitSecond ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .splitSecond ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .splitSecond rfl g o hle

/-- CR 702.61c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.splitSecond`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed split second
instance (`hle`). -/
theorem evalLayer6_splitSecond_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .splitSecond ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .splitSecond ≤ 1 :=
  evalLayer6_countSimple_le_one .splitSecond rfl g o hle

/-- CR 702.61c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.splitSecond`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed split second
instance (`hle`). -/
theorem currentKeywords_splitSecond_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .splitSecond ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .splitSecond ≤ 1 :=
  currentKeywords_countSimple_le_one .splitSecond rfl g o hle

/-- CR 702.61c / 613.1f: Exact split second instance count in `Game.currentKeywords g o` (`1`
if `g.hasSplitSecond o = true` and `0` if `g.hasSplitSecond o = false`) whenever `o`'s base
card (or LKI snapshot) has at most one printed split second instance (`hle`). -/
theorem currentKeywords_splitSecond_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .splitSecond ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .splitSecond =
      if g.hasSplitSecond o then 1 else 0 :=
  currentKeywords_countSimple .splitSecond rfl g o hle

end Game
end Mtg.Engine
