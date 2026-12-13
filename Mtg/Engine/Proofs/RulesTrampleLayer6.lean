import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.19 Trample AST, Counter, Layer-6 & Snapshot Proofs (`Mtg.Engine.Proofs.RulesTrampleLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.19 (Trample)** (`Game/Layers/Snapshot.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.19a** (AST, canonical name, `SimpleKeyword.ofName?`, `KeywordAbility.ofSimpleName?`,
  tag matching, empty `KeywordAbility.expand`, zero expanded triggers, Layer-3 text-change
  invariance, and LKI `EventObject.hasTrample` / `EventObject.hasSimpleKeyword` consistency)
- **CR 702.19g** (redundancy of multiple instances, `countSimple ... .trample ≤ 1`, and
  `currentKeywords_trample_count_le_one` / `currentKeywords_trample_count`)
- **CR 122.1b** (trample keyword counters and single-instance deduplication)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a** (battlefield-only zone
  scope, `resolveProtectionKeywords`, `baseKeywordsWithCounters`, `hasTrample_lkiSnapshot`,
  `mkLayer6InitState`, `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6`, and `Game.snapshot` agreement on trample).

Re-exported by `Mtg.Engine.Proofs.RulesTrample`, which adds attacking-only combat-damage
assignment, lethal-damage accounting, and default trample assignment theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ObjectId`, String & Array Helpers for `Keyword.trample` -/

/-! ### 1. CR 702.19a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.19a: Canonical Oracle text name of `SimpleKeyword.trample`. -/
theorem trample_oracleName :
    SimpleKeyword.trample.oracleName = "trample" := rfl

/-- CR 702.19a: `SimpleKeyword.trample` belongs to `SimpleKeyword.all`. -/
theorem trample_mem_all : SimpleKeyword.trample ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.19a: `SimpleKeyword.ofName?` parses `"trample"` to `some .trample`. -/
theorem trample_ofName? :
    SimpleKeyword.ofName? "trample" = some .trample := by
  unfold SimpleKeyword.ofName?
  have htr : "trample".trimAscii.copy = "trample" :=
    trimAscii_copy_eq_self_of_no_ws "trample" (by decide)
  have hlow : "trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.19a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Trample"` to
`some .trample`. -/
theorem trample_ofName?_title :
    SimpleKeyword.ofName? "Trample" = some .trample := by
  unfold SimpleKeyword.ofName?
  have htr : "Trample".trimAscii.copy = "Trample" :=
    trimAscii_copy_eq_self_of_no_ws "Trample" (by decide)
  have hlow : "Trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.19g: Multiple instances of trample on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem trample_not_cumulative :
    SimpleKeyword.trample.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.19a: Layer-3 text-changing effects leave `Keyword.trample`
unchanged. -/
theorem applyTextChanges_trample (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.trample = Keyword.trample :=
  applyTextChanges_simple .trample tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.19a: `KeywordAbility.ofSimpleName?` parses `"trample"` to
`some Keyword.trample`. -/
theorem ofSimpleName?_trample :
    KeywordAbility.ofSimpleName? "trample" = some Keyword.trample := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "trample".trimAscii.copy = "trample" :=
    trimAscii_copy_eq_self_of_no_ws "trample" (by decide)
  have hlow : "trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.trample_ofName?]
  rfl

/-- CR 702.19a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Trample"` to
`some Keyword.trample`. -/
theorem ofSimpleName?_trample_title :
    KeywordAbility.ofSimpleName? "Trample" = some Keyword.trample := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Trample".trimAscii.copy = "Trample" :=
    trimAscii_copy_eq_self_of_no_ws "Trample" (by decide)
  have hlow : "Trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.trample_ofName?]
  rfl

/-- CR 702.19a: `Keyword.trample` matches the simple keyword tag `.simple sk` if and only if
`sk = .trample`. -/
theorem matchesTag_trample_simple_iff (sk : SimpleKeyword) :
    Keyword.trample.matchesTag (.simple sk) = true ↔ sk = .trample :=
  matchesTag_simple_simple_iff .trample sk

/-- CR 702.19a: `Keyword.trample` never matches any parameterized keyword tag. -/
theorem matchesTag_trample_param (pt : ParamKeywordTag) :
    Keyword.trample.matchesTag (.param pt) = false :=
  matchesTag_simple_param .trample (by decide) pt

/-- CR 702.19a: Trample is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_trample_empty :
    KeywordAbility.expand Keyword.trample = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.19a: Layer-3 text-changing effects neither add nor remove trample
from any keyword array. -/
theorem hasTrample_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasTrample (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasTrample ks :=
  hasSimple_applyTextChanges .trample tcs ks

/-- CR 612.2 / 613.1c / 702.19a: Layer-3 text-changing effects preserve the exact number of
trample instances in any keyword array. -/
theorem countSimple_applyTextChanges_trample (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .trample =
      KeywordAbility.countSimple ks .trample :=
  countSimple_applyTextChanges .trample tcs ks

/-! ### 2. CR 702.19g — Redundancy & Deduplication of Multiple Trample Instances -/

/-- CR 702.19g: Multiple instances of trample on the same creature are redundant. -/
theorem trample_not_cumulative : Keyword.trample.isCumulative = false := rfl

/-- `KeywordAbility.hasTrample ks = true` if and only if `Keyword.trample ∈ ks`. -/
theorem hasTrample_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasTrample ks = true ↔ Keyword.trample ∈ ks :=
  hasSimple_iff_mem .trample ks

/-- `0 < KeywordAbility.countSimple ks .trample` if and only if
`KeywordAbility.hasTrample ks = true`. -/
theorem countSimple_trample_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .trample ↔
      KeywordAbility.hasTrample ks = true :=
  countSimple_pos_iff .trample ks

/-- CR 702.19g: Adding `Keyword.trample` to a keyword array that already has trample is a
no-op. -/
theorem add_trample_of_hasTrample {ks : Array KeywordAbility}
    (h : KeywordAbility.hasTrample ks = true) :
    KeywordAbility.add ks Keyword.trample = ks :=
  add_simple_of_hasSimple .trample rfl h

/-- Adding `Keyword.trample` guarantees `hasTrample = true`. -/
theorem add_trample_hasTrample (ks : Array KeywordAbility) :
    KeywordAbility.hasTrample (KeywordAbility.add ks Keyword.trample) = true :=
  add_simple_hasSimple .trample rfl ks

/-- Adding any keyword `k` yields `hasTrample = true` iff `ks` already had trample or
`k = Keyword.trample`. -/
theorem add_hasTrample_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasTrample (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasTrample ks = true ∨ k = Keyword.trample :=
  add_hasSimple_iff .trample ks k

/-- CR 702.19g: Merging two trample instances deduplicates to a single instance. -/
theorem merge_trample_dup :
    KeywordAbility.merge #[Keyword.trample] #[Keyword.trample] =
      #[Keyword.trample] :=
  merge_simple_dup .trample rfl

/-- CR 702.19g: Merging `#[Keyword.trample]` into an array that already has trample is a
no-op. -/
theorem merge_trample_of_hasTrample {ks : Array KeywordAbility}
    (h : KeywordAbility.hasTrample ks = true) :
    KeywordAbility.merge ks #[Keyword.trample] = ks :=
  merge_simple_of_hasSimple .trample rfl h

/-- Merging two keyword arrays has trample iff either input array has trample. -/
theorem merge_hasTrample_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasTrample (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasTrample a = true ∨ KeywordAbility.hasTrample b = true :=
  merge_hasSimple_iff .trample a b

/-- CR 702.19g: Adding `Keyword.trample` to an array with at most one trample instance
produces exactly one trample instance (never two). -/
theorem countSimple_add_trample_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .trample ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.trample) .trample = 1 :=
  countSimple_add_simple_of_le_one .trample rfl hle

/-- CR 702.19g: Adding any keyword `k` to an array with at most one trample instance preserves
`countSimple ... .trample ≤ 1`. -/
theorem countSimple_add_trample_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .trample ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .trample ≤ 1 :=
  countSimple_add_le_one .trample rfl ks k hle

/-- CR 702.19g: Merging any keyword array `b` (even containing repeated trample entries) into
an array `a` with at most one trample instance never exceeds one trample instance. -/
theorem countSimple_merge_trample_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .trample ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .trample ≤ 1 :=
  countSimple_merge_le_one .trample rfl a b hle

/-- `KeywordAbility.mergeAll kss` has trample iff some input array in `kss` has trample. -/
theorem mergeAll_hasTrample_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasTrample (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasTrample ks = true :=
  mergeAll_hasSimple_iff .trample kss

/-- CR 702.19g: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.trample` instance, regardless of how many trample entries appear across `kss`. -/
theorem countSimple_mergeAll_trample_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .trample ≤ 1 :=
  countSimple_mergeAll_le_one .trample rfl kss

end KeywordAbility

namespace EventObject

/-- CR 702.19a / 113.7a: `EventObject.hasTrample o` agrees with
`o.hasSimpleKeyword .trample`. -/
theorem hasTrample_eq_hasSimpleKeyword (o : EventObject) :
    o.hasTrample = o.hasSimpleKeyword .trample := rfl

/-- CR 702.19a / 113.7a: `EventObject.hasSimpleKeyword o .trample` agrees with
`KeywordAbility.hasTrample` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_trample_eq_hasTrample (o : EventObject) :
    o.hasSimpleKeyword .trample = KeywordAbility.hasTrample o.keywords := rfl

/-- CR 702.19a / 113.7a: `EventObject.hasTrample o = true` if and only if
`Keyword.trample ∈ o.keywords`. -/
theorem hasTrample_iff_mem (o : EventObject) :
    o.hasTrample = true ↔ Keyword.trample ∈ o.keywords :=
  KeywordAbility.hasSimple_iff_mem .trample o.keywords

end EventObject

/-! ### 3. CR 122.1b — Trample Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.19a: Canonical Oracle name of `CounterKind.trample`. -/
theorem trample_oracleName :
    CounterKind.trample.oracleName = "trample" := rfl

/-- CR 122.1b / 702.19a: A trample counter grants `Keyword.trample`. -/
theorem trample_grantedKeyword? :
    CounterKind.trample.grantedKeyword? = some Keyword.trample := rfl

/-- CR 122.1b: Only `CounterKind.trample` grants `Keyword.trample` among all counter
kinds. -/
theorem grantedKeyword?_eq_trample_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.trample ↔ k = .trample := by
  cases k <;> simp [grantedKeyword?, Keyword.trample]

/-- CR 122.1b: `(.trample, Keyword.trample)` is present in
`CounterKind.keywordCounters`. -/
theorem trample_mem_keywordCounters :
    (CounterKind.trample, Keyword.trample) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.trample]

end CounterKind

namespace Game

/-- CR 122.1b / 702.19a: `keywordCounterAbilities o` grants `Keyword.trample` if and only if
`o` has at least one trample counter. -/
theorem keywordCounterAbilities_hasTrample_iff (o : GameObject) :
    KeywordAbility.hasTrample (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .trample :=
  keywordCounterAbilities_hasSimple_iff .trample .trample rfl
    CounterKind.grantedKeyword?_eq_trample_iff CounterKind.trample_mem_keywordCounters o

/-- CR 122.1b / 702.19g: Regardless of how many trample counters are on `o`,
`keywordCounterAbilities o` contains `1` trample instance when `o` has at least one
trample counter and `0` otherwise. -/
theorem keywordCounterAbilities_trample_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .trample =
      if 0 < o.status.counterCount .trample then 1 else 0 :=
  keywordCounterAbilities_countSimple_of_counter .trample .trample rfl
    CounterKind.grantedKeyword?_eq_trample_iff CounterKind.trample_mem_keywordCounters o

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Layer 6 -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies `Keyword.trample` as
battlefield-only for off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`). -/
theorem keywordFunctionsInZone_trample (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.trample = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.19a: Any multiplicity of `Keyword.trample` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_trample_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.trample) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .trample) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.trample`. -/
theorem resolveProtectionKeywords_hasTrample (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasTrample (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasTrample ks :=
  resolveProtectionKeywords_hasSimple .trample src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.trample`. -/
theorem resolveProtectionKeywords_countSimple_trample (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .trample =
      KeywordAbility.countSimple ks .trample :=
  resolveProtectionKeywords_countSimple .trample src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.19a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded trample status. -/
theorem baseKeywordsWithCounters_lki_hasTrample (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasTrample (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasTrample o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .trample g o hlki

/-- CR 708.2a / 122.1b / 702.19a: A face-down masked non-LKI object has no printed trample in
`baseKeywordsWithCounters`; it has trample there iff it has a trample counter. -/
theorem baseKeywordsWithCounters_faceDown_hasTrample_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasTrample (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .trample :=
  baseKeywordsWithCounters_faceDown_hasSimple_of_counter .trample .trample rfl
    CounterKind.grantedKeyword?_eq_trample_iff CounterKind.trample_mem_keywordCounters g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.19a: A face-up non-LKI object has trample in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has trample or it has a
trample counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasTrample_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasTrample (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasTrample (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .trample :=
  baseKeywordsWithCounters_faceUp_hasSimple_of_counter .trample .trample rfl
    CounterKind.grantedKeyword?_eq_trample_iff CounterKind.trample_mem_keywordCounters g o hlki hfd

/-- CR 113.7a / 702.19a: On an LKI snapshot, `Game.hasTrample` evaluates directly to
`KeywordAbility.hasTrample o.printed.keywords`. -/
theorem hasTrample_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasTrample o = KeywordAbility.hasTrample o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .trample g o hlki

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes trample. -/
theorem applyLayer6Removal_all_hasTrample (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasTrample (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .trample trackKw isOnBf st

/-- CR 613.1f: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
trample unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_trample (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasTrample
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasTrample st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .trample (by decide) trackKw isOnBf st

/-- CR 613.1f: `"loses [keywords]"` removes trample when `Keyword.trample ∈ ks`. -/
theorem applyLayer6Removal_loseTrample_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.trample ∈ ks) :
    KeywordAbility.hasTrample
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .trample isOnBf ks st hmem

/-- CR 613.1f: `"loses [keywords]"` leaves trample untouched when
`Keyword.trample ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_trample (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.trample ∉ ks) :
    KeywordAbility.hasTrample
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasTrample st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .trample trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.19g: Layer-6 ability removals never increase the count of trample
instances. -/
theorem applyLayer6Removal_countSimple_trample_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .trample ≤
      KeywordAbility.countSimple st.kw .trample :=
  applyLayer6Removal_countSimple_le .trample trackKw isOnBf rem st

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains trample grants trample to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasTrample_of_addTrample (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasTrample e.addKw = true) :
    KeywordAbility.hasTrample
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .trample mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.19g: Applying any Layer-6 entry preserves the single-instance trample
bound `countSimple ... .trample ≤ 1`. -/
theorem applyLayer6Entry_countSimple_trample_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .trample ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .trample ≤ 1 :=
  applyLayer6Entry_countSimple_le_one .trample rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasTrample`. -/
theorem evalLayer6Fast_hasTrample_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasTrample (g.evalLayer6Fast o).kw =
      KeywordAbility.hasTrample (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasTrample (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed trample. -/
theorem mkLayer6InitState_masked_hasTrample (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasTrample
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .trample mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasTrample bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasTrample (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasTrample
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasTrample bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasTrample]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasTrample_applyTextChanges]

/-- CR 613.1f / 702.19g: `mkLayer6InitState` produces at most as many trample instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_trample_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .trample ≤
      KeywordAbility.countSimple bc.keywords .trample :=
  mkLayer6InitState_countSimple_le .trample mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.19g: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of trample instances. -/
theorem finalizeLayer6State_countSimple_trample_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .trample ≤
      KeywordAbility.countSimple st.kw .trample :=
  finalizeLayer6State_countSimple_le .trample g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.19g: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .trample ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_trample_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .trample ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .trample ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .trample rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.19g: `runLayer6Entries` preserves `countSimple ... .trample ≤ 1` whenever
`initState` has at most one trample instance and `finalize` does not increase trample
count. -/
theorem runLayer6Entries_countSimple_trample_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .trample ≤
      KeywordAbility.countSimple s.kw .trample)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .trample ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .trample ≤ 1 :=
  runLayer6Entries_countSimple_le_one .trample rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.19g: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
trample instance on any object whose base card (or LKI snapshot) has at most one printed
trample instance (`hle`), regardless of trample counters, Auras, Equipment, static
abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_trample_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .trample ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .trample rfl g needStaticsTs mode fuel o hle

/-- CR 702.19g / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.trample`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed trample
instance (`hle`). -/
theorem evalLayer6Fast_trample_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .trample ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .trample rfl g o hle

/-- CR 702.19g / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.trample`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed trample
instance (`hle`). -/
theorem evalLayer6_trample_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .trample ≤ 1 :=
  evalLayer6_countSimple_le_one .trample rfl g o hle

/-- CR 702.19g / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.trample`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed trample
instance (`hle`). -/
theorem currentKeywords_trample_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .trample ≤ 1 :=
  currentKeywords_countSimple_le_one .trample rfl g o hle

/-- CR 702.19g / 613.1f: Exact trample-instance count in `Game.currentKeywords g o` (`1` if
`g.hasTrample o = true` and `0` if `g.hasTrample o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed trample instance (`hle`). -/
theorem currentKeywords_trample_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .trample =
      if g.hasTrample o then 1 else 0 :=
  currentKeywords_countSimple .trample rfl g o hle

/-- CR 113.7a / 613.1f: `Game.snapshot g o` records the exact Layer-6 trample status of `o`
(`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasTrample_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasTrample = KeywordAbility.hasTrample (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on trample. -/
theorem snapshot_hasTrample_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasTrample = KeywordAbility.hasTrample (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasTrample_eq_evalLayer6 g o

end Game
end Mtg.Engine
