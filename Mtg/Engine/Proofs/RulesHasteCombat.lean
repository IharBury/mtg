import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.10 Haste AST, Layer-6 & Combat Proofs (`Mtg.Engine.Proofs.RulesHasteCombat`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.10 (Haste)** (`Game/Layers/CombatQueries.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.10a** (AST, canonical name, `SimpleKeyword.ofName?`, `KeywordAbility.ofSimpleName?`,
  tag matching, empty `KeywordAbility.expand`, zero expanded triggers, Layer-3 text-change
  invariance, and `EventObject.hasSimpleKeyword ... .haste` LKI consistency)
- **CR 702.10d** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... .haste ≤ 1`, and
  `currentKeywords_haste_count_le_one` / `currentKeywords_haste_count`)
- **CR 122.1b** (haste keyword counters and single-instance deduplication)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, `hasHaste_lkiSnapshot`,
  `mkLayer6InitState`, `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Aux`, and `evalLayer6Fast` vs. `evalLayer6` agreement)
- **CR 302.6 / 702.10b–c / 506.3 / 508.1a / 509.1b** (`Game.hasSummoningSickness`, attacking
  legality in `Game.canAttack`, and `cantBeBlockedExceptByHasteUntilEot` in `Game.canBlock`).

Re-exported by `Mtg.Engine.Proofs.RulesHaste`, which adds `clearSummoningSickFor` and
`{T}` activated-ability / `{T}` mana-ability legality theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq`, Array & `Except` Helpers for `Keyword.haste` -/

/-! ### 1. CR 702.10a — Static Ability AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.10a: Canonical Oracle text name of `SimpleKeyword.haste`. -/
theorem haste_oracleName : SimpleKeyword.haste.oracleName = "haste" := rfl

/-- CR 702.10a: `SimpleKeyword.haste` belongs to `SimpleKeyword.all`. -/
theorem haste_mem_all : SimpleKeyword.haste ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.10a: `SimpleKeyword.ofName?` parses `"haste"` to `some .haste`. -/
theorem haste_ofName? : SimpleKeyword.ofName? "haste" = some .haste := by
  unfold SimpleKeyword.ofName?
  have htr : "haste".trimAscii.copy = "haste" :=
    trimAscii_copy_eq_self_of_no_ws "haste" (by decide)
  have hlow : "haste".map Char.toLower = "haste" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.10a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Haste"` to
`some .haste`. -/
theorem haste_ofName?_title : SimpleKeyword.ofName? "Haste" = some .haste := by
  unfold SimpleKeyword.ofName?
  have htr : "Haste".trimAscii.copy = "Haste" :=
    trimAscii_copy_eq_self_of_no_ws "Haste" (by decide)
  have hlow : "Haste".map Char.toLower = "haste" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.10d: Multiple instances of haste on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem haste_not_cumulative : SimpleKeyword.haste.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.10a: Layer-3 text-changing effects leave `Keyword.haste`
unchanged. -/
theorem applyTextChanges_haste (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.haste = Keyword.haste :=
  applyTextChanges_simple .haste tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.10a: `KeywordAbility.ofSimpleName?` parses `"haste"` to `some Keyword.haste`. -/
theorem ofSimpleName?_haste :
    KeywordAbility.ofSimpleName? "haste" = some Keyword.haste := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "haste".trimAscii.copy = "haste" :=
    trimAscii_copy_eq_self_of_no_ws "haste" (by decide)
  have hlow : "haste".map Char.toLower = "haste" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.haste_ofName?]
  rfl

/-- CR 702.10a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Haste"` to
`some Keyword.haste`. -/
theorem ofSimpleName?_haste_title :
    KeywordAbility.ofSimpleName? "Haste" = some Keyword.haste := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Haste".trimAscii.copy = "Haste" :=
    trimAscii_copy_eq_self_of_no_ws "Haste" (by decide)
  have hlow : "Haste".map Char.toLower = "haste" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.haste_ofName?]
  rfl

/-- CR 702.10a: `Keyword.haste` matches the simple keyword tag `.simple sk` if and only if
`sk = .haste`. -/
theorem matchesTag_haste_simple_iff (sk : SimpleKeyword) :
    Keyword.haste.matchesTag (.simple sk) = true ↔ sk = .haste :=
  matchesTag_simple_simple_iff .haste sk

/-- CR 702.10a: `Keyword.haste` never matches any parameterized keyword tag. -/
theorem matchesTag_haste_param (pt : ParamKeywordTag) :
    Keyword.haste.matchesTag (.param pt) = false :=
  matchesTag_simple_param .haste (by decide) pt

/-- CR 702.10a: Haste is a direct static ability with an empty `KeywordAbility.expand`
(no expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_haste_empty :
    KeywordAbility.expand Keyword.haste = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.10a: Layer-3 text-changing effects neither add nor remove haste
from any keyword array. -/
theorem hasHaste_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasHaste (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasHaste ks :=
  hasSimple_applyTextChanges .haste tcs ks

/-- CR 612.2 / 613.1c / 702.10a: Layer-3 text-changing effects preserve the exact number of
haste instances in any keyword array. -/
theorem countSimple_applyTextChanges_haste (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .haste =
      KeywordAbility.countSimple ks .haste :=
  countSimple_applyTextChanges .haste tcs ks

/-! ### 2. CR 702.10d — Redundancy & Deduplication of Multiple Haste Instances -/

/-- CR 702.10d: Multiple instances of haste on the same creature are redundant. -/
theorem haste_not_cumulative : Keyword.haste.isCumulative = false := rfl

/-- `KeywordAbility.hasHaste ks = true` if and only if `Keyword.haste ∈ ks`. -/
theorem hasHaste_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasHaste ks = true ↔ Keyword.haste ∈ ks :=
  hasSimple_iff_mem .haste ks

/-- `0 < KeywordAbility.countSimple ks .haste` if and only if
`KeywordAbility.hasHaste ks = true`. -/
theorem countSimple_haste_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .haste ↔ KeywordAbility.hasHaste ks = true :=
  countSimple_pos_iff .haste ks

/-- CR 702.10d: Adding `Keyword.haste` to a keyword array that already has haste is a no-op. -/
theorem add_haste_of_hasHaste {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHaste ks = true) :
    KeywordAbility.add ks Keyword.haste = ks :=
  add_simple_of_hasSimple .haste rfl h

/-- Adding `Keyword.haste` guarantees `hasHaste = true`. -/
theorem add_haste_hasHaste (ks : Array KeywordAbility) :
    KeywordAbility.hasHaste (KeywordAbility.add ks Keyword.haste) = true :=
  add_simple_hasSimple .haste rfl ks

/-- Adding any keyword `k` yields `hasHaste = true` iff `ks` already had haste or
`k = Keyword.haste`. -/
theorem add_hasHaste_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasHaste (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasHaste ks = true ∨ k = Keyword.haste :=
  add_hasSimple_iff .haste ks k

/-- CR 702.10d: Merging two haste instances deduplicates to a single instance. -/
theorem merge_haste_dup :
    KeywordAbility.merge #[Keyword.haste] #[Keyword.haste] = #[Keyword.haste] :=
  merge_simple_dup .haste rfl

/-- CR 702.10d: Merging `#[Keyword.haste]` into an array that already has haste is a no-op. -/
theorem merge_haste_of_hasHaste {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHaste ks = true) :
    KeywordAbility.merge ks #[Keyword.haste] = ks :=
  merge_simple_of_hasSimple .haste rfl h

/-- Merging two keyword arrays has haste iff either input array has haste. -/
theorem merge_hasHaste_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasHaste (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasHaste a = true ∨ KeywordAbility.hasHaste b = true :=
  merge_hasSimple_iff .haste a b

/-- CR 702.10d: Adding `Keyword.haste` to an array with at most one haste instance produces
exactly one haste instance (never two). -/
theorem countSimple_add_haste_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .haste ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.haste) .haste = 1 :=
  countSimple_add_simple_of_le_one .haste rfl hle

/-- CR 702.10d: Adding any keyword `k` to an array with at most one haste instance preserves
`countSimple ... .haste ≤ 1`. -/
theorem countSimple_add_haste_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .haste ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .haste ≤ 1 :=
  countSimple_add_le_one .haste rfl ks k hle

/-- CR 702.10d: Merging any keyword array `b` (even containing repeated haste entries) into an
array `a` with at most one haste instance never exceeds one haste instance. -/
theorem countSimple_merge_haste_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .haste ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .haste ≤ 1 :=
  countSimple_merge_le_one .haste rfl a b hle

/-- `KeywordAbility.mergeAll kss` has haste iff some input array in `kss` has haste. -/
theorem mergeAll_hasHaste_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasHaste (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasHaste ks = true :=
  mergeAll_hasSimple_iff .haste kss

/-- CR 702.10d: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.haste` instance, regardless of how many haste entries appear across `kss`. -/
theorem countSimple_mergeAll_haste_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .haste ≤ 1 :=
  countSimple_mergeAll_le_one .haste rfl kss

end KeywordAbility

namespace EventObject

/-- CR 702.10a / 113.7a: `EventObject.hasSimpleKeyword ... .haste` agrees with
`KeywordAbility.hasHaste` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_haste_eq_hasHaste (o : EventObject) :
    o.hasSimpleKeyword .haste = KeywordAbility.hasHaste o.keywords := rfl

/-- CR 702.10a / 113.7a: `EventObject.hasSimpleKeyword o .haste = true` if and only if
`Keyword.haste ∈ o.keywords`. -/
theorem hasSimpleKeyword_haste_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .haste = true ↔ Keyword.haste ∈ o.keywords :=
  KeywordAbility.hasHaste_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Haste Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: Canonical Oracle name of `CounterKind.haste`. -/
theorem haste_oracleName : CounterKind.haste.oracleName = "haste" := rfl

/-- CR 122.1b / 702.10a: A haste counter grants `Keyword.haste`. -/
theorem haste_grantedKeyword? :
    CounterKind.haste.grantedKeyword? = some Keyword.haste := rfl

/-- CR 122.1b: Only `CounterKind.haste` grants `Keyword.haste` among all counter kinds. -/
theorem grantedKeyword?_eq_haste_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.haste ↔ k = .haste := by
  cases k <;> simp [grantedKeyword?, Keyword.haste]

/-- CR 122.1b: `(.haste, Keyword.haste)` is present in `CounterKind.keywordCounters`. -/
theorem haste_mem_keywordCounters :
    (CounterKind.haste, Keyword.haste) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?, Keyword.haste]

end CounterKind

namespace Game

/-- CR 122.1b / 702.10a: `keywordCounterAbilities o` grants `Keyword.haste` if and only if
`o` has at least one haste counter. -/
theorem keywordCounterAbilities_hasHaste_iff (o : GameObject) :
    KeywordAbility.hasHaste (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .haste :=
  keywordCounterAbilities_hasSimple_iff .haste .haste rfl
    CounterKind.grantedKeyword?_eq_haste_iff CounterKind.haste_mem_keywordCounters o

/-- CR 122.1b / 702.10d: Regardless of how many haste counters are on `o`,
`keywordCounterAbilities o` contains `1` haste instance when `o` has at least one haste
counter and `0` otherwise. -/
theorem keywordCounterAbilities_haste_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .haste =
      if 0 < o.status.counterCount .haste then 1 else 0 :=
  keywordCounterAbilities_countSimple_of_counter .haste .haste rfl
    CounterKind.grantedKeyword?_eq_haste_iff CounterKind.haste_mem_keywordCounters o

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a — Zone Scope, LKI, Face-Down & Layer 6 -/

/-- CR 113.6 / 702.10a / 702.178b: Haste functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_haste (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.haste = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.10a: Any multiplicity of `Keyword.haste` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_haste_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.haste) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .haste) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.haste`. -/
theorem resolveProtectionKeywords_hasHaste (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasHaste (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasHaste ks :=
  resolveProtectionKeywords_hasSimple .haste src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.haste`. -/
theorem resolveProtectionKeywords_countSimple_haste (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .haste =
      KeywordAbility.countSimple ks .haste :=
  resolveProtectionKeywords_countSimple .haste src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.10a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded haste status. -/
theorem baseKeywordsWithCounters_lki_hasHaste (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasHaste (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasHaste o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .haste g o hlki

/-- CR 708.2a / 122.1b / 702.10a: A face-down masked non-LKI object has no printed haste in
`baseKeywordsWithCounters`; it has haste there iff it has a haste counter. -/
theorem baseKeywordsWithCounters_faceDown_hasHaste_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasHaste (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .haste :=
  baseKeywordsWithCounters_faceDown_hasSimple_of_counter .haste .haste rfl
    CounterKind.grantedKeyword?_eq_haste_iff CounterKind.haste_mem_keywordCounters g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.10a: A face-up non-LKI object has haste in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has haste or it has a
haste counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasHaste_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasHaste (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasHaste (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .haste :=
  baseKeywordsWithCounters_faceUp_hasSimple_of_counter .haste .haste rfl
    CounterKind.grantedKeyword?_eq_haste_iff CounterKind.haste_mem_keywordCounters g o hlki hfd

/-- CR 113.7a / 702.10a: On an LKI snapshot, `Game.hasHaste` evaluates directly to
`KeywordAbility.hasHaste o.printed.keywords`. -/
theorem hasHaste_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasHaste o = KeywordAbility.hasHaste o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .haste g o hlki

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes haste. -/
theorem applyLayer6Removal_all_hasHaste (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasHaste (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .haste trackKw isOnBf st

/-- CR 613.1f: `"loses indestructible"` leaves haste untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasHaste (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasHaste (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasHaste st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .haste (by decide) trackKw isOnBf st

/-- CR 613.1f: `"loses [keywords]"` removes haste when `Keyword.haste ∈ ks`. -/
theorem applyLayer6Removal_loseHaste_hasHaste (isOnBf : Bool) (ks : Array KeywordAbility)
    (st : Layer6State) (hmem : Keyword.haste ∈ ks) :
    KeywordAbility.hasHaste (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .haste isOnBf ks st hmem

/-- CR 613.1f: `"loses [keywords]"` leaves haste untouched when `Keyword.haste ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_haste (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.haste ∉ ks) :
    KeywordAbility.hasHaste (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasHaste st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .haste trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.10d: Layer-6 ability removals never increase the count of haste instances. -/
theorem applyLayer6Removal_countSimple_haste_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .haste ≤
      KeywordAbility.countSimple st.kw .haste :=
  applyLayer6Removal_countSimple_le .haste trackKw isOnBf rem st

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains haste grants haste to the resulting
`Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasHaste_of_addHaste (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasHaste e.addKw = true) :
    KeywordAbility.hasHaste (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .haste mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.10d: Applying any Layer-6 entry preserves the single-instance haste bound
`countSimple ... .haste ≤ 1`. -/
theorem applyLayer6Entry_countSimple_haste_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .haste ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .haste ≤ 1 :=
  applyLayer6Entry_countSimple_le_one .haste rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasHaste`. -/
theorem evalLayer6Fast_hasHaste_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasHaste (g.evalLayer6Fast o).kw =
      KeywordAbility.hasHaste (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasHaste (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed haste. -/
theorem mkLayer6InitState_masked_hasHaste (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasHaste
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .haste mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.10d: `mkLayer6InitState` produces at most as many haste instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_haste_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .haste ≤
      KeywordAbility.countSimple bc.keywords .haste :=
  mkLayer6InitState_countSimple_le .haste mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.10d: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of haste instances. -/
theorem finalizeLayer6State_countSimple_haste_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw .haste ≤
      KeywordAbility.countSimple st.kw .haste :=
  finalizeLayer6State_countSimple_le .haste g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.10d: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .haste ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_haste_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .haste ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .haste ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .haste rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.10d: `runLayer6Entries` preserves `countSimple ... .haste ≤ 1` whenever
`initState` has at most one haste instance and `finalize` does not increase haste count. -/
theorem runLayer6Entries_countSimple_haste_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .haste ≤
      KeywordAbility.countSimple s.kw .haste)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .haste ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .haste ≤ 1 :=
  runLayer6Entries_countSimple_le_one .haste rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.10d: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one haste
instance on any object whose base card (or LKI snapshot) has at most one printed haste
instance, regardless of haste counters, Auras, Equipment, static abilities, or continuous
effects in `g`. -/
theorem evalLayer6Aux_countSimple_haste_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .haste ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .haste ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .haste rfl g needStaticsTs mode fuel o hle

/-- CR 702.10d / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.haste`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed haste instance
(`hle`). -/
theorem evalLayer6Fast_haste_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .haste ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .haste ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .haste rfl g o hle

/-- CR 702.10d / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.haste`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed haste instance
(`hle`). -/
theorem evalLayer6_haste_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .haste ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .haste ≤ 1 :=
  evalLayer6_countSimple_le_one .haste rfl g o hle

/-- CR 702.10d / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.haste`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed haste instance
(`hle`). -/
theorem currentKeywords_haste_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .haste ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .haste ≤ 1 :=
  currentKeywords_countSimple_le_one .haste rfl g o hle

/-- CR 702.10d / 613.1f: Exact haste-instance count in `Game.currentKeywords g o` (`1` if
`g.hasHaste o = true` and `0` if `g.hasHaste o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed haste instance (`hle`). -/
theorem currentKeywords_haste_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .haste ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .haste =
      if g.hasHaste o then 1 else 0 :=
  currentKeywords_countSimple .haste rfl g o hle

/-! ### 5. CR 302.6 & CR 702.10b–c — Summoning Sickness (`Game.hasSummoningSickness`) -/

/-- CR 302.6 / 702.10b–c: Exact characterization of `Game.hasSummoningSickness` — an object is
currently affected by summoning sickness if and only if it is a battlefield creature without
haste whose `summoningSick` status flag is `true`. -/
theorem hasSummoningSickness_iff (g : Game) (o : GameObject) :
    g.hasSummoningSickness o = true ↔
      o.isOnBattlefield = true ∧ g.isCreature o = true ∧
        g.hasHaste o = false ∧ o.status.summoningSick = true := by
  unfold hasSummoningSickness
  cases o.isOnBattlefield <;> cases g.isCreature o <;>
    cases g.hasHaste o <;> cases o.status.summoningSick <;> decide

/-- CR 702.10b–c / 302.6: Any permanent with haste is never affected by summoning sickness
(`Game.hasSummoningSickness g o = false`), even when `o.status.summoningSick = true`. -/
theorem hasSummoningSickness_false_of_hasHaste (g : Game) (o : GameObject)
    (hh : g.hasHaste o = true) :
    g.hasSummoningSickness o = false := by
  unfold hasSummoningSickness
  simp [hh]

/-- CR 302.6: An object not on the battlefield (or phased out) is never affected by summoning
sickness. -/
theorem hasSummoningSickness_false_of_not_onBattlefield (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = false) :
    g.hasSummoningSickness o = false := by
  unfold hasSummoningSickness
  simp [hbf]

/-- CR 302.6: Summoning sickness affects only creatures — a noncreature permanent is unaffected
even without haste and with `summoningSick = true`. -/
theorem hasSummoningSickness_false_of_not_creature (g : Game) (o : GameObject)
    (hcr : g.isCreature o = false) :
    g.hasSummoningSickness o = false := by
  unfold hasSummoningSickness
  simp [hcr]

/-- CR 302.6: A permanent controlled continuously since its controller's most recent turn began
(`summoningSick = false`) is never affected by summoning sickness even without haste. -/
theorem hasSummoningSickness_false_of_not_summoningSick (g : Game) (o : GameObject)
    (hsick : o.status.summoningSick = false) :
    g.hasSummoningSickness o = false := by
  unfold hasSummoningSickness
  simp [hsick]

/-- CR 302.6 / 702.10b–c: A battlefield creature with `summoningSick = true` and without haste
is affected by summoning sickness. -/
theorem hasSummoningSickness_of_sick_creature_without_haste (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false) :
    g.hasSummoningSickness o = true := by
  unfold hasSummoningSickness
  simp [hbf, hcr, hsick, hno]

/-- CR 302.6 / 702.10b–c: For a battlefield creature with `summoningSick = true`,
`Game.hasSummoningSickness g o` reduces identically to `!g.hasHaste o`. -/
theorem hasSummoningSickness_eq_not_hasHaste_of_sick_creature (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    g.hasSummoningSickness o = !g.hasHaste o := by
  unfold hasSummoningSickness
  simp [hbf, hcr, hsick]

/-! ### 6. CR 702.10b, CR 302.6, CR 506.3 & CR 508.1a — Attacking Legality (`Game.canAttack`) -/

/-- CR 302.6 / 508.1a: Any object currently affected by summoning sickness cannot be declared
as an attacker (`Game.canAttack g o = false`). -/
theorem canAttack_false_of_hasSummoningSickness (g : Game) (o : GameObject)
    (hs : g.hasSummoningSickness o = true) :
    g.canAttack o = false := by
  unfold canAttack
  simp [hs]

/-- CR 702.10b / 302.6 / 508.1a: A summoning-sick battlefield creature without haste cannot
attack. -/
theorem canAttack_false_of_summoningSick_without_haste (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false) :
    g.canAttack o = false :=
  canAttack_false_of_hasSummoningSickness g o
    (hasSummoningSickness_of_sick_creature_without_haste g o hbf hcr hsick hno)

/-- CR 702.10b / 302.6 (necessity): Every legal attacker with `summoningSick = true` must have
haste. -/
theorem canAttack_summoningSick_requires_haste (g : Game) (o : GameObject)
    (h : g.canAttack o = true) (hsick : o.status.summoningSick = true) :
    g.hasHaste o = true := by
  unfold canAttack at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hbf, hcr⟩, _⟩, _⟩, _⟩, hnotSick⟩, _⟩, _⟩
  rw [hasSummoningSickness_eq_not_hasHaste_of_sick_creature g o hbf hcr hsick] at hnotSick
  cases hh : g.hasHaste o with
  | true => rfl
  | false => simp [hh] at hnotSick

/-- CR 702.10b / 302.6 / 506.3 / 508.1a (full necessity): Every legal attacker with
`summoningSick = true` is a battlefield creature controlled by the active player with haste. -/
theorem canAttack_summoningSick_requires_creature_and_haste (g : Game) (o : GameObject)
    (h : g.canAttack o = true) (hsick : o.status.summoningSick = true) :
    o.isOnBattlefield = true ∧ g.isCreature o = true ∧
      g.controlledBy o g.activePlayer = true ∧ g.hasHaste o = true := by
  have hh := canAttack_summoningSick_requires_haste g o h hsick
  unfold canAttack at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hbf, hcr⟩, hctrl⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨hbf, hcr, hctrl, hh⟩

/-- CR 702.10b (sufficiency for the summoning-sickness conjunct): Any creature with haste
satisfies the `!g.hasSummoningSickness o` conjunct in `Game.canAttack`, regardless of
`o.status.summoningSick`. (Other attacking legality conditions and restrictions in
`Game.canAttack` still apply.) -/
theorem canAttack_haste_clause_of_hasHaste (g : Game) (o : GameObject)
    (hh : g.hasHaste o = true) :
    (!g.hasSummoningSickness o) = true := by
  rw [hasSummoningSickness_false_of_hasHaste g o hh]
  rfl

/-- CR 302.6: A permanent with `summoningSick = false` satisfies the
`!g.hasSummoningSickness o` conjunct in `Game.canAttack` regardless of haste. -/
theorem canAttack_haste_clause_of_not_summoningSick (g : Game) (o : GameObject)
    (hsick : o.status.summoningSick = false) :
    (!g.hasSummoningSickness o) = true := by
  rw [hasSummoningSickness_false_of_not_summoningSick g o hsick]
  rfl

/-- CR 702.10b / 302.6 (exact conjunct characterization on a summoning-sick battlefield
creature): The `!g.hasSummoningSickness o` conjunct in `Game.canAttack` holds if and only if
`g.hasHaste o = true`. -/
theorem canAttack_haste_clause_iff_of_sick_creature (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    (!g.hasSummoningSickness o) = true ↔ g.hasHaste o = true := by
  rw [hasSummoningSickness_eq_not_hasHaste_of_sick_creature g o hbf hcr hsick]
  cases g.hasHaste o <;> decide

/-! ### 7. CR 509.1b — Haste-Blocker Restriction (`Game.canBlock`) -/

/-- CR 509.1b: When an attacker has an active `"can't be blocked this turn except by
creatures with haste"` restriction (`cantBeBlockedExceptByHasteUntilEot`), a creature without
haste cannot block it (`Game.canBlock g blocker attacker = false`). -/
theorem canBlock_false_of_cantBeBlockedExceptByHasteUntilEot_without_haste (g : Game)
    (blocker attacker : GameObject)
    (hrest : g.cantBeBlockedExceptByHasteUntilEot attacker = true)
    (hno : g.hasHaste blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hrest, hno]

/-- CR 509.1b (necessity): Every legal blocker of an attacker with
`cantBeBlockedExceptByHasteUntilEot = true` must have haste. -/
theorem canBlock_cantBeBlockedExceptByHaste_requires_haste (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hrest : g.cantBeBlockedExceptByHasteUntilEot attacker = true) :
    g.hasHaste blocker = true := by
  cases hh : g.hasHaste blocker with
  | true => rfl
  | false =>
    exact absurd
      ((canBlock_false_of_cantBeBlockedExceptByHasteUntilEot_without_haste
        g blocker attacker hrest hh) ▸ h)
      Bool.noConfusion

/-- CR 509.1b (exact conjunct characterization): The
`cantBeBlockedExceptByHasteUntilEot` conjunct in `Game.canBlock` holds if and only if whenever
that restriction is active on `attacker`, `blocker` has haste. -/
theorem canBlock_cantBeBlockedExceptByHaste_clause_iff (g : Game)
    (blocker attacker : GameObject) :
    (!(g.cantBeBlockedExceptByHasteUntilEot attacker && !g.hasHaste blocker)) = true ↔
      (g.cantBeBlockedExceptByHasteUntilEot attacker = true → g.hasHaste blocker = true) := by
  cases g.cantBeBlockedExceptByHasteUntilEot attacker <;> cases g.hasHaste blocker <;> decide

end Game
end Mtg.Engine
