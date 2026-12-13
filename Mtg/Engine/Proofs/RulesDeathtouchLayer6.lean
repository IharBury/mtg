import Mtg.Engine.Game.Layers.Layer56
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.2 Deathtouch AST, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesDeathtouchLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.2 (Deathtouch)** (`Game/Layers/Layer56.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.2a** (static ability AST, canonical name, `SimpleKeyword.ofName?`,
  `KeywordAbility.ofSimpleName?`, tag matching, empty `KeywordAbility.expand`, zero expanded
  triggers, Layer-3 text-change invariance, and `EventObject.hasDeathtouch` /
  `EventObject.hasSimpleKeyword` LKI consistency)
- **CR 702.2f** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... .deathtouch ≤ 1`,
  and `currentKeywords_deathtouch_count_le_one` / `currentKeywords_deathtouch_count`)
- **CR 122.1b** (deathtouch keyword counters and single-instance deduplication in
  `keywordCounterAbilities_hasDeathtouch_iff` / `keywordCounterAbilities_deathtouch_count`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.2a,d,f / 702.178b / 708.2a**
  (zone-scope characterization in `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, `hasDeathtouch_lkiSnapshot`, `mkLayer6InitState`,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` / `evalLayer6Aux`, and
  `evalLayer6Fast` vs. `evalLayer6` agreement).

Re-exported by `Mtg.Engine.Proofs.RulesDeathtouch`, which adds LKI damage-source resolution,
SBA destruction, and combat-damage / Trample excess-damage theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ObjectId`, String, Range & Array Helpers for `Keyword.deathtouch` -/

theorem hasDeathtouch_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch ks = ks.toList.any (· == Keyword.deathtouch) :=
  KeywordAbility.hasSimple_eq_any_list ks .deathtouch

/-! ### 1. CR 702.2a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.2a: Canonical Oracle text name of `SimpleKeyword.deathtouch`. -/
theorem deathtouch_oracleName :
    SimpleKeyword.deathtouch.oracleName = "deathtouch" := rfl

/-- CR 702.2a: `SimpleKeyword.deathtouch` belongs to `SimpleKeyword.all`. -/
theorem deathtouch_mem_all : SimpleKeyword.deathtouch ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.2a: `SimpleKeyword.ofName?` parses `"deathtouch"` to `some .deathtouch`. -/
theorem deathtouch_ofName? :
    SimpleKeyword.ofName? "deathtouch" = some .deathtouch := by
  unfold SimpleKeyword.ofName?
  have htr : "deathtouch".trimAscii.copy = "deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws "deathtouch" (by decide)
  have hlow : "deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.2a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Deathtouch"` to
`some .deathtouch`. -/
theorem deathtouch_ofName?_title :
    SimpleKeyword.ofName? "Deathtouch" = some .deathtouch := by
  unfold SimpleKeyword.ofName?
  have htr : "Deathtouch".trimAscii.copy = "Deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws "Deathtouch" (by decide)
  have hlow : "Deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.2f: Multiple instances of deathtouch on the same object are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem deathtouch_not_cumulative :
    SimpleKeyword.deathtouch.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.2a: Layer-3 text-changing effects leave `Keyword.deathtouch`
unchanged. -/
theorem applyTextChanges_deathtouch (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.deathtouch = Keyword.deathtouch :=
  applyTextChanges_simple .deathtouch tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.2a: `KeywordAbility.ofSimpleName?` parses `"deathtouch"` to
`some Keyword.deathtouch`. -/
theorem ofSimpleName?_deathtouch :
    KeywordAbility.ofSimpleName? "deathtouch" = some Keyword.deathtouch := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "deathtouch".trimAscii.copy = "deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws "deathtouch" (by decide)
  have hlow : "deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.deathtouch_ofName?]
  rfl

/-- CR 702.2a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Deathtouch"` to
`some Keyword.deathtouch`. -/
theorem ofSimpleName?_deathtouch_title :
    KeywordAbility.ofSimpleName? "Deathtouch" = some Keyword.deathtouch := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Deathtouch".trimAscii.copy = "Deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws "Deathtouch" (by decide)
  have hlow : "Deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.deathtouch_ofName?]
  rfl

/-- CR 702.2a: `Keyword.deathtouch` matches the simple keyword tag `.simple sk` if and only if
`sk = .deathtouch`. -/
theorem matchesTag_deathtouch_simple_iff (sk : SimpleKeyword) :
    Keyword.deathtouch.matchesTag (.simple sk) = true ↔ sk = .deathtouch :=
  matchesTag_simple_simple_iff .deathtouch sk

/-- CR 702.2a: `Keyword.deathtouch` never matches any parameterized keyword tag. -/
theorem matchesTag_deathtouch_param (pt : ParamKeywordTag) :
    Keyword.deathtouch.matchesTag (.param pt) = false :=
  matchesTag_simple_param .deathtouch (by decide) pt

/-- CR 702.2a: Deathtouch is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_deathtouch_empty :
    KeywordAbility.expand Keyword.deathtouch = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.2a: Layer-3 text-changing effects neither add nor remove deathtouch
from any keyword array. -/
theorem hasDeathtouch_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasDeathtouch ks :=
  hasSimple_applyTextChanges .deathtouch tcs ks

/-- CR 612.2 / 613.1c / 702.2a: Layer-3 text-changing effects preserve the exact number of
deathtouch instances in any keyword array. -/
theorem countSimple_applyTextChanges_deathtouch (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .deathtouch =
      KeywordAbility.countSimple ks .deathtouch :=
  countSimple_applyTextChanges .deathtouch tcs ks

/-! ### 2. CR 702.2f — Redundancy & Deduplication of Multiple Deathtouch Instances -/

/-- CR 702.2f: Multiple instances of deathtouch on the same object are redundant. -/
theorem deathtouch_not_cumulative : Keyword.deathtouch.isCumulative = false := rfl

/-- `KeywordAbility.hasDeathtouch ks = true` if and only if `Keyword.deathtouch ∈ ks`. -/
theorem hasDeathtouch_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch ks = true ↔ Keyword.deathtouch ∈ ks :=
  hasSimple_iff_mem .deathtouch ks

/-- `0 < KeywordAbility.countSimple ks .deathtouch` if and only if
`KeywordAbility.hasDeathtouch ks = true`. -/
theorem countSimple_deathtouch_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .deathtouch ↔
      KeywordAbility.hasDeathtouch ks = true :=
  countSimple_pos_iff .deathtouch ks

/-- CR 702.2f: Adding `Keyword.deathtouch` to a keyword array that already has deathtouch is a
no-op. -/
theorem add_deathtouch_of_hasDeathtouch {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDeathtouch ks = true) :
    KeywordAbility.add ks Keyword.deathtouch = ks :=
  add_simple_of_hasSimple .deathtouch rfl h

/-- Adding `Keyword.deathtouch` guarantees `hasDeathtouch = true`. -/
theorem add_deathtouch_hasDeathtouch (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (KeywordAbility.add ks Keyword.deathtouch) = true :=
  add_simple_hasSimple .deathtouch rfl ks

/-- Adding any keyword `k` yields `hasDeathtouch = true` iff `ks` already had deathtouch or
`k = Keyword.deathtouch`. -/
theorem add_hasDeathtouch_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDeathtouch (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasDeathtouch ks = true ∨ k = Keyword.deathtouch :=
  add_hasSimple_iff .deathtouch ks k

/-- CR 702.2f: Merging two deathtouch instances deduplicates to a single instance. -/
theorem merge_deathtouch_dup :
    KeywordAbility.merge #[Keyword.deathtouch] #[Keyword.deathtouch] =
      #[Keyword.deathtouch] :=
  merge_simple_dup .deathtouch rfl

/-- CR 702.2f: Merging `#[Keyword.deathtouch]` into an array that already has deathtouch is a
no-op. -/
theorem merge_deathtouch_of_hasDeathtouch {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDeathtouch ks = true) :
    KeywordAbility.merge ks #[Keyword.deathtouch] = ks :=
  merge_simple_of_hasSimple .deathtouch rfl h

/-- Merging two keyword arrays has deathtouch iff either input array has deathtouch. -/
theorem merge_hasDeathtouch_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasDeathtouch a = true ∨ KeywordAbility.hasDeathtouch b = true :=
  merge_hasSimple_iff .deathtouch a b

/-- CR 702.2f: Adding `Keyword.deathtouch` to an array with at most one deathtouch instance
produces exactly one deathtouch instance (never two). -/
theorem countSimple_add_deathtouch_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .deathtouch ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.deathtouch) .deathtouch = 1 :=
  countSimple_add_simple_of_le_one .deathtouch rfl hle

/-- CR 702.2f: Adding any keyword `k` to an array with at most one deathtouch instance preserves
`countSimple ... .deathtouch ≤ 1`. -/
theorem countSimple_add_deathtouch_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .deathtouch ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .deathtouch ≤ 1 :=
  countSimple_add_le_one .deathtouch rfl ks k hle

/-- CR 702.2f: Merging any keyword array `b` (even containing repeated deathtouch entries) into
an array `a` with at most one deathtouch instance never exceeds one deathtouch instance. -/
theorem countSimple_merge_deathtouch_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .deathtouch ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .deathtouch ≤ 1 :=
  countSimple_merge_le_one .deathtouch rfl a b hle

/-- `KeywordAbility.mergeAll kss` has deathtouch iff some input array in `kss` has deathtouch. -/
theorem mergeAll_hasDeathtouch_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasDeathtouch (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasDeathtouch ks = true :=
  mergeAll_hasSimple_iff .deathtouch kss

/-- CR 702.2f: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.deathtouch` instance, regardless of how many deathtouch entries appear across `kss`. -/
theorem countSimple_mergeAll_deathtouch_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .deathtouch ≤ 1 :=
  countSimple_mergeAll_le_one .deathtouch rfl kss

end KeywordAbility

namespace EventObject

/-- CR 702.2a / 113.7a: `EventObject.hasDeathtouch o` agrees with
`o.hasSimpleKeyword .deathtouch`. -/
theorem hasDeathtouch_eq_hasSimpleKeyword (o : EventObject) :
    o.hasDeathtouch = o.hasSimpleKeyword .deathtouch := rfl

/-- CR 702.2a / 113.7a: `EventObject.hasSimpleKeyword o .deathtouch` agrees with
`KeywordAbility.hasDeathtouch` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_deathtouch_eq_hasDeathtouch (o : EventObject) :
    o.hasSimpleKeyword .deathtouch = KeywordAbility.hasDeathtouch o.keywords := rfl

/-- CR 702.2a / 113.7a: `EventObject.hasDeathtouch o = true` if and only if
`Keyword.deathtouch ∈ o.keywords`. -/
theorem hasDeathtouch_iff_mem (o : EventObject) :
    o.hasDeathtouch = true ↔ Keyword.deathtouch ∈ o.keywords :=
  KeywordAbility.hasSimple_iff_mem .deathtouch o.keywords

end EventObject

/-! ### 3. CR 122.1b — Deathtouch Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.2a: Canonical Oracle name of `CounterKind.deathtouch`. -/
theorem deathtouch_oracleName :
    CounterKind.deathtouch.oracleName = "deathtouch" := rfl

/-- CR 122.1b / 702.2a: A deathtouch counter grants `Keyword.deathtouch`. -/
theorem deathtouch_grantedKeyword? :
    CounterKind.deathtouch.grantedKeyword? = some Keyword.deathtouch := rfl

/-- CR 122.1b: Only `CounterKind.deathtouch` grants `Keyword.deathtouch` among all counter
kinds. -/
theorem grantedKeyword?_eq_deathtouch_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.deathtouch ↔ k = .deathtouch := by
  cases k <;> simp [grantedKeyword?, Keyword.deathtouch]

/-- CR 122.1b: `(.deathtouch, Keyword.deathtouch)` is present in
`CounterKind.keywordCounters`. -/
theorem deathtouch_mem_keywordCounters :
    (CounterKind.deathtouch, Keyword.deathtouch) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.deathtouch]

end CounterKind

namespace Game

/-- CR 122.1b / 702.2a: `keywordCounterAbilities o` grants `Keyword.deathtouch` if and only if
`o` has at least one deathtouch counter. -/
theorem keywordCounterAbilities_hasDeathtouch_iff (o : GameObject) :
    KeywordAbility.hasDeathtouch (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .deathtouch :=
  keywordCounterAbilities_hasSimple_iff .deathtouch .deathtouch rfl
    CounterKind.grantedKeyword?_eq_deathtouch_iff CounterKind.deathtouch_mem_keywordCounters o

/-- CR 122.1b / 702.2f: Regardless of how many deathtouch counters are on `o`,
`keywordCounterAbilities o` contains `1` deathtouch instance when `o` has at least one
deathtouch counter and `0` otherwise. -/
theorem keywordCounterAbilities_deathtouch_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .deathtouch =
      if 0 < o.status.counterCount .deathtouch then 1 else 0 :=
  keywordCounterAbilities_countSimple_of_counter .deathtouch .deathtouch rfl
    CounterKind.grantedKeyword?_eq_deathtouch_iff CounterKind.deathtouch_mem_keywordCounters o

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.2a,d,f / 702.178b / 708.2a — Layer 6 -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies `Keyword.deathtouch` as
battlefield-only for off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`).
Printed/copied deathtouch on non-battlefield objects is preserved separately by
`baseKeywordsWithCounters` and `mkLayer6InitState` (CR 702.2d). -/
theorem keywordFunctionsInZone_deathtouch (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.deathtouch = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.2a: Any multiplicity of `Keyword.deathtouch` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_deathtouch_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.deathtouch) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .deathtouch) rfl n

theorem hasDeathtouch_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDeathtouch (a.push k) =
      (KeywordAbility.hasDeathtouch a || (k == Keyword.deathtouch)) := by
  rw [hasDeathtouch_eq_any_list, hasDeathtouch_eq_any_list, Array.toList_push,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.deathtouch`. -/
theorem resolveProtectionKeywords_hasDeathtouch (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasDeathtouch (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasDeathtouch ks :=
  resolveProtectionKeywords_hasSimple .deathtouch src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.deathtouch`. -/
theorem resolveProtectionKeywords_countSimple_deathtouch (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .deathtouch =
      KeywordAbility.countSimple ks .deathtouch :=
  resolveProtectionKeywords_countSimple .deathtouch src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.2a,e: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded deathtouch status. -/
theorem baseKeywordsWithCounters_lki_hasDeathtouch (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasDeathtouch (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDeathtouch o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .deathtouch g o hlki

/-- CR 708.2a / 122.1b / 702.2a: A face-down masked non-LKI object has no printed deathtouch in
`baseKeywordsWithCounters`; it has deathtouch there iff it has a deathtouch counter. -/
theorem baseKeywordsWithCounters_faceDown_hasDeathtouch_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasDeathtouch (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .deathtouch :=
  baseKeywordsWithCounters_faceDown_hasSimple_of_counter .deathtouch .deathtouch rfl
    CounterKind.grantedKeyword?_eq_deathtouch_iff CounterKind.deathtouch_mem_keywordCounters g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.2a,d: A face-up non-LKI object in ANY zone (`o.zone`
unconstrained) has deathtouch in `baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base
card has deathtouch or it has a deathtouch counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasDeathtouch_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasDeathtouch (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasDeathtouch (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .deathtouch :=
  baseKeywordsWithCounters_faceUp_hasSimple_of_counter .deathtouch .deathtouch rfl
    CounterKind.grantedKeyword?_eq_deathtouch_iff CounterKind.deathtouch_mem_keywordCounters g o hlki hfd

/-- CR 113.7a / 702.2a,e: On an LKI snapshot, `Game.hasDeathtouch` evaluates directly to
`KeywordAbility.hasDeathtouch o.printed.keywords`. -/
theorem hasDeathtouch_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasDeathtouch o = KeywordAbility.hasDeathtouch o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .deathtouch g o hlki

/-- CR 613.1f / 702.2a: `"loses all abilities"` (`AbilityRemoval.all`) removes deathtouch. -/
theorem applyLayer6Removal_all_hasDeathtouch (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasDeathtouch (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .deathtouch trackKw isOnBf st

/-- CR 613.1f / 702.2a: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
deathtouch unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_deathtouch (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasDeathtouch st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .deathtouch (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.2a: `"loses [keywords]"` removes deathtouch when
`Keyword.deathtouch ∈ ks`. -/
theorem applyLayer6Removal_loseDeathtouch_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.deathtouch ∈ ks) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .deathtouch isOnBf ks st hmem

/-- CR 613.1f / 702.2a: `"loses [keywords]"` leaves deathtouch untouched when
`Keyword.deathtouch ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_deathtouch (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.deathtouch ∉ ks) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasDeathtouch st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .deathtouch trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.2f: Layer-6 ability removals never increase the count of deathtouch
instances. -/
theorem applyLayer6Removal_countSimple_deathtouch_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .deathtouch ≤
      KeywordAbility.countSimple st.kw .deathtouch :=
  applyLayer6Removal_countSimple_le .deathtouch trackKw isOnBf rem st

/-- CR 613.1f / 702.2a: Any Layer-6 entry whose `addKw` contains deathtouch grants deathtouch
to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasDeathtouch_of_addDeathtouch (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasDeathtouch e.addKw = true) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .deathtouch mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.2f: Applying any Layer-6 entry preserves the single-instance deathtouch
bound `countSimple ... .deathtouch ≤ 1`. -/
theorem applyLayer6Entry_countSimple_deathtouch_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .deathtouch ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .deathtouch ≤ 1 :=
  applyLayer6Entry_countSimple_le_one .deathtouch rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.2a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasDeathtouch`. -/
theorem evalLayer6Fast_hasDeathtouch_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasDeathtouch (g.evalLayer6Fast o).kw =
      KeywordAbility.hasDeathtouch (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasDeathtouch (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed deathtouch. -/
theorem mkLayer6InitState_masked_hasDeathtouch (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDeathtouch
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .deathtouch mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.2a,d: For any unmasked, unstripped object in ANY zone (`o.zone`
unconstrained), `mkLayer6InitState` preserves `KeywordAbility.hasDeathtouch bc.keywords` when
tracking keywords (`trackKw = true`), regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasDeathtouch (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDeathtouch
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasDeathtouch bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasDeathtouch]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasDeathtouch_applyTextChanges]

/-- CR 613.1f / 702.2f: `mkLayer6InitState` produces at most as many deathtouch instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_deathtouch_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .deathtouch ≤
      KeywordAbility.countSimple bc.keywords .deathtouch :=
  mkLayer6InitState_countSimple_le .deathtouch mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.2f: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of deathtouch instances. -/
theorem finalizeLayer6State_countSimple_deathtouch_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .deathtouch ≤
      KeywordAbility.countSimple st.kw .deathtouch :=
  finalizeLayer6State_countSimple_le .deathtouch g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.2f: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .deathtouch ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_deathtouch_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .deathtouch ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .deathtouch ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .deathtouch rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.2f: `runLayer6Entries` preserves `countSimple ... .deathtouch ≤ 1` whenever
`initState` has at most one deathtouch instance and `finalize` does not increase deathtouch
count. -/
theorem runLayer6Entries_countSimple_deathtouch_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .deathtouch ≤
      KeywordAbility.countSimple s.kw .deathtouch)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .deathtouch ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .deathtouch ≤ 1 :=
  runLayer6Entries_countSimple_le_one .deathtouch rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.2f: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
deathtouch instance on any object whose base card (or LKI snapshot) has at most one printed
deathtouch instance (`hle`), regardless of deathtouch counters, Auras, Equipment, static
abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_deathtouch_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .deathtouch ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .deathtouch rfl g needStaticsTs mode fuel o hle

/-- CR 702.2f / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.deathtouch`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed deathtouch
instance (`hle`). -/
theorem evalLayer6Fast_deathtouch_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .deathtouch ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .deathtouch rfl g o hle

/-- CR 702.2f / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.deathtouch`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed deathtouch
instance (`hle`). -/
theorem evalLayer6_deathtouch_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .deathtouch ≤ 1 :=
  evalLayer6_countSimple_le_one .deathtouch rfl g o hle

/-- CR 702.2f / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.deathtouch`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed deathtouch
instance (`hle`). -/
theorem currentKeywords_deathtouch_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .deathtouch ≤ 1 :=
  currentKeywords_countSimple_le_one .deathtouch rfl g o hle

/-- CR 702.2f / 613.1f: Exact deathtouch-instance count in `Game.currentKeywords g o` (`1` if
`g.hasDeathtouch o = true` and `0` if `g.hasDeathtouch o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed deathtouch instance (`hle`). -/
theorem currentKeywords_deathtouch_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .deathtouch =
      if g.hasDeathtouch o then 1 else 0 :=
  currentKeywords_countSimple .deathtouch rfl g o hle

end Game
end Mtg.Engine
