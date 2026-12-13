import Mtg.Engine.Game.Layers.Layer56
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.12 Indestructible AST, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesIndestructibleLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.12 (Indestructible)** (`Game/Layers/Layer56.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.12a** (AST, canonical name, `SimpleKeyword.ofName?`, `KeywordAbility.ofSimpleName?`,
  tag matching, empty `KeywordAbility.expand`, zero expanded triggers, Layer-3 text-change
  invariance, and `EventObject.hasSimpleKeyword ... .indestructible` LKI consistency)
- **CR 702.12c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... .indestructible ≤ 1`,
  and `currentKeywords_indestructible_count_le_one` / `currentKeywords_indestructible_count`)
- **CR 122.1b** (indestructible keyword counters and single-instance deduplication)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, `hasIndestructible_lkiSnapshot`,
  `mkLayer6InitState`, `applyLayer6Removal` including `AbilityRemoval.loseIndestructible`,
  `applyLayer6Entry`, `finalizeLayer6State`, `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6`
  agreement, and `untilEotLosesIndestructible`).

Re-exported by `Mtg.Engine.Proofs.RulesIndestructible`, which adds destroy prevention, SBA
creature-victim selection, and lethal-damage independence theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.indestructible` -/

private theorem countSimple_indestructible_eq_zero_of_not_hasIndestructible
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIndestructible ks = false) :
    KeywordAbility.countSimple ks .indestructible = 0 :=
  KeywordAbility.countSimple_eq_zero_of_not_hasSimple .indestructible h

/-! ### 1. CR 702.12a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.12a: Canonical Oracle text name of `SimpleKeyword.indestructible`. -/
theorem indestructible_oracleName :
    SimpleKeyword.indestructible.oracleName = "indestructible" := rfl

/-- CR 702.12a: `SimpleKeyword.indestructible` belongs to `SimpleKeyword.all`. -/
theorem indestructible_mem_all : SimpleKeyword.indestructible ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.12a: `SimpleKeyword.ofName?` parses `"indestructible"` to `some .indestructible`. -/
theorem indestructible_ofName? :
    SimpleKeyword.ofName? "indestructible" = some .indestructible := by
  unfold SimpleKeyword.ofName?
  have htr : "indestructible".trimAscii.copy = "indestructible" :=
    trimAscii_copy_eq_self_of_no_ws "indestructible" (by decide)
  have hlow : "indestructible".map Char.toLower = "indestructible" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.12a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Indestructible"` to
`some .indestructible`. -/
theorem indestructible_ofName?_title :
    SimpleKeyword.ofName? "Indestructible" = some .indestructible := by
  unfold SimpleKeyword.ofName?
  have htr : "Indestructible".trimAscii.copy = "Indestructible" :=
    trimAscii_copy_eq_self_of_no_ws "Indestructible" (by decide)
  have hlow : "Indestructible".map Char.toLower = "indestructible" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.12c: Multiple instances of indestructible on the same permanent are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem indestructible_not_cumulative :
    SimpleKeyword.indestructible.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.12a: Layer-3 text-changing effects leave `Keyword.indestructible`
unchanged. -/
theorem applyTextChanges_indestructible (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.indestructible = Keyword.indestructible :=
  applyTextChanges_simple .indestructible tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.12a: `KeywordAbility.ofSimpleName?` parses `"indestructible"` to
`some Keyword.indestructible`. -/
theorem ofSimpleName?_indestructible :
    KeywordAbility.ofSimpleName? "indestructible" = some Keyword.indestructible := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "indestructible".trimAscii.copy = "indestructible" :=
    trimAscii_copy_eq_self_of_no_ws "indestructible" (by decide)
  have hlow : "indestructible".map Char.toLower = "indestructible" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.indestructible_ofName?]
  rfl

/-- CR 702.12a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Indestructible"`
to `some Keyword.indestructible`. -/
theorem ofSimpleName?_indestructible_title :
    KeywordAbility.ofSimpleName? "Indestructible" = some Keyword.indestructible := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Indestructible".trimAscii.copy = "Indestructible" :=
    trimAscii_copy_eq_self_of_no_ws "Indestructible" (by decide)
  have hlow : "Indestructible".map Char.toLower = "indestructible" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.indestructible_ofName?]
  rfl

/-- CR 702.12a: `Keyword.indestructible` matches the simple keyword tag `.simple sk` if and only
if `sk = .indestructible`. -/
theorem matchesTag_indestructible_simple_iff (sk : SimpleKeyword) :
    Keyword.indestructible.matchesTag (.simple sk) = true ↔ sk = .indestructible :=
  matchesTag_simple_simple_iff .indestructible sk

/-- CR 702.12a: `Keyword.indestructible` never matches any parameterized keyword tag. -/
theorem matchesTag_indestructible_param (pt : ParamKeywordTag) :
    Keyword.indestructible.matchesTag (.param pt) = false :=
  matchesTag_simple_param .indestructible (by decide) pt

/-- CR 702.12a: Indestructible is a static ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_indestructible_empty :
    KeywordAbility.expand Keyword.indestructible = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.12a: Layer-3 text-changing effects neither add nor remove
indestructible from any keyword array. -/
theorem hasIndestructible_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasIndestructible (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasIndestructible ks :=
  hasSimple_applyTextChanges .indestructible tcs ks

/-- CR 612.2 / 613.1c / 702.12a: Layer-3 text-changing effects preserve the exact number of
indestructible instances in any keyword array. -/
theorem countSimple_applyTextChanges_indestructible (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .indestructible =
      KeywordAbility.countSimple ks .indestructible :=
  countSimple_applyTextChanges .indestructible tcs ks

/-! ### 2. CR 702.12c — Redundancy & Deduplication of Multiple Indestructible Instances -/

/-- CR 702.12c: Multiple instances of indestructible on the same permanent are redundant. -/
theorem indestructible_not_cumulative : Keyword.indestructible.isCumulative = false := rfl

/-- `KeywordAbility.hasIndestructible ks = true` if and only if
`Keyword.indestructible ∈ ks`. -/
theorem hasIndestructible_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasIndestructible ks = true ↔ Keyword.indestructible ∈ ks :=
  hasSimple_iff_mem .indestructible ks

/-- `0 < KeywordAbility.countSimple ks .indestructible` if and only if
`KeywordAbility.hasIndestructible ks = true`. -/
theorem countSimple_indestructible_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .indestructible ↔
      KeywordAbility.hasIndestructible ks = true :=
  countSimple_pos_iff .indestructible ks

/-- CR 702.12c: Adding `Keyword.indestructible` to a keyword array that already has
indestructible is a no-op. -/
theorem add_indestructible_of_hasIndestructible {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIndestructible ks = true) :
    KeywordAbility.add ks Keyword.indestructible = ks :=
  add_simple_of_hasSimple .indestructible rfl h

/-- Adding `Keyword.indestructible` guarantees `hasIndestructible = true`. -/
theorem add_indestructible_hasIndestructible (ks : Array KeywordAbility) :
    KeywordAbility.hasIndestructible (KeywordAbility.add ks Keyword.indestructible) = true :=
  add_simple_hasSimple .indestructible rfl ks

/-- Adding any keyword `k` yields `hasIndestructible = true` iff `ks` already had
indestructible or `k = Keyword.indestructible`. -/
theorem add_hasIndestructible_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasIndestructible (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasIndestructible ks = true ∨ k = Keyword.indestructible :=
  add_hasSimple_iff .indestructible ks k

/-- CR 702.12c: Merging two indestructible instances deduplicates to a single instance. -/
theorem merge_indestructible_dup :
    KeywordAbility.merge #[Keyword.indestructible] #[Keyword.indestructible] =
      #[Keyword.indestructible] :=
  merge_simple_dup .indestructible rfl

/-- CR 702.12c: Merging `#[Keyword.indestructible]` into an array that already has
indestructible is a no-op. -/
theorem merge_indestructible_of_hasIndestructible {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIndestructible ks = true) :
    KeywordAbility.merge ks #[Keyword.indestructible] = ks :=
  merge_simple_of_hasSimple .indestructible rfl h

/-- Merging two keyword arrays has indestructible iff either input array has indestructible. -/
theorem merge_hasIndestructible_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasIndestructible (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasIndestructible a = true ∨ KeywordAbility.hasIndestructible b = true :=
  merge_hasSimple_iff .indestructible a b

/-- CR 702.12c: Adding `Keyword.indestructible` to an array with at most one indestructible
instance produces exactly one indestructible instance (never two). -/
theorem countSimple_add_indestructible_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .indestructible ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.indestructible) .indestructible =
      1 :=
  countSimple_add_simple_of_le_one .indestructible rfl hle

/-- CR 702.12c: Adding any keyword `k` to an array with at most one indestructible instance
preserves `countSimple ... .indestructible ≤ 1`. -/
theorem countSimple_add_indestructible_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .indestructible ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .indestructible ≤ 1 :=
  countSimple_add_le_one .indestructible rfl ks k hle

/-- CR 702.12c: Merging any keyword array `b` (even containing repeated indestructible entries)
into an array `a` with at most one indestructible instance never exceeds one indestructible
instance. -/
theorem countSimple_merge_indestructible_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .indestructible ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .indestructible ≤ 1 :=
  countSimple_merge_le_one .indestructible rfl a b hle

/-- `KeywordAbility.mergeAll kss` has indestructible iff some input array in `kss` has
indestructible. -/
theorem mergeAll_hasIndestructible_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasIndestructible (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasIndestructible ks = true :=
  mergeAll_hasSimple_iff .indestructible kss

/-- CR 702.12c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.indestructible` instance, regardless of how many indestructible entries appear across
`kss`. -/
theorem countSimple_mergeAll_indestructible_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .indestructible ≤ 1 :=
  countSimple_mergeAll_le_one .indestructible rfl kss

end KeywordAbility

namespace EventObject

/-- CR 702.12a / 113.7a: `EventObject.hasSimpleKeyword o .indestructible` agrees with
`KeywordAbility.hasIndestructible` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_indestructible_eq_hasIndestructible (o : EventObject) :
    o.hasSimpleKeyword .indestructible = KeywordAbility.hasIndestructible o.keywords := rfl

/-- CR 702.12a / 113.7a: `EventObject.hasSimpleKeyword o .indestructible = true` if and only
if `Keyword.indestructible ∈ o.keywords`. -/
theorem hasSimpleKeyword_indestructible_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .indestructible = true ↔ Keyword.indestructible ∈ o.keywords :=
  KeywordAbility.hasIndestructible_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Indestructible Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.12a: Canonical Oracle name of `CounterKind.indestructible`. -/
theorem indestructible_oracleName :
    CounterKind.indestructible.oracleName = "indestructible" := rfl

/-- CR 122.1b / 702.12a: An indestructible counter grants `Keyword.indestructible`. -/
theorem indestructible_grantedKeyword? :
    CounterKind.indestructible.grantedKeyword? = some Keyword.indestructible := rfl

/-- CR 122.1b: Only `CounterKind.indestructible` grants `Keyword.indestructible` among all
counter kinds. -/
theorem grantedKeyword?_eq_indestructible_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.indestructible ↔ k = .indestructible := by
  cases k <;> simp [grantedKeyword?, Keyword.indestructible]

/-- CR 122.1b: `(.indestructible, Keyword.indestructible)` is present in
`CounterKind.keywordCounters`. -/
theorem indestructible_mem_keywordCounters :
    (CounterKind.indestructible, Keyword.indestructible) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.indestructible]

end CounterKind

namespace Game

/-- CR 122.1b / 702.12a: `keywordCounterAbilities o` grants `Keyword.indestructible` if and
only if `o` has at least one indestructible counter. -/
theorem keywordCounterAbilities_hasIndestructible_iff (o : GameObject) :
    KeywordAbility.hasIndestructible (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .indestructible :=
  keywordCounterAbilities_hasSimple_iff .indestructible .indestructible rfl
    CounterKind.grantedKeyword?_eq_indestructible_iff CounterKind.indestructible_mem_keywordCounters o

/-- CR 122.1b / 702.12a: Equivalent formulation via `Status.indestructibleCounters`. -/
theorem keywordCounterAbilities_hasIndestructible_iff_indestructibleCounters (o : GameObject) :
    KeywordAbility.hasIndestructible (keywordCounterAbilities o) = true ↔
      0 < o.status.indestructibleCounters :=
  keywordCounterAbilities_hasIndestructible_iff o

/-- CR 122.1b / 702.12c: Regardless of how many indestructible counters are on `o`,
`keywordCounterAbilities o` contains `1` indestructible instance when `o` has at least one
indestructible counter and `0` otherwise. -/
theorem keywordCounterAbilities_indestructible_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .indestructible =
      if 0 < o.status.counterCount .indestructible then 1 else 0 :=
  keywordCounterAbilities_countSimple_of_counter .indestructible .indestructible rfl
    CounterKind.grantedKeyword?_eq_indestructible_iff CounterKind.indestructible_mem_keywordCounters o

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.12a: Indestructible functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_indestructible (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.indestructible = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.12a: Any multiplicity of `Keyword.indestructible` expands to zero triggered abilities
in `expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_indestructible_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.indestructible) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .indestructible) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.indestructible`. -/
theorem resolveProtectionKeywords_hasIndestructible (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasIndestructible (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasIndestructible ks :=
  resolveProtectionKeywords_hasSimple .indestructible src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.indestructible`. -/
theorem resolveProtectionKeywords_countSimple_indestructible (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .indestructible =
      KeywordAbility.countSimple ks .indestructible :=
  resolveProtectionKeywords_countSimple .indestructible src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.12a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded indestructible status. -/
theorem baseKeywordsWithCounters_lki_hasIndestructible (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasIndestructible (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasIndestructible o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .indestructible g o hlki

/-- CR 708.2a / 122.1b / 702.12a: A face-down masked non-LKI object has no printed
indestructible in `baseKeywordsWithCounters`; it has indestructible there iff it has an
indestructible counter. -/
theorem baseKeywordsWithCounters_faceDown_hasIndestructible_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasIndestructible (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .indestructible :=
  baseKeywordsWithCounters_faceDown_hasSimple_of_counter .indestructible .indestructible rfl
    CounterKind.grantedKeyword?_eq_indestructible_iff CounterKind.indestructible_mem_keywordCounters g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.12a: A face-up non-LKI object has indestructible in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has indestructible or it
has an indestructible counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasIndestructible_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasIndestructible (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasIndestructible (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .indestructible :=
  baseKeywordsWithCounters_faceUp_hasSimple_of_counter .indestructible .indestructible rfl
    CounterKind.grantedKeyword?_eq_indestructible_iff CounterKind.indestructible_mem_keywordCounters g o hlki hfd

/-- CR 113.7a / 702.12a: On an LKI snapshot, `Game.hasIndestructible` evaluates directly to
`KeywordAbility.hasIndestructible o.printed.keywords`. -/
theorem hasIndestructible_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasIndestructible o = KeywordAbility.hasIndestructible o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .indestructible g o hlki

/-- CR 613.1f / 702.12a: `"loses all abilities"` (`AbilityRemoval.all`) removes
indestructible. -/
theorem applyLayer6Removal_all_hasIndestructible (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasIndestructible (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .indestructible trackKw isOnBf st

/-- CR 613.1f / 702.12a: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) removes
all indestructible instances on a battlefield permanent when `trackKw = true`. -/
theorem applyLayer6Removal_loseIndestructible_hasIndestructible (st : Layer6State) :
    KeywordAbility.hasIndestructible
        (applyLayer6Removal true true .loseIndestructible st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [Bool.and_self, ↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hind
  rw [KeywordAbility.hasIndestructible_iff_mem, Array.mem_filter] at hind
  exact Bool.noConfusion hind.2

/-- CR 613.1f / 702.12a: `"loses indestructible"` reduces the indestructible count to `0` on a
battlefield permanent when `trackKw = true`. -/
theorem applyLayer6Removal_loseIndestructible_countSimple_zero (st : Layer6State) :
    KeywordAbility.countSimple
        (applyLayer6Removal true true .loseIndestructible st).kw .indestructible = 0 :=
  countSimple_indestructible_eq_zero_of_not_hasIndestructible
    (applyLayer6Removal_loseIndestructible_hasIndestructible st)

/-- CR 613.1f / 702.12a: In `applyLayer6Removal`, `AbilityRemoval.loseIndestructible` leaves
`Layer6State` untouched when `isOnBf = false`. -/
theorem applyLayer6Removal_loseIndestructible_offBattlefield (trackKw : Bool)
    (st : Layer6State) :
    applyLayer6Removal trackKw false .loseIndestructible st = st := by
  simp [applyLayer6Removal]

/-- CR 613.1f / 702.12a: `"loses indestructible"` leaves `Layer6State` untouched when
`trackKw = false`. -/
theorem applyLayer6Removal_loseIndestructible_noTrackKw (isOnBf : Bool) (st : Layer6State) :
    applyLayer6Removal false isOnBf .loseIndestructible st = st := by
  simp [applyLayer6Removal]

/-- CR 613.1f / 702.12a: `"loses [keywords]"` removes indestructible when
`Keyword.indestructible ∈ ks`. -/
theorem applyLayer6Removal_loseIndestructible_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.indestructible ∈ ks) :
    KeywordAbility.hasIndestructible
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hind
  rw [KeywordAbility.hasIndestructible_iff_mem, Array.mem_filter] at hind
  rcases hind with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.indestructible (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.12a: `"loses [keywords]"` leaves indestructible untouched when
`Keyword.indestructible ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_indestructible (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.indestructible ∉ ks) :
    KeywordAbility.hasIndestructible
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasIndestructible st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .indestructible trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.12c: Layer-6 ability removals never increase the count of indestructible
instances. -/
theorem applyLayer6Removal_countSimple_indestructible_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .indestructible ≤
      KeywordAbility.countSimple st.kw .indestructible :=
  applyLayer6Removal_countSimple_le .indestructible trackKw isOnBf rem st

/-- CR 613.1f / 702.12a: Any Layer-6 entry whose `addKw` contains indestructible grants
indestructible to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full`
modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasIndestructible_of_addIndestructible (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasIndestructible e.addKw = true) :
    KeywordAbility.hasIndestructible
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .indestructible mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.12c: Applying any Layer-6 entry preserves the single-instance
indestructible bound `countSimple ... .indestructible ≤ 1`. -/
theorem applyLayer6Entry_countSimple_indestructible_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .indestructible ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .indestructible ≤ 1 :=
  applyLayer6Entry_countSimple_le_one .indestructible rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.12a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasIndestructible`. -/
theorem evalLayer6Fast_hasIndestructible_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasIndestructible (g.evalLayer6Fast o).kw =
      KeywordAbility.hasIndestructible (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasIndestructible (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed indestructible. -/
theorem mkLayer6InitState_masked_hasIndestructible (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasIndestructible
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .indestructible mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.12c: `mkLayer6InitState` produces at most as many indestructible instances
as the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_indestructible_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .indestructible ≤
      KeywordAbility.countSimple bc.keywords .indestructible :=
  mkLayer6InitState_countSimple_le .indestructible mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.12c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of indestructible instances. -/
theorem finalizeLayer6State_countSimple_indestructible_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .indestructible ≤
      KeywordAbility.countSimple st.kw .indestructible :=
  finalizeLayer6State_countSimple_le .indestructible g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.12c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .indestructible ≤ 1` across arbitrary numbers of grants, counters,
and removals. -/
theorem evalLayer6Loop_countSimple_indestructible_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .indestructible ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .indestructible ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .indestructible rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.12c: `runLayer6Entries` preserves `countSimple ... .indestructible ≤ 1`
whenever `initState` has at most one indestructible instance and `finalize` does not increase
indestructible count. -/
theorem runLayer6Entries_countSimple_indestructible_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .indestructible ≤
      KeywordAbility.countSimple s.kw .indestructible)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .indestructible ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .indestructible ≤ 1 :=
  runLayer6Entries_countSimple_le_one .indestructible rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.12c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
indestructible instance on any object whose base card (or LKI snapshot) has at most one printed
indestructible instance (`hle`), regardless of indestructible counters, Auras, Equipment,
static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_indestructible_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .indestructible ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .indestructible ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .indestructible rfl g needStaticsTs mode fuel o hle

/-- CR 702.12c / 613.1f: `Game.evalLayer6Fast g o` contains at most one
`Keyword.indestructible` instance whenever `o`'s base card (or LKI snapshot) has at most one
printed indestructible instance (`hle`). -/
theorem evalLayer6Fast_indestructible_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .indestructible ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .indestructible ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .indestructible rfl g o hle

/-- CR 702.12c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.indestructible`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed indestructible
instance (`hle`). -/
theorem evalLayer6_indestructible_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .indestructible ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .indestructible ≤ 1 :=
  evalLayer6_countSimple_le_one .indestructible rfl g o hle

/-- CR 702.12c / 613.1f: `Game.currentKeywords g o` contains at most one
`Keyword.indestructible` instance whenever `o`'s base card (or LKI snapshot) has at most one
printed indestructible instance (`hle`). -/
theorem currentKeywords_indestructible_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .indestructible ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .indestructible ≤ 1 :=
  currentKeywords_countSimple_le_one .indestructible rfl g o hle

/-- CR 702.12c / 613.1f: Exact indestructible-instance count in `Game.currentKeywords g o`
(`1` if `g.hasIndestructible o = true` and `0` if `g.hasIndestructible o = false`) whenever
`o`'s base card (or LKI snapshot) has at most one printed indestructible instance (`hle`). -/
theorem currentKeywords_indestructible_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .indestructible ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .indestructible =
      if g.hasIndestructible o then 1 else 0 :=
  currentKeywords_countSimple .indestructible rfl g o hle

/-- CR 613.1f / 702.12a: With no active continuous effects, `untilEotLosesIndestructible` is
`false`. -/
theorem untilEotLosesIndestructible_false_of_empty_effects (g : Game) (o : GameObject)
    (hempty : g.activeEffects = #[]) :
    g.untilEotLosesIndestructible o = false := by
  simp [untilEotLosesIndestructible, hempty]

/-- CR 613.1f / 702.12a: An active object-scoped `.loseIndestructible` effect targeting `o.id`
makes `untilEotLosesIndestructible g o = true`. -/
theorem untilEotLosesIndestructible_of_loseIndestructible_effect (g : Game) (o : GameObject)
    (eid : EffectId) (ids : Array ObjectId) (add : AbilitySet) (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.layered (.objects ids) (.abilities add .loseIndestructible) d)
      ∈ g.activeEffects)
    (hid : ids.contains o.id = true)
    (hdur : g.durationActive d = true) :
    g.untilEotLosesIndestructible o = true := by
  unfold untilEotLosesIndestructible
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨(eid, .layered (.objects ids) (.abilities add .loseIndestructible) d),
    Array.mem_toList_iff.mpr hmem, by simp [hid, hdur]⟩

/-- CR 613.1f / 702.12a: An active object-scoped `.loseKeywords ks` effect targeting `o.id`
with `Keyword.indestructible ∈ ks` makes `untilEotLosesIndestructible g o = true`. -/
theorem untilEotLosesIndestructible_of_loseKeywords_effect (g : Game) (o : GameObject)
    (eid : EffectId) (ids : Array ObjectId) (add : AbilitySet) (ks : Array KeywordAbility)
    (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.layered (.objects ids) (.abilities add (.loseKeywords ks)) d)
      ∈ g.activeEffects)
    (hid : ids.contains o.id = true)
    (hkw : ks.contains Keyword.indestructible = true)
    (hdur : g.durationActive d = true) :
    g.untilEotLosesIndestructible o = true := by
  unfold untilEotLosesIndestructible
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨(eid, .layered (.objects ids) (.abilities add (.loseKeywords ks)) d),
    Array.mem_toList_iff.mpr hmem, by simp [hid, hkw, hdur]⟩

end Game
end Mtg.Engine
