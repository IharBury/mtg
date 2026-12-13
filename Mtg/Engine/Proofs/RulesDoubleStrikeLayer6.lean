import Mtg.Engine.Game.Layers.Layer56
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.4 Double Strike AST, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesDoubleStrikeLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.4 (Double strike)** (`Game/Layers/Layer56.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.4a** (AST, canonical name, `SimpleKeyword.ofName?`, `KeywordAbility.ofSimpleName?`,
  tag matching, strict distinctness from `SimpleKeyword.firstStrike` per CR 702.4a / 702.7a,
  empty `KeywordAbility.expand`, zero expanded triggers, Layer-3 text-change invariance, and
  `EventObject.hasSimpleKeyword ... .doubleStrike` LKI consistency)
- **CR 702.4e** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... .doubleStrike ≤ 1`,
  and `currentKeywords_doubleStrike_count_le_one` / `currentKeywords_doubleStrike_count`)
- **CR 122.1b** (double-strike keyword counters, single-instance deduplication, and distinctness
  from `CounterKind.firstStrike`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, `hasDoubleStrike_lkiSnapshot`,
  `mkLayer6InitState`, `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.hasFirstStrike`'s
  `hasSimpleKeyword o .firstStrike || hasDoubleStrike o` decomposition).

Re-exported by `Mtg.Engine.Proofs.RulesDoubleStrike`, which adds two-step combat-damage
selection, event-journal state, and `Game.stepTurnMachineWith` scheduling theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq`, Array & String Helpers for `Keyword.doubleStrike` -/

private theorem hasDoubleStrike_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike ks = ks.toList.any (· == Keyword.doubleStrike) :=
  KeywordAbility.hasSimple_eq_any_list ks .doubleStrike

/-! ### 1. CR 702.4a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.4a: Canonical Oracle text name of `SimpleKeyword.doubleStrike`. -/
theorem doubleStrike_oracleName : SimpleKeyword.doubleStrike.oracleName = "double strike" := rfl

/-- CR 702.4a: `SimpleKeyword.doubleStrike` belongs to `SimpleKeyword.all`. -/
theorem doubleStrike_mem_all : SimpleKeyword.doubleStrike ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.4a: `SimpleKeyword.ofName?` parses `"double strike"` to `some .doubleStrike`. -/
theorem doubleStrike_ofName? : SimpleKeyword.ofName? "double strike" = some .doubleStrike := by
  unfold SimpleKeyword.ofName?
  have htr : "double strike".trimAscii.copy = "double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws "double strike" (by decide) (by decide)
  have hlow : "double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.4a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Double strike"` to
`some .doubleStrike`. -/
theorem doubleStrike_ofName?_title :
    SimpleKeyword.ofName? "Double strike" = some .doubleStrike := by
  unfold SimpleKeyword.ofName?
  have htr : "Double strike".trimAscii.copy = "Double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Double strike" (by decide) (by decide)
  have hlow : "Double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.4e: Multiple instances of double strike on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem doubleStrike_not_cumulative : SimpleKeyword.doubleStrike.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.4a: Layer-3 text-changing effects leave `Keyword.doubleStrike`
unchanged. -/
theorem applyTextChanges_doubleStrike (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.doubleStrike = Keyword.doubleStrike :=
  applyTextChanges_simple .doubleStrike tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.4a: `KeywordAbility.ofSimpleName?` parses `"double strike"` to
`some Keyword.doubleStrike`. -/
theorem ofSimpleName?_doubleStrike :
    KeywordAbility.ofSimpleName? "double strike" = some Keyword.doubleStrike := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "double strike".trimAscii.copy = "double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws "double strike" (by decide) (by decide)
  have hlow : "double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.doubleStrike_ofName?]
  rfl

/-- CR 702.4a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Double strike"` to
`some Keyword.doubleStrike`. -/
theorem ofSimpleName?_doubleStrike_title :
    KeywordAbility.ofSimpleName? "Double strike" = some Keyword.doubleStrike := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Double strike".trimAscii.copy = "Double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Double strike" (by decide) (by decide)
  have hlow : "Double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.doubleStrike_ofName?]
  rfl

/-- CR 702.4a: `Keyword.doubleStrike` matches the simple keyword tag `.simple sk` if and only if
`sk = .doubleStrike`. -/
theorem matchesTag_doubleStrike_simple_iff (sk : SimpleKeyword) :
    Keyword.doubleStrike.matchesTag (.simple sk) = true ↔ sk = .doubleStrike :=
  matchesTag_simple_simple_iff .doubleStrike sk

/-- CR 702.4a: `Keyword.doubleStrike` never matches any parameterized keyword tag. -/
theorem matchesTag_doubleStrike_param (pt : ParamKeywordTag) :
    Keyword.doubleStrike.matchesTag (.param pt) = false :=
  matchesTag_simple_param .doubleStrike (by decide) pt

/-- CR 702.4a / 702.7a: Double strike and first strike are distinct keyword abilities—double strike
does not match `.simple .firstStrike` under `KeywordAbility.matchesTag` (CR 702.4b grants
first-step combat-damage assignment without granting the first strike keyword ability). -/
theorem matchesTag_doubleStrike_firstStrike :
    Keyword.doubleStrike.matchesTag (.simple .firstStrike) = false := rfl

/-- CR 702.4a / 702.7a: First strike does not match `.simple .doubleStrike` under
`KeywordAbility.matchesTag`. -/
theorem matchesTag_firstStrike_doubleStrike :
    Keyword.firstStrike.matchesTag (.simple .doubleStrike) = false := rfl

/-- CR 702.4a / 702.7a: A keyword array containing only `Keyword.doubleStrike` does not satisfy
`KeywordAbility.hasTag ... (.simple .firstStrike)`. -/
theorem hasTag_firstStrike_singleton_doubleStrike :
    KeywordAbility.hasTag #[Keyword.doubleStrike] (.simple .firstStrike) = false := by
  simp [KeywordAbility.hasTag, Keyword.doubleStrike, KeywordAbility.matchesTag]
  rfl

/-- CR 702.4a: `KeywordAbility.hasTag ks (.simple .doubleStrike)` agrees with
`KeywordAbility.hasDoubleStrike ks`. -/
theorem hasTag_doubleStrike_eq_hasDoubleStrike (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple .doubleStrike) = KeywordAbility.hasDoubleStrike ks := by
  unfold KeywordAbility.hasTag
  rw [hasDoubleStrike_eq_any_list, ← Array.any_toList]
  have hfun : (fun k : KeywordAbility => k.matchesTag (.simple .doubleStrike)) =
      (fun k : KeywordAbility => k == Keyword.doubleStrike) := by
    funext k
    cases k with
    | simple sk => rfl
    | _ => rfl
  exact congrArg (List.any ks.toList) hfun

/-- CR 702.4a: Double strike is a static ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_doubleStrike_empty :
    KeywordAbility.expand Keyword.doubleStrike = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.4a: Layer-3 text-changing effects neither add nor remove double strike
from any keyword array. -/
theorem hasDoubleStrike_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasDoubleStrike ks :=
  hasSimple_applyTextChanges .doubleStrike tcs ks

/-- CR 612.2 / 613.1c / 702.4a: Layer-3 text-changing effects preserve the exact number of
double-strike instances in any keyword array. -/
theorem countSimple_applyTextChanges_doubleStrike (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .doubleStrike =
      KeywordAbility.countSimple ks .doubleStrike :=
  countSimple_applyTextChanges .doubleStrike tcs ks

/-! ### 2. CR 702.4e — Redundancy & Deduplication of Multiple Double Strike Instances -/

/-- CR 702.4e: Multiple instances of double strike on the same creature are redundant. -/
theorem doubleStrike_not_cumulative : Keyword.doubleStrike.isCumulative = false := rfl

/-- `KeywordAbility.hasDoubleStrike ks = true` if and only if `Keyword.doubleStrike ∈ ks`. -/
theorem hasDoubleStrike_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike ks = true ↔ Keyword.doubleStrike ∈ ks :=
  hasSimple_iff_mem .doubleStrike ks

/-- `0 < KeywordAbility.countSimple ks .doubleStrike` if and only if
`KeywordAbility.hasDoubleStrike ks = true`. -/
theorem countSimple_doubleStrike_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .doubleStrike ↔
      KeywordAbility.hasDoubleStrike ks = true :=
  countSimple_pos_iff .doubleStrike ks

/-- CR 702.4e: Adding `Keyword.doubleStrike` to a keyword array that already has double strike is
a no-op. -/
theorem add_doubleStrike_of_hasDoubleStrike {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDoubleStrike ks = true) :
    KeywordAbility.add ks Keyword.doubleStrike = ks :=
  add_simple_of_hasSimple .doubleStrike rfl h

/-- Adding `Keyword.doubleStrike` guarantees `hasDoubleStrike = true`. -/
theorem add_doubleStrike_hasDoubleStrike (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.add ks Keyword.doubleStrike) = true :=
  add_simple_hasSimple .doubleStrike rfl ks

/-- Adding any keyword `k` yields `hasDoubleStrike = true` iff `ks` already had double strike or
`k = Keyword.doubleStrike`. -/
theorem add_hasDoubleStrike_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasDoubleStrike ks = true ∨ k = Keyword.doubleStrike :=
  add_hasSimple_iff .doubleStrike ks k

/-- CR 702.4e: Merging two double-strike instances deduplicates to a single instance. -/
theorem merge_doubleStrike_dup :
    KeywordAbility.merge #[Keyword.doubleStrike] #[Keyword.doubleStrike] =
      #[Keyword.doubleStrike] :=
  merge_simple_dup .doubleStrike rfl

/-- CR 702.4e: Merging `#[Keyword.doubleStrike]` into an array that already has double strike is
a no-op. -/
theorem merge_doubleStrike_of_hasDoubleStrike {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDoubleStrike ks = true) :
    KeywordAbility.merge ks #[Keyword.doubleStrike] = ks :=
  merge_simple_of_hasSimple .doubleStrike rfl h

/-- Merging two keyword arrays has double strike iff either input array has double strike. -/
theorem merge_hasDoubleStrike_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasDoubleStrike a = true ∨ KeywordAbility.hasDoubleStrike b = true :=
  merge_hasSimple_iff .doubleStrike a b

/-- CR 702.4e: Adding `Keyword.doubleStrike` to an array with at most one double-strike instance
produces exactly one double-strike instance (never two). -/
theorem countSimple_add_doubleStrike_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.doubleStrike) .doubleStrike = 1 :=
  countSimple_add_simple_of_le_one .doubleStrike rfl hle

/-- CR 702.4e: Adding any keyword `k` to an array with at most one double-strike instance
preserves `countSimple ... .doubleStrike ≤ 1`. -/
theorem countSimple_add_doubleStrike_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .doubleStrike ≤ 1 :=
  countSimple_add_le_one .doubleStrike rfl ks k hle

/-- CR 702.4e: Merging any keyword array `b` (even containing repeated double-strike entries) into
an array `a` with at most one double-strike instance never exceeds one double-strike instance. -/
theorem countSimple_merge_doubleStrike_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .doubleStrike ≤ 1 :=
  countSimple_merge_le_one .doubleStrike rfl a b hle

/-- `KeywordAbility.mergeAll kss` has double strike iff some input array in `kss` has double
strike. -/
theorem mergeAll_hasDoubleStrike_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasDoubleStrike ks = true :=
  mergeAll_hasSimple_iff .doubleStrike kss

/-- CR 702.4e: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.doubleStrike` instance, regardless of how many double-strike entries appear across
`kss`. -/
theorem countSimple_mergeAll_doubleStrike_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .doubleStrike ≤ 1 :=
  countSimple_mergeAll_le_one .doubleStrike rfl kss

end KeywordAbility

namespace EventObject

/-- CR 702.4a / 113.7a: `EventObject.hasSimpleKeyword o .doubleStrike` agrees with
`KeywordAbility.hasDoubleStrike` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_doubleStrike_eq_hasDoubleStrike (o : EventObject) :
    o.hasSimpleKeyword .doubleStrike = KeywordAbility.hasDoubleStrike o.keywords := rfl

/-- CR 702.4a / 113.7a: `EventObject.hasSimpleKeyword o .doubleStrike = true` if and only if
`Keyword.doubleStrike ∈ o.keywords`. -/
theorem hasSimpleKeyword_doubleStrike_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .doubleStrike = true ↔ Keyword.doubleStrike ∈ o.keywords :=
  KeywordAbility.hasDoubleStrike_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Double Strike Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.4a: Canonical Oracle name of `CounterKind.doubleStrike`. -/
theorem doubleStrike_oracleName : CounterKind.doubleStrike.oracleName = "double strike" := rfl

/-- CR 122.1b / 702.4a: A double-strike counter grants `Keyword.doubleStrike`. -/
theorem doubleStrike_grantedKeyword? :
    CounterKind.doubleStrike.grantedKeyword? = some Keyword.doubleStrike := rfl

/-- CR 122.1b / 702.4a / 702.7a: Only `CounterKind.doubleStrike` grants `Keyword.doubleStrike`
among all counter kinds (in particular, `CounterKind.firstStrike` does not grant double strike). -/
theorem grantedKeyword?_eq_doubleStrike_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.doubleStrike ↔ k = .doubleStrike := by
  cases k <;> simp [grantedKeyword?, Keyword.doubleStrike]

/-- CR 122.1b / 702.4a / 702.7a: A double-strike counter does not grant `Keyword.firstStrike`. -/
theorem doubleStrike_grantedKeyword?_ne_firstStrike :
    CounterKind.doubleStrike.grantedKeyword? ≠ some Keyword.firstStrike := by
  intro h
  cases h

/-- CR 122.1b: `(.doubleStrike, Keyword.doubleStrike)` is present in
`CounterKind.keywordCounters`. -/
theorem doubleStrike_mem_keywordCounters :
    (CounterKind.doubleStrike, Keyword.doubleStrike) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.doubleStrike]

end CounterKind

namespace Game

/-- CR 122.1b / 702.4a: `keywordCounterAbilities o` grants `Keyword.doubleStrike` if and only if
`o` has at least one double-strike counter. -/
theorem keywordCounterAbilities_hasDoubleStrike_iff (o : GameObject) :
    KeywordAbility.hasDoubleStrike (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .doubleStrike :=
  keywordCounterAbilities_hasSimple_iff .doubleStrike .doubleStrike rfl
    CounterKind.grantedKeyword?_eq_doubleStrike_iff CounterKind.doubleStrike_mem_keywordCounters o

/-- CR 122.1b / 702.4e: Regardless of how many double-strike counters are on `o`,
`keywordCounterAbilities o` contains `1` double-strike instance when `o` has at least one
double-strike counter and `0` otherwise. -/
theorem keywordCounterAbilities_doubleStrike_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .doubleStrike =
      if 0 < o.status.counterCount .doubleStrike then 1 else 0 :=
  keywordCounterAbilities_countSimple_of_counter .doubleStrike .doubleStrike rfl
    CounterKind.grantedKeyword?_eq_doubleStrike_iff CounterKind.doubleStrike_mem_keywordCounters o

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.4a: Double strike functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_doubleStrike (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.doubleStrike = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.4a: Any multiplicity of `Keyword.doubleStrike` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_doubleStrike_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.doubleStrike) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .doubleStrike) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.doubleStrike`. -/
theorem resolveProtectionKeywords_hasDoubleStrike (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasDoubleStrike (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasDoubleStrike ks :=
  resolveProtectionKeywords_hasSimple .doubleStrike src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.doubleStrike`. -/
theorem resolveProtectionKeywords_countSimple_doubleStrike (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .doubleStrike =
      KeywordAbility.countSimple ks .doubleStrike :=
  resolveProtectionKeywords_countSimple .doubleStrike src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.4a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded double-strike status. -/
theorem baseKeywordsWithCounters_lki_hasDoubleStrike (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasDoubleStrike (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDoubleStrike o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .doubleStrike g o hlki

/-- CR 708.2a / 122.1b / 702.4a: A face-down masked non-LKI object has no printed double strike
in `baseKeywordsWithCounters`; it has double strike there iff it has a double-strike counter. -/
theorem baseKeywordsWithCounters_faceDown_hasDoubleStrike_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasDoubleStrike (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .doubleStrike :=
  baseKeywordsWithCounters_faceDown_hasSimple_of_counter .doubleStrike .doubleStrike rfl
    CounterKind.grantedKeyword?_eq_doubleStrike_iff CounterKind.doubleStrike_mem_keywordCounters g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.4a: A face-up non-LKI object has double strike in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has double strike or it has a
double-strike counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasDoubleStrike_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasDoubleStrike (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasDoubleStrike (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .doubleStrike :=
  baseKeywordsWithCounters_faceUp_hasSimple_of_counter .doubleStrike .doubleStrike rfl
    CounterKind.grantedKeyword?_eq_doubleStrike_iff CounterKind.doubleStrike_mem_keywordCounters g o hlki hfd

/-- CR 113.7a / 702.4a: On an LKI snapshot, `Game.hasDoubleStrike` evaluates directly to
`KeywordAbility.hasDoubleStrike o.printed.keywords`. -/
theorem hasDoubleStrike_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasDoubleStrike o = KeywordAbility.hasDoubleStrike o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .doubleStrike g o hlki

/-- CR 613.1f / 702.4a: `"loses all abilities"` (`AbilityRemoval.all`) removes double strike. -/
theorem applyLayer6Removal_all_hasDoubleStrike (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasDoubleStrike (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .doubleStrike trackKw isOnBf st

/-- CR 613.1f / 702.4a: `"loses indestructible"` leaves double strike untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasDoubleStrike (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasDoubleStrike
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasDoubleStrike st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .doubleStrike (by decide) trackKw isOnBf st

/-- CR 613.1f: `"loses [keywords]"` (`AbilityRemoval.loseKeywords`) removes `Keyword.doubleStrike`
from a `Layer6State` when `Keyword.doubleStrike ∈ ks` (with `trackKw = true`). -/
theorem applyLayer6Removal_loseDoubleStrike_hasDoubleStrike (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.doubleStrike ∈ ks) :
    KeywordAbility.hasDoubleStrike
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .doubleStrike isOnBf ks st hmem

/-- CR 613.1f / 702.4a / 702.7a: `"loses [keywords]"` leaves `Keyword.doubleStrike` untouched in
a `Layer6State` when `Keyword.doubleStrike ∉ ks` (in particular, `"loses first strike"` does not
remove double strike because they are distinct keyword abilities). -/
theorem applyLayer6Removal_loseKeywords_preserves_doubleStrike (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.doubleStrike ∉ ks) :
    KeywordAbility.hasDoubleStrike
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasDoubleStrike st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .doubleStrike trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.4e: Layer-6 ability removals never increase the count of double-strike
instances. -/
theorem applyLayer6Removal_countSimple_doubleStrike_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .doubleStrike ≤
      KeywordAbility.countSimple st.kw .doubleStrike :=
  applyLayer6Removal_countSimple_le .doubleStrike trackKw isOnBf rem st

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains `Keyword.doubleStrike` adds double strike
to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasDoubleStrike_of_addDoubleStrike (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasDoubleStrike e.addKw = true) :
    KeywordAbility.hasDoubleStrike (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .doubleStrike mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.4e: Applying any Layer-6 entry preserves the single-instance double-strike
bound `countSimple ... .doubleStrike ≤ 1`. -/
theorem applyLayer6Entry_countSimple_doubleStrike_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .doubleStrike ≤
      1 :=
  applyLayer6Entry_countSimple_le_one .doubleStrike rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.4a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasDoubleStrike`. -/
theorem evalLayer6Fast_hasDoubleStrike_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasDoubleStrike (g.evalLayer6Fast o).kw =
      KeywordAbility.hasDoubleStrike (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasDoubleStrike (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed double strike. -/
theorem mkLayer6InitState_masked_hasDoubleStrike (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDoubleStrike
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .doubleStrike mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.4e: `mkLayer6InitState` produces at most as many double-strike instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_doubleStrike_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .doubleStrike ≤
      KeywordAbility.countSimple bc.keywords .doubleStrike :=
  mkLayer6InitState_countSimple_le .doubleStrike mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.4e: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of double-strike instances. -/
theorem finalizeLayer6State_countSimple_doubleStrike_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      .doubleStrike ≤
      KeywordAbility.countSimple st.kw .doubleStrike :=
  finalizeLayer6State_countSimple_le .doubleStrike g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.4e: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .doubleStrike ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_doubleStrike_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .doubleStrike ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .doubleStrike ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .doubleStrike rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.4e: `runLayer6Entries` preserves `countSimple ... .doubleStrike ≤ 1` whenever
`initState` has at most one double-strike instance and `finalize` does not increase double-strike
count. -/
theorem runLayer6Entries_countSimple_doubleStrike_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .doubleStrike ≤
      KeywordAbility.countSimple s.kw .doubleStrike)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .doubleStrike ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .doubleStrike ≤ 1 :=
  runLayer6Entries_countSimple_le_one .doubleStrike rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.4e: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
double-strike instance on any object whose base card (or LKI snapshot) has at most one printed
double-strike instance (`hle`), regardless of double-strike counters, Auras, Equipment, static
abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_doubleStrike_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .doubleStrike ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .doubleStrike rfl g needStaticsTs mode fuel o hle

/-- CR 702.4e / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.doubleStrike`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed double-strike instance
(`hle`). -/
theorem evalLayer6Fast_doubleStrike_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .doubleStrike ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .doubleStrike rfl g o hle

/-- CR 702.4e / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.doubleStrike`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed double-strike instance
(`hle`). -/
theorem evalLayer6_doubleStrike_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .doubleStrike ≤ 1 :=
  evalLayer6_countSimple_le_one .doubleStrike rfl g o hle

/-- CR 702.4e / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.doubleStrike`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed double-strike instance
(`hle`). -/
theorem currentKeywords_doubleStrike_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .doubleStrike ≤ 1 :=
  currentKeywords_countSimple_le_one .doubleStrike rfl g o hle

/-- CR 702.4e / 613.1f: Exact double-strike instance count in `Game.currentKeywords g o` (`1` if
`g.hasDoubleStrike o = true` and `0` if `g.hasDoubleStrike o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed double-strike instance (`hle`). -/
theorem currentKeywords_doubleStrike_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .doubleStrike =
      if g.hasDoubleStrike o then 1 else 0 :=
  currentKeywords_countSimple .doubleStrike rfl g o hle

/-- Engine helper relation (`Layers/Layer56.lean`): `Game.hasFirstStrike` is a combat-step helper
returning `hasSimple kw .firstStrike || hasSimple kw .doubleStrike`; accordingly any object with
`g.hasDoubleStrike o = true` also satisfies `g.hasFirstStrike o = true`, while strict CR 702.4a /
702.7a keyword identity queries (`KeywordAbility.hasTag ... (.simple .firstStrike)` /
`g.hasSimpleKeyword o .firstStrike`) remain independent of `Keyword.doubleStrike`. -/
theorem hasFirstStrike_of_hasDoubleStrike (g : Game) (o : GameObject)
    (hds : g.hasDoubleStrike o = true) :
    g.hasFirstStrike o = true := by
  unfold hasFirstStrike
  unfold hasDoubleStrike hasSimpleKeyword at hds
  simp [hds]

/-- Engine helper decomposition (`Layers/Layer56.lean`): `Game.hasFirstStrike` decomposes into
strict `hasSimpleKeyword o .firstStrike` or `hasDoubleStrike o`. -/
theorem hasFirstStrike_eq_simple_or_doubleStrike (g : Game) (o : GameObject) :
    g.hasFirstStrike o = (g.hasSimpleKeyword o .firstStrike || g.hasDoubleStrike o) := rfl

end Game
end Mtg.Engine
