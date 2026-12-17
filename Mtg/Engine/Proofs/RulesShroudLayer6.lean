import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.18 Shroud AST, Counter, Layer-6 & Snapshot Proofs (`Mtg.Engine.Proofs.RulesShroudLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of permanent-level **CR 702.18 (Shroud)** (`Game/Layers/Snapshot.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.18a** (AST, canonical name, `SimpleKeyword.ofName?`, `KeywordAbility.ofSimpleName?`,
  tag matching, empty `KeywordAbility.expand`, zero expanded triggers, Layer-3 text-change
  invariance, and LKI `EventObject.hasSimpleKeyword ... .shroud` consistency)
- **CR 702.18b** (redundancy of multiple instances, `countSimple ... .shroud ≤ 1`, and
  `currentKeywords_shroud_count_le_one` / `currentKeywords_shroud_count`)
- **CR 122.1b** (absence of shroud keyword counters)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a** (battlefield-only zone
  scope, `resolveProtectionKeywords`, `baseKeywordsWithCounters`, `hasShroud_lkiSnapshot`,
  `mkLayer6InitState`, `applyLayer6Removal` including preservation under `loseHexproof`,
  `applyLayer6Entry`, `finalizeLayer6State`, `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6`,
  and `Game.snapshot` agreement on shroud).

Re-exported by `Mtg.Engine.Proofs.RulesShroud`, which adds permanent targeting prohibition,
target collection, CR 608.2b fizzling, and non-targeted attachment independence theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ObjectId`, `Target`, String & Array Helpers for `Keyword.shroud` -/

private theorem simpleKeyword_beq_shroud_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.shroud) = true ↔ sk = .shroud :=
  simpleKeyword_beq_iff sk .shroud

private theorem hasShroud_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShroud (a.push k) =
      (KeywordAbility.hasShroud a || (k == Keyword.shroud)) :=
  KeywordAbility.hasSimple_push a k .shroud

/-! ### 1. CR 702.18a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.18a: Canonical Oracle text name of `SimpleKeyword.shroud`. -/
theorem shroud_oracleName :
    SimpleKeyword.shroud.oracleName = "shroud" := rfl

/-- CR 702.18a: `SimpleKeyword.shroud` belongs to `SimpleKeyword.all`. -/
theorem shroud_mem_all : SimpleKeyword.shroud ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all .shroud

/-- CR 702.18a: `SimpleKeyword.ofName?` parses `"shroud"` to `some .shroud`. -/
theorem shroud_ofName? :
    SimpleKeyword.ofName? "shroud" = some .shroud := by
  unfold SimpleKeyword.ofName?
  have htr : "shroud".trimAscii.copy = "shroud" :=
    trimAscii_copy_eq_self_of_no_ws "shroud" (by decide)
  have hlow : "shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.18a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Shroud"` to
`some .shroud`. -/
theorem shroud_ofName?_title :
    SimpleKeyword.ofName? "Shroud" = some .shroud := by
  unfold SimpleKeyword.ofName?
  have htr : "Shroud".trimAscii.copy = "Shroud" :=
    trimAscii_copy_eq_self_of_no_ws "Shroud" (by decide)
  have hlow : "Shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.18b: Multiple instances of shroud on the same permanent are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem shroud_not_cumulative :
    SimpleKeyword.shroud.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.18a: Layer-3 text-changing effects leave `Keyword.shroud`
unchanged. -/
theorem applyTextChanges_shroud (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.shroud = Keyword.shroud :=
  applyTextChanges_simple .shroud tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.18a: `KeywordAbility.ofSimpleName?` parses `"shroud"` to `some Keyword.shroud`. -/
theorem ofSimpleName?_shroud :
    KeywordAbility.ofSimpleName? "shroud" = some Keyword.shroud := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "shroud".trimAscii.copy = "shroud" :=
    trimAscii_copy_eq_self_of_no_ws "shroud" (by decide)
  have hlow : "shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.shroud_ofName?]
  rfl

/-- CR 702.18a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Shroud"` to
`some Keyword.shroud`. -/
theorem ofSimpleName?_shroud_title :
    KeywordAbility.ofSimpleName? "Shroud" = some Keyword.shroud := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Shroud".trimAscii.copy = "Shroud" :=
    trimAscii_copy_eq_self_of_no_ws "Shroud" (by decide)
  have hlow : "Shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.shroud_ofName?]
  rfl

/-- CR 702.18a: `Keyword.shroud` matches the simple keyword tag `.simple sk` if and only if
`sk = .shroud`. -/
theorem matchesTag_shroud_simple_iff (sk : SimpleKeyword) :
    Keyword.shroud.matchesTag (.simple sk) = true ↔ sk = .shroud :=
  matchesTag_simple_simple_iff .shroud sk

/-- CR 702.18a: `Keyword.shroud` never matches any parameterized keyword tag (including
`.param .hexproof`, contrasting CR 702.18a shroud with CR 702.11a hexproof). -/
theorem matchesTag_shroud_param (pt : ParamKeywordTag) :
    Keyword.shroud.matchesTag (.param pt) = false :=
  matchesTag_simple_param .shroud (by decide) pt

/-- CR 702.18a: A keyword `kw` matches `.simple .shroud` if and only if `kw = Keyword.shroud`. -/
theorem matchesTag_eq_simple_shroud_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple .shroud) = true ↔ kw = Keyword.shroud := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.shroud) = true ↔ KeywordAbility.simple sk = Keyword.shroud
    rw [simpleKeyword_beq_shroud_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.18a: Shroud is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_shroud_empty :
    KeywordAbility.expand Keyword.shroud = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.18a: Layer-3 text-changing effects neither add nor remove shroud
from any keyword array. -/
theorem hasShroud_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasShroud (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasShroud ks :=
  hasSimple_applyTextChanges .shroud tcs ks

/-- CR 612.2 / 613.1c / 702.18a: Layer-3 text-changing effects preserve the exact number of
shroud instances in any keyword array. -/
theorem countSimple_applyTextChanges_shroud (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .shroud =
      KeywordAbility.countSimple ks .shroud :=
  countSimple_applyTextChanges .shroud tcs ks

/-! ### 2. CR 702.18b — Redundancy of Multiple Shroud Instances -/

/-- CR 702.18b: `Keyword.shroud` is non-cumulative (`isCumulative = false`). -/
theorem shroud_not_cumulative : Keyword.shroud.isCumulative = false := rfl

/-- `KeywordAbility.hasShroud ks = true` iff `Keyword.shroud ∈ ks`. -/
theorem hasShroud_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasShroud ks = true ↔ Keyword.shroud ∈ ks :=
  hasSimple_iff_mem .shroud ks

/-- `KeywordAbility.countSimple ks .shroud` is positive iff `KeywordAbility.hasShroud ks = true`. -/
theorem countSimple_shroud_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .shroud ↔ KeywordAbility.hasShroud ks = true :=
  countSimple_pos_iff .shroud ks

/-- CR 702.18b: Adding `Keyword.shroud` to an array that already has shroud is a no-op. -/
theorem add_shroud_of_hasShroud {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShroud ks = true) :
    KeywordAbility.add ks Keyword.shroud = ks :=
  add_simple_of_hasSimple .shroud rfl h

/-- CR 702.18b: Adding `Keyword.shroud` twice equals adding it once. -/
theorem add_shroud_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.shroud) Keyword.shroud =
      KeywordAbility.add ks Keyword.shroud := by
  apply add_shroud_of_hasShroud
  unfold add
  by_cases h : ks.contains Keyword.shroud = true
  · simp [shroud_not_cumulative, h]; exact h
  · simp only [shroud_not_cumulative, h, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact (hasShroud_iff_mem _).mpr (Array.mem_push_self)

/-- Adding `Keyword.shroud` always yields an array with `hasShroud = true`. -/
theorem add_shroud_hasShroud (ks : Array KeywordAbility) :
    KeywordAbility.hasShroud (KeywordAbility.add ks Keyword.shroud) = true :=
  add_simple_hasSimple .shroud rfl ks

/-- Adding any keyword `k` gives `hasShroud = true` iff `ks` already had shroud or
`k = Keyword.shroud`. -/
theorem add_hasShroud_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShroud (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasShroud ks = true ∨ k = Keyword.shroud :=
  add_hasSimple_iff .shroud ks k

/-- Merging two keyword arrays has shroud iff either input has shroud. -/
theorem merge_hasShroud_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasShroud (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasShroud a = true ∨ KeywordAbility.hasShroud b = true :=
  merge_hasSimple_iff .shroud a b

/-- CR 702.18b: Adding `Keyword.shroud` to an array with at most one shroud instance produces
exact count `1`. -/
theorem countSimple_add_shroud_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .shroud ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.shroud) .shroud = 1 :=
  countSimple_add_simple_of_le_one .shroud rfl hle

/-- CR 702.18b: Adding any keyword `k` to an array with at most one shroud instance preserves
`countSimple ... .shroud ≤ 1`. -/
theorem countSimple_add_shroud_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .shroud ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .shroud ≤ 1 :=
  countSimple_add_le_one .shroud rfl ks k hle

/-- CR 702.18b: Merging any keyword array `b` (even containing repeated shroud entries) into
an array `a` with at most one shroud instance never exceeds one shroud instance. -/
theorem countSimple_merge_shroud_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .shroud ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .shroud ≤ 1 :=
  countSimple_merge_le_one .shroud rfl a b hle

/-- `KeywordAbility.mergeAll kss` has shroud iff some input array in `kss` has shroud. -/
theorem mergeAll_hasShroud_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasShroud (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasShroud ks = true :=
  mergeAll_hasSimple_iff .shroud kss

/-- CR 702.18b: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.shroud` instance, regardless of how many shroud entries appear across `kss`. -/
theorem countSimple_mergeAll_shroud_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .shroud ≤ 1 :=
  countSimple_mergeAll_le_one .shroud rfl kss

end KeywordAbility

namespace EventObject

/-- CR 702.18a / 113.7a: `EventObject.hasSimpleKeyword o .shroud` agrees with
`KeywordAbility.hasShroud` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_shroud_eq_hasShroud (o : EventObject) :
    o.hasSimpleKeyword .shroud = KeywordAbility.hasShroud o.keywords := rfl

/-- CR 702.18a / 113.7a: `EventObject.hasSimpleKeyword o .shroud = true` if and only if
`Keyword.shroud ∈ o.keywords`. -/
theorem hasSimpleKeyword_shroud_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .shroud = true ↔ Keyword.shroud ∈ o.keywords :=
  KeywordAbility.hasShroud_iff_mem o.keywords

/-- CR 702.18a / 113.7a: When an `EventObject` has no `printed` override (`o.printed = none`),
synthesizing its `CardDef` via `EventObject.toCardDef` preserves shroud (neither changeling
merging nor toxic injection alters shroud). -/
theorem hasSimpleKeyword_shroud_toCardDef_none (o : EventObject)
    (hnone : o.printed = none) :
    KeywordAbility.hasShroud o.toCardDef.keywords = o.hasSimpleKeyword .shroud := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasShroud (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasShroud kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasShroud_push]
      change (KeywordAbility.hasShroud kws || false) = KeywordAbility.hasShroud kws
      exact Bool.or_false _
  have hbase :
      KeywordAbility.hasShroud
        (if o.changeling then KeywordAbility.merge o.keywords #[Keyword.changeling]
         else o.keywords) = KeywordAbility.hasShroud o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasShroud_iff]
      have hno : KeywordAbility.hasShroud #[Keyword.changeling] = false :=
        Bool.eq_false_iff.mpr fun h => by
          have hm := (KeywordAbility.hasShroud_iff_mem _).mp h
          simp [Keyword.shroud, Keyword.changeling] at hm
      simp [hno]
  unfold toCardDef
  simp only [hnone]
  rw [htoxic, hbase]
  rfl

/-- CR 702.18a / 113.7a: When an `EventObject` carries `printed = some c`,
`o.toCardDef.keywords` has shroud iff `c.keywords` has shroud. -/
theorem hasSimpleKeyword_shroud_toCardDef_some (o : EventObject) (c : CardDef)
    (hsome : o.printed = some c) :
    KeywordAbility.hasShroud o.toCardDef.keywords = KeywordAbility.hasShroud c.keywords := by
  simp [toCardDef, hsome]

end EventObject

/-! ### 3. CR 122.1b — Absence of Shroud Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters (or any other `CounterKind`) grants
`Keyword.shroud`. -/
theorem grantedKeyword?_ne_shroud (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.shroud :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.shroud rfl

end CounterKind

namespace Game

/-- CR 122.1b: `keywordCounterAbilities o` never grants `Keyword.shroud` for any permanent
or counter configuration. -/
theorem keywordCounterAbilities_hasShroud_false (o : GameObject) :
    KeywordAbility.hasShroud (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false .shroud
    CounterKind.grantedKeyword?_ne_shroud o

/-- CR 122.1b: `keywordCounterAbilities o` always has `0` shroud instances. -/
theorem keywordCounterAbilities_shroud_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .shroud = 0 :=
  keywordCounterAbilities_countSimple_zero .shroud
    CounterKind.grantedKeyword?_ne_shroud o

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Layer 6 -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies `Keyword.shroud` as
battlefield-only for off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`). -/
theorem keywordFunctionsInZone_shroud (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.shroud = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.18a: Any multiplicity of `Keyword.shroud` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_shroud_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.shroud) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .shroud) rfl n

/-- Resolving source-bound protection/hexproof keywords preserves `KeywordAbility.hasShroud`. -/
theorem resolveProtectionKeywords_hasShroud (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasShroud (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasShroud ks :=
  resolveProtectionKeywords_hasSimple .shroud src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.shroud`. -/
theorem resolveProtectionKeywords_countSimple_shroud (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .shroud =
      KeywordAbility.countSimple ks .shroud :=
  resolveProtectionKeywords_countSimple .shroud src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.18a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded shroud status. -/
theorem baseKeywordsWithCounters_lki_hasShroud (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasShroud (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasShroud o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .shroud g o hlki

/-- CR 708.2a / 122.1b / 702.18a: A face-down masked non-LKI object has no shroud in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
shroud). -/
theorem baseKeywordsWithCounters_faceDown_hasShroud_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasShroud (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasShroud_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.18a: A face-up non-LKI object has shroud in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has shroud (regardless
of Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasShroud (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasShroud (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasShroud (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter .shroud
    CounterKind.grantedKeyword?_ne_shroud g o hlki hfd

/-- CR 113.7a / 702.18a: On an LKI snapshot, `Game.hasShroud` evaluates directly to
`KeywordAbility.hasShroud o.printed.keywords`. -/
theorem hasShroud_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasShroud o = KeywordAbility.hasShroud o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .shroud g o hlki

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes shroud. -/
theorem applyLayer6Removal_all_hasShroud (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasShroud (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .shroud trackKw isOnBf st

/-- CR 613.1f: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
shroud unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_shroud (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasShroud
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasShroud st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .shroud (by decide) trackKw isOnBf st

/-- CR 613.1f: `"loses [keywords]"` removes shroud when `Keyword.shroud ∈ ks`. -/
theorem applyLayer6Removal_loseShroud_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.shroud ∈ ks) :
    KeywordAbility.hasShroud
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .shroud isOnBf ks st hmem

/-- CR 613.1f: `"loses [keywords]"` leaves shroud untouched when `Keyword.shroud ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_shroud (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.shroud ∉ ks) :
    KeywordAbility.hasShroud
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasShroud st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .shroud trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.18a: Removing hexproof (`#[.hexproof none]`) in Layer 6 does not
remove shroud. -/
theorem applyLayer6Removal_loseHexproof_preserves_shroud (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasShroud
        (applyLayer6Removal trackKw isOnBf (.loseKeywords #[.hexproof none]) st).kw =
      KeywordAbility.hasShroud st.kw := by
  apply applyLayer6Removal_loseKeywords_preserves_shroud
  intro hmem
  rw [← Array.mem_toList_iff] at hmem
  simp only [List.mem_singleton] at hmem
  exact nomatch hmem

/-- CR 613.1f / 702.18b: Layer-6 ability removals never increase the count of shroud
instances. -/
theorem applyLayer6Removal_countSimple_shroud_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .shroud ≤
      KeywordAbility.countSimple st.kw .shroud :=
  applyLayer6Removal_countSimple_le .shroud trackKw isOnBf rem st

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains shroud grants shroud to the resulting
`Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasShroud_of_addShroud (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasShroud e.addKw = true) :
    KeywordAbility.hasShroud
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .shroud mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.18b: Applying any Layer-6 entry preserves the single-instance shroud
bound `countSimple ... .shroud ≤ 1`. -/
theorem applyLayer6Entry_countSimple_shroud_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .shroud ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .shroud ≤ 1 :=
  applyLayer6Entry_countSimple_le_one .shroud rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasShroud`. -/
theorem evalLayer6Fast_hasShroud_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasShroud (g.evalLayer6Fast o).kw =
      KeywordAbility.hasShroud (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasShroud (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed shroud. -/
theorem mkLayer6InitState_masked_hasShroud (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasShroud
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .shroud mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasShroud bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasShroud (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasShroud
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasShroud bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasShroud]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasShroud_applyTextChanges]

/-- CR 613.1f / 702.18b: `mkLayer6InitState` produces at most as many shroud instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_shroud_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .shroud ≤
      KeywordAbility.countSimple bc.keywords .shroud :=
  mkLayer6InitState_countSimple_le .shroud mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.18b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of shroud instances. -/
theorem finalizeLayer6State_countSimple_shroud_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .shroud ≤
      KeywordAbility.countSimple st.kw .shroud :=
  finalizeLayer6State_countSimple_le .shroud g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.18b: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .shroud ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_shroud_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .shroud ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .shroud ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .shroud rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.18b: `runLayer6Entries` preserves `countSimple ... .shroud ≤ 1` whenever
`initState` has at most one shroud instance and `finalize` does not increase shroud count. -/
theorem runLayer6Entries_countSimple_shroud_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .shroud ≤
      KeywordAbility.countSimple s.kw .shroud)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .shroud ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .shroud ≤ 1 :=
  runLayer6Entries_countSimple_le_one .shroud rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.18b: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
shroud instance on any object whose base card (or LKI snapshot) has at most one printed
shroud instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous
effects in `g`. -/
theorem evalLayer6Aux_countSimple_shroud_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .shroud ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .shroud rfl g needStaticsTs mode fuel o hle

/-- CR 702.18b / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.shroud`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shroud instance
(`hle`). -/
theorem evalLayer6Fast_shroud_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .shroud ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .shroud rfl g o hle

/-- CR 702.18b / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.shroud` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed shroud instance (`hle`). -/
theorem evalLayer6_shroud_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .shroud ≤ 1 :=
  evalLayer6_countSimple_le_one .shroud rfl g o hle

/-- CR 702.18b / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.shroud`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shroud instance
(`hle`). -/
theorem currentKeywords_shroud_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .shroud ≤ 1 :=
  currentKeywords_countSimple_le_one .shroud rfl g o hle

/-- CR 702.18b / 613.1f: Exact shroud-instance count in `Game.currentKeywords g o` (`1` if
`g.hasShroud o = true` and `0` if `g.hasShroud o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed shroud instance (`hle`). -/
theorem currentKeywords_shroud_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .shroud =
      if g.hasShroud o then 1 else 0 :=
  currentKeywords_countSimple .shroud rfl g o hle

/-- CR 113.7a / 613.1f: `Game.snapshot g o` records the exact Layer-6 shroud status of `o`
(`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasShroud_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .shroud = KeywordAbility.hasShroud (g.evalLayer6Fast o).kw :=
  rfl

/-- CR 113.7a / 613.1f: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on shroud. -/
theorem snapshot_hasShroud_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .shroud = KeywordAbility.hasShroud (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasShroud_eq_evalLayer6 g o

end Game
end Mtg.Engine
