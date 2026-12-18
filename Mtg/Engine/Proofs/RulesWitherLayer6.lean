import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.80 Wither AST, Redundancy, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesWitherLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.80 (Wither)** (subrules **CR 702.80a–d** on the 6 November 2026 Comprehensive
Rules, completely off `Mtg.Engine.Game`, `Mtg.Engine.OracleParser`, and `Mtg.Engine.CardPrint`):

- **CR 702.80a** (static ability AST, `MechanicKeyword.wither` / `SimpleKeyword.mechanic .wither`
  canonical Oracle name `"wither"` and parsing across lowercase/title/uppercase forms, `KeywordTag`
  matching and `hasTag` equivalence with `KeywordAbility.hasWither`, empty `KeywordAbility.expand`,
  zero expanded triggers, Layer-3 text-change invariance across `Keyword.wither`, `hasWither`,
  `countSimple`, and `StaticGameRule.allDamageDealtAsWither`, and `EventObject` /
  `staticLkiHasKeyword` / `viewHasKeywordWith` LKI consistency)
- **CR 702.80d** (redundancy of multiple instances on the same object: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... (.mechanic .wither) ≤ 1`,
  and end-to-end Layer-6 `currentKeywords_wither_count_le_one` / `currentKeywords_wither_count`)
- **CR 122.1b** (no keyword counter grants wither: `CounterKind.grantedKeyword?_ne_wither`,
  `keywordCounterAbilities_hasWither_false`, and `keywordCounterAbilities_wither_count_zero`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.80a–d / 708.2a**
  (CR 113.6 default battlefield-only grant filtering in `keywordFunctionsInZone`—consulted by
  `extractNonBattlefieldSelfL6` for off-battlefield `Max speed` self-grants under CR 702.178b—while
  preserving printed/copied wither across ALL zones in `baseKeywordsWithCounters` and
  `mkLayer6InitState` per CR 702.80c, `resolveProtectionKeywords`, `hasWither_lkiSnapshot`,
  `hasWither_lkiEventObjectAsGameObject`, `applyLayer6Removal` / `applyLayer6Entry` /
  `finalizeLayer6State` / `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux`,
  `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesWither`, which adds multi-zone & LKI damage-source
resolution (`Game.allDamageAsWither`, `Game.damageSourceHasWither`), combat & noncombat
`-1 / -1`-counter damage replacement (`Game.applyMarkedDamage`, `Game.markDamageOn`,
`Game.dealCombatStepToCreature`, `Game.dealDamageToPermanentCore`), player-damage invariance
(`Game.dealDamageToPlayer`, `Game.dealCombatStepToPlayerDealt`), Layer-7c P/T reduction, and
CR 704.5f,g,h,q / CR 702.12b / CR 702.2b state-based action theorems.
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Wither` keyword ability (CR 702.80a). -/
def wither : KeywordAbility := .simple (.mechanic .wither)

end Keyword

namespace KeywordAbility

/-- True when `ks` contains `Keyword.wither` (CR 702.80a). -/
@[inline] def hasWither (ks : Array KeywordAbility) : Bool :=
  hasSimple ks (.mechanic .wither)

end KeywordAbility

/-! ### Private `BEq` & Array Helpers for `Keyword.wither` -/

theorem hasWither_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasWither ks = ks.toList.any (· == Keyword.wither) :=
  KeywordAbility.hasSimple_eq_any_list ks (.mechanic .wither)

theorem hasWither_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasWither (a.push k) =
      (KeywordAbility.hasWither a || (k == Keyword.wither)) :=
  KeywordAbility.hasSimple_push a k (.mechanic .wither)

/-! ### 1. CR 702.80a — Static Ability AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.80a: Canonical Oracle text name of `MechanicKeyword.wither`. -/
theorem wither_oracleName : MechanicKeyword.wither.oracleName = "wither" := rfl

/-- CR 702.80a: `MechanicKeyword.wither` belongs to `MechanicKeyword.all`. -/
theorem wither_mem_all : MechanicKeyword.wither ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .wither

/-- CR 702.80a: `MechanicKeyword.ofName?` parses `"wither"` to `some .wither`. -/
theorem wither_ofName? : MechanicKeyword.ofName? "wither" = some .wither := rfl

/-- CR 702.80d: Multiple instances of wither on the same object are redundant
(`MechanicKeyword.isCumulative = false`). -/
theorem wither_not_cumulative : MechanicKeyword.wither.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.80a: Canonical Oracle text name of `SimpleKeyword.mechanic .wither`. -/
theorem wither_oracleName :
    (SimpleKeyword.mechanic .wither).oracleName = "wither" := rfl

/-- CR 702.80a: `SimpleKeyword.mechanic .wither` belongs to `SimpleKeyword.all`. -/
theorem wither_mem_all : SimpleKeyword.mechanic .wither ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .wither)

/-- CR 702.80a: `SimpleKeyword.ofName?` parses `"wither"` to `some (.mechanic .wither)`. -/
theorem wither_ofName? :
    SimpleKeyword.ofName? "wither" = some (.mechanic .wither) := by
  unfold SimpleKeyword.ofName?
  have htr : "wither".trimAscii.copy = "wither" :=
    trimAscii_copy_eq_self_of_no_ws "wither" (by decide)
  have hlow : "wither".map Char.toLower = "wither" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.80a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Wither"` to
`some (.mechanic .wither)`. -/
theorem wither_ofName?_title :
    SimpleKeyword.ofName? "Wither" = some (.mechanic .wither) := by
  unfold SimpleKeyword.ofName?
  have htr : "Wither".trimAscii.copy = "Wither" :=
    trimAscii_copy_eq_self_of_no_ws "Wither" (by decide)
  have hlow : "Wither".map Char.toLower = "wither" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.80a: `SimpleKeyword.ofName?` parses uppercase `"WITHER"` to
`some (.mechanic .wither)`. -/
theorem wither_ofName?_upper :
    SimpleKeyword.ofName? "WITHER" = some (.mechanic .wither) := by
  unfold SimpleKeyword.ofName?
  have htr : "WITHER".trimAscii.copy = "WITHER" :=
    trimAscii_copy_eq_self_of_no_ws "WITHER" (by decide)
  have hlow : "WITHER".map Char.toLower = "wither" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.80d: Multiple instances of wither on the same object are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem wither_not_cumulative :
    (SimpleKeyword.mechanic .wither).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.80a: Layer-3 text-changing effects leave `Keyword.wither` unchanged. -/
theorem applyTextChanges_wither (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.wither = Keyword.wither :=
  applyTextChanges_simple (.mechanic .wither) tcs

/-- CR 612.2 / 613.1c / 702.80a: Layer-3 text-changing effects leave the global static rule
`StaticGameRule.allDamageDealtAsWither` unchanged. -/
theorem applyTextChanges_allDamageDealtAsWither (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs StaticGameRule.allDamageDealtAsWither =
      StaticGameRule.allDamageDealtAsWither := by
  change (if tcs.isEmpty then StaticGameRule.allDamageDealtAsWither else _) =
    StaticGameRule.allDamageDealtAsWither
  split <;> rfl

/-- CR 702.80a: Any `AstTransform` leaves `StaticGameRule.allDamageDealtAsWither` unchanged. -/
theorem mapStaticGameRule_allDamageDealtAsWither (t : AstTransform) :
    t.mapStaticGameRule .allDamageDealtAsWither = .allDamageDealtAsWither := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.80a: `KeywordAbility.ofSimpleName?` parses `"wither"` to `some Keyword.wither`. -/
theorem ofSimpleName?_wither :
    KeywordAbility.ofSimpleName? "wither" = some Keyword.wither := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "wither".trimAscii.copy = "wither" :=
    trimAscii_copy_eq_self_of_no_ws "wither" (by decide)
  have hlow : "wither".map Char.toLower = "wither" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.wither_ofName?]
  rfl

/-- CR 702.80a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Wither"` to
`some Keyword.wither`. -/
theorem ofSimpleName?_wither_title :
    KeywordAbility.ofSimpleName? "Wither" = some Keyword.wither := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Wither".trimAscii.copy = "Wither" :=
    trimAscii_copy_eq_self_of_no_ws "Wither" (by decide)
  have hlow : "Wither".map Char.toLower = "wither" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.wither_ofName?]
  rfl

/-- CR 702.80a: `KeywordAbility.ofSimpleName?` parses uppercase `"WITHER"` to
`some Keyword.wither`. -/
theorem ofSimpleName?_wither_upper :
    KeywordAbility.ofSimpleName? "WITHER" = some Keyword.wither := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "WITHER".trimAscii.copy = "WITHER" :=
    trimAscii_copy_eq_self_of_no_ws "WITHER" (by decide)
  have hlow : "WITHER".map Char.toLower = "wither" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.wither_ofName?]
  rfl

/-- CR 702.80a: `Keyword.wither` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .wither`. -/
theorem matchesTag_wither_simple_iff (sk : SimpleKeyword) :
    Keyword.wither.matchesTag (.simple sk) = true ↔ sk = .mechanic .wither :=
  matchesTag_simple_simple_iff (.mechanic .wither) sk

/-- CR 702.80a: `Keyword.wither` never matches any parameterized keyword tag. -/
theorem matchesTag_wither_param (pt : ParamKeywordTag) :
    Keyword.wither.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .wither) (by decide) pt

/-- CR 702.80a: Any keyword `kw` matches `.simple (.mechanic .wither)` iff `kw = Keyword.wither`. -/
theorem matchesTag_eq_simple_wither_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .wither)) = true ↔ kw = Keyword.wither :=
  matchesTag_eq_simple_iff (.mechanic .wither) kw

/-- CR 702.80a: `KeywordAbility.hasTag ks (.simple (.mechanic .wither))` agrees with
`KeywordAbility.hasWither ks`. -/
theorem hasTag_wither_eq_hasWither (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .wither)) = KeywordAbility.hasWither ks :=
  hasTag_simple_eq_hasSimple (.mechanic .wither) ks

/-- CR 702.80a: Wither is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, additional/alternative-cost, or spell-instruction
abilities). -/
theorem expand_wither_empty :
    KeywordAbility.expand Keyword.wither = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.80a: Layer-3 text-changing effects neither add nor remove wither
from any keyword array. -/
theorem hasWither_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasWither (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasWither ks :=
  hasSimple_applyTextChanges (.mechanic .wither) tcs ks

/-- CR 612.2 / 613.1c / 702.80a: Layer-3 text-changing effects preserve the exact number of
wither instances in any keyword array. -/
theorem countSimple_applyTextChanges_wither (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .wither) =
      KeywordAbility.countSimple ks (.mechanic .wither) :=
  countSimple_applyTextChanges (.mechanic .wither) tcs ks

/-! ### 2. CR 702.80d — Redundancy & Deduplication of Multiple Wither Instances -/

/-- CR 702.80d: Multiple instances of wither on the same object are redundant. -/
theorem wither_not_cumulative : Keyword.wither.isCumulative = false := rfl

/-- `KeywordAbility.hasWither ks = true` if and only if `Keyword.wither ∈ ks`. -/
theorem hasWither_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasWither ks = true ↔ Keyword.wither ∈ ks :=
  hasSimple_iff_mem (.mechanic .wither) ks

/-- `0 < KeywordAbility.countSimple ks (.mechanic .wither)` if and only if
`KeywordAbility.hasWither ks = true`. -/
theorem countSimple_wither_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .wither) ↔
      KeywordAbility.hasWither ks = true :=
  countSimple_pos_iff (.mechanic .wither) ks

/-- CR 702.80d: Adding `Keyword.wither` to a keyword array that already has wither is a no-op. -/
theorem add_wither_of_hasWither {ks : Array KeywordAbility}
    (h : KeywordAbility.hasWither ks = true) :
    KeywordAbility.add ks Keyword.wither = ks :=
  add_simple_of_hasSimple (.mechanic .wither) rfl h

/-- Adding `Keyword.wither` guarantees `hasWither = true`. -/
theorem add_wither_hasWither (ks : Array KeywordAbility) :
    KeywordAbility.hasWither (KeywordAbility.add ks Keyword.wither) = true :=
  add_simple_hasSimple (.mechanic .wither) rfl ks

/-- Adding any keyword `k` yields `hasWither = true` iff `ks` already had wither or
`k = Keyword.wither`. -/
theorem add_hasWither_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasWither (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasWither ks = true ∨ k = Keyword.wither :=
  add_hasSimple_iff (.mechanic .wither) ks k

/-- CR 702.80d: Merging two wither instances deduplicates to a single instance. -/
theorem merge_wither_dup :
    KeywordAbility.merge #[Keyword.wither] #[Keyword.wither] = #[Keyword.wither] :=
  merge_simple_dup (.mechanic .wither) rfl

/-- CR 702.80d: Merging `#[Keyword.wither]` into an array that already has wither is a no-op. -/
theorem merge_wither_of_hasWither {ks : Array KeywordAbility}
    (h : KeywordAbility.hasWither ks = true) :
    KeywordAbility.merge ks #[Keyword.wither] = ks :=
  merge_simple_of_hasSimple (.mechanic .wither) rfl h

/-- Merging two keyword arrays has wither iff either input array has wither. -/
theorem merge_hasWither_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasWither (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasWither a = true ∨ KeywordAbility.hasWither b = true :=
  merge_hasSimple_iff (.mechanic .wither) a b

/-- CR 702.80d: Adding `Keyword.wither` to an array with at most one wither instance produces
exactly one wither instance (never two). -/
theorem countSimple_add_wither_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .wither) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.wither) (.mechanic .wither) = 1 :=
  countSimple_add_simple_of_le_one (.mechanic .wither) rfl hle

/-- CR 702.80d: Adding any keyword `k` to an array with at most one wither instance preserves
`countSimple ... (.mechanic .wither) ≤ 1`. -/
theorem countSimple_add_wither_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .wither) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .wither) ≤ 1 :=
  countSimple_add_le_one (.mechanic .wither) rfl ks k hle

/-- CR 702.80d: Merging any keyword array `b` (even containing repeated wither entries) into an
array `a` with at most one wither instance never exceeds one wither instance. -/
theorem countSimple_merge_wither_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .wither) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .wither) ≤ 1 :=
  countSimple_merge_le_one (.mechanic .wither) rfl a b hle

/-- `KeywordAbility.mergeAll kss` has wither iff some input array in `kss` has wither. -/
theorem mergeAll_hasWither_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasWither (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasWither ks = true :=
  mergeAll_hasSimple_iff (.mechanic .wither) kss

/-- CR 702.80d: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.wither` instance, regardless of how many wither entries appear across `kss`. -/
theorem countSimple_mergeAll_wither_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .wither) ≤ 1 :=
  countSimple_mergeAll_le_one (.mechanic .wither) rfl kss

end KeywordAbility

/-! ### 3. CR 113.7a / 702.80b — LKI `EventObject` Consistency & `viewHasKeywordWith` -/

namespace EventObject

/-- CR 113.7a / 702.80a–b: `EventObject.hasSimpleKeyword o (.mechanic .wither)` agrees with
`KeywordAbility.hasWither o.keywords`. -/
theorem hasSimpleKeyword_wither_eq_hasWither (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .wither) = KeywordAbility.hasWither o.keywords := rfl

/-- CR 113.7a / 702.80a–b: `o.hasSimpleKeyword (.mechanic .wither) = true` if and only if
`Keyword.wither ∈ o.keywords`. -/
theorem hasSimpleKeyword_wither_iff_mem (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .wither) = true ↔ Keyword.wither ∈ o.keywords :=
  KeywordAbility.hasWither_iff_mem o.keywords

/-- CR 113.7a / 702.80b: Reconstructing a `CardDef` from an `EventObject` with `printed = none`
preserves wither (neither changeling merging nor toxic injection adds or removes wither). -/
theorem hasSimpleKeyword_wither_toCardDef_none (o : EventObject) (hpr : o.printed = none) :
    o.toCardDef.hasSimpleKeyword (.mechanic .wither) =
      o.hasSimpleKeyword (.mechanic .wither) := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasWither (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasWither kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasWither_push]
      change (KeywordAbility.hasWither kws || false) = KeywordAbility.hasWither kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasWither
      (if o.changeling = true then KeywordAbility.merge o.keywords #[Keyword.changeling]
       else o.keywords) = KeywordAbility.hasWither o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasWither_iff]
      have hne : KeywordAbility.hasWither #[Keyword.changeling] = false := by
        rw [hasWither_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasWither o.toCardDef.keywords = KeywordAbility.hasWither o.keywords
  unfold EventObject.toCardDef
  simp only [hpr]
  rw [htoxic, hch]

/-- CR 113.7a / 702.80b: Reconstructing a `CardDef` from an `EventObject` with `printed = some c`
yields `c.hasSimpleKeyword (.mechanic .wither)`. -/
theorem hasSimpleKeyword_wither_toCardDef_some (o : EventObject) (c : CardDef)
    (hpr : o.printed = some c) :
    o.toCardDef.hasSimpleKeyword (.mechanic .wither) =
      c.hasSimpleKeyword (.mechanic .wither) := by
  unfold EventObject.toCardDef
  simp [hpr]

end EventObject

namespace EvalExpr

/-- CR 113.7a / 702.80a–b: Evaluating an `ObjectPred.hasKeyword` wither test against any LKI
`EventObject` view agrees with `KeywordAbility.hasWither eo.keywords`. -/
theorem viewHasKeywordWith_lki_wither (ops : CharacteristicOps) (g : Game)
    (eo : EventObject) :
    viewHasKeywordWith ops g (.lki eo) (.simple (.mechanic .wither)) =
      KeywordAbility.hasWither eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_wither_eq_hasWither]
  cases KeywordAbility.hasWither eo.keywords <;> rfl

/-- CR 113.7a / 702.80a–b: Evaluating an `ObjectPred.hasKeyword` wither test against any live
LKI-snapshot `GameObject` view (`o.isLkiSnapshot = true`) agrees with
`KeywordAbility.hasWither o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_wither (ops : CharacteristicOps) (g : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops g (.live o) (.simple (.mechanic .wither)) =
      KeywordAbility.hasWither o.printed.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  simp only [hlki, ↓reduceIte]
  unfold Game.staticLkiHasKeyword
  rw [KeywordAbility.hasTag_wither_eq_hasWither]
  cases KeywordAbility.hasWither o.printed.keywords <;> rfl

end EvalExpr

/-! ### 4. CR 122.1b — No Wither Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.wither`. -/
theorem grantedKeyword?_ne_wither (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.wither :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.wither rfl

end CounterKind

namespace Game

/-- CR 113.7a / 702.80a–b: `staticLkiHasKeyword` for the wither tag agrees with
`KeywordAbility.hasWither` on the LKI snapshot's frozen keywords. -/
theorem staticLkiHasKeyword_wither (o : GameObject) :
    staticLkiHasKeyword o (.simple (.mechanic .wither)) =
      KeywordAbility.hasWither o.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_wither_eq_hasWither]
  cases KeywordAbility.hasWither o.printed.keywords <;> rfl

/-- CR 122.1b / 702.80a: Keyword counters on `o` never grant `Keyword.wither`. -/
theorem keywordCounterAbilities_hasWither_false (o : GameObject) :
    KeywordAbility.hasWither (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .wither)
    CounterKind.grantedKeyword?_ne_wither o

/-- CR 122.1b / 702.80d: `keywordCounterAbilities o` always contains zero `Keyword.wither`
instances. -/
theorem keywordCounterAbilities_wither_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .wither) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .wither)
    CounterKind.grantedKeyword?_ne_wither o

/-! ### 5. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.80a–d / 708.2a — Layer 6 -/

/-- CR 113.6: Because wither does not state which zones it functions in, `keywordFunctionsInZone`
applies the CR 113.6 default and classifies `Keyword.wither` as battlefield-only (consulted by
`extractNonBattlefieldSelfL6` for off-battlefield `Max speed —` self-grants under CR 702.178b /
113.6c). Printed/copied wither on non-battlefield objects (stack, graveyard, hand, exile, library,
command, etc.) is preserved separately by `baseKeywordsWithCounters` and `mkLayer6InitState` so
the wither damage result applies from every zone per CR 702.80c. -/
theorem keywordFunctionsInZone_wither (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.wither = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.80a: Any multiplicity of `Keyword.wither` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_wither_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.wither) = #[] :=
  expandedKeywordTriggers_replicate_empty Keyword.wither rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.wither`. -/
theorem resolveProtectionKeywords_hasWither (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasWither (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasWither ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .wither) src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.wither`. -/
theorem resolveProtectionKeywords_countSimple_wither (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) (.mechanic .wither) =
      KeywordAbility.countSimple ks (.mechanic .wither) :=
  resolveProtectionKeywords_countSimple (.mechanic .wither) src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.80a–b: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded wither status. -/
theorem baseKeywordsWithCounters_lki_hasWither (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasWither (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasWither o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .wither) g o hlki

/-- CR 708.2a / 122.1b / 702.80a: A face-down masked non-LKI object has no wither in
`baseKeywordsWithCounters` (printed wither is masked and no keyword counter grants wither). -/
theorem baseKeywordsWithCounters_faceDown_hasWither_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasWither (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .wither)
    CounterKind.grantedKeyword?_ne_wither g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.80a,c: A face-up non-LKI object in ANY zone (`o.zone`
unconstrained) has wither in `baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card
has wither (regardless of Layer-3 text changes or counters). -/
theorem baseKeywordsWithCounters_faceUp_hasWither (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasWither (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasWither (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .wither)
    CounterKind.grantedKeyword?_ne_wither g o hlki hfd

/-- CR 113.7a / 702.80a–b: On an LKI snapshot, `Game.hasWither` evaluates directly to
`KeywordAbility.hasWither o.printed.keywords`. -/
theorem hasWither_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasWither o = KeywordAbility.hasWither o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .wither) g o hlki

/-- CR 113.7a / 608.2h / 702.80b: Reconstructing an LKI `GameObject` from an `EventObject`
snapshot via `lkiEventObjectAsGameObject` preserves its exact wither status (neither changeling
merging nor toxic injection alters wither). -/
theorem hasWither_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasWither (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasWither eo.keywords := by
  have hlki : (lkiEventObjectAsGameObject eo prepared).isLkiSnapshot = true := rfl
  rw [hasWither_lkiSnapshot g _ hlki]
  change KeywordAbility.hasWither
      (let kws := if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
                  else eo.keywords
       if eo.toxic > 0 && KeywordAbility.toxicTotal kws == 0 then kws.push (.toxic eo.toxic)
       else kws) =
    KeywordAbility.hasWither eo.keywords
  have hchg : KeywordAbility.hasWither
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasWither eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasWither_iff]
      have hno : KeywordAbility.hasWither #[Keyword.changeling] = false := by
        rw [hasWither_eq_any_list]; rfl
      simp [hno]
  generalize hkws :
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = kws at hchg ⊢
  dsimp only
  split
  · rw [hasWither_push]
    have htox : (KeywordAbility.toxic eo.toxic == Keyword.wither) = false := rfl
    rw [htox, Bool.or_false]
    exact hchg
  · exact hchg

/-- CR 113.7a / 608.2h / 702.80b: `damageSourceObjectFromLki` preserves exact wither status. -/
theorem hasWither_damageSourceObjectFromLki (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasWither (damageSourceObjectFromLki eo prepared) =
      KeywordAbility.hasWither eo.keywords :=
  hasWither_lkiEventObjectAsGameObject g eo prepared

/-- CR 613.1f / 702.80a: `"loses all abilities"` (`AbilityRemoval.all`) removes wither. -/
theorem applyLayer6Removal_all_hasWither (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasWither (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .wither) trackKw isOnBf st

/-- CR 613.1f / 702.80a: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
wither unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_wither (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasWither
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasWither st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .wither) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.80a: `"loses [keywords]"` removes wither when `Keyword.wither ∈ ks`. -/
theorem applyLayer6Removal_loseWither_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.wither ∈ ks) :
    KeywordAbility.hasWither
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .wither) isOnBf ks st hmem

/-- CR 613.1f / 702.80a: `"loses [keywords]"` leaves wither untouched when
`Keyword.wither ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_wither (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.wither ∉ ks) :
    KeywordAbility.hasWither
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasWither st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .wither) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.80d: Layer-6 ability removals never increase the count of wither instances. -/
theorem applyLayer6Removal_countSimple_wither_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple
        (applyLayer6Removal trackKw isOnBf rem st).kw (.mechanic .wither) ≤
      KeywordAbility.countSimple st.kw (.mechanic .wither) :=
  applyLayer6Removal_countSimple_le (.mechanic .wither) trackKw isOnBf rem st

/-- CR 613.1f / 702.80a: Any Layer-6 entry whose `addKw` contains wither grants wither to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasWither_of_addWither (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasWither e.addKw = true) :
    KeywordAbility.hasWither (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .wither) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.80d: Applying any Layer-6 entry preserves the single-instance wither bound
`countSimple ... (.mechanic .wither) ≤ 1`. -/
theorem applyLayer6Entry_countSimple_wither_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .wither) ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw (.mechanic .wither) ≤ 1 :=
  applyLayer6Entry_countSimple_le_one (.mechanic .wither) rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.80a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasWither`. -/
theorem evalLayer6Fast_hasWither_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasWither (g.evalLayer6Fast o).kw =
      KeywordAbility.hasWither (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasWither (g.evalLayer6Fast_kw o)

/-- CR 113.7a / 613.1f / 702.80a–c: `Game.snapshot g o` records the exact Layer-6 wither status
from `Game.evalLayer6Fast g o`, across every zone. -/
theorem snapshot_hasWither_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasWither (g.snapshot o).keywords =
      KeywordAbility.hasWither (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.80a–c: `Game.snapshot g o` agrees with full Layer-6 evaluation
`Game.evalLayer6 g o` on `KeywordAbility.hasWither`. -/
theorem snapshot_hasWither_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasWither (g.snapshot o).keywords =
      KeywordAbility.hasWither (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasWither_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.80a–c: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` yields the exact Layer-6 wither status from `g.evalLayer6 o`. -/
theorem hasWither_lkiEventObjectAsGameObject_snapshot (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    g.hasWither (lkiEventObjectAsGameObject (g.snapshot o) prepared) =
      KeywordAbility.hasWither (g.evalLayer6 o).kw :=
  (hasWither_lkiEventObjectAsGameObject g (g.snapshot o) prepared).trans
    (snapshot_hasWither_eq_evalLayer6 g o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed wither. -/
theorem mkLayer6InitState_masked_hasWither (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasWither
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .wither) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.80a,c: For any unmasked, unstripped object in ANY zone (`o.zone`
unconstrained), `mkLayer6InitState` preserves `KeywordAbility.hasWither bc.keywords` when
tracking keywords (`trackKw = true`), regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasWither (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasWither
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasWither bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .wither) mode true (by simp) o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.80d: `mkLayer6InitState` produces at most as many wither instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_wither_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw (.mechanic .wither) ≤
      KeywordAbility.countSimple bc.keywords (.mechanic .wither) :=
  mkLayer6InitState_countSimple_le (.mechanic .wither) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.80d: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of wither instances. -/
theorem finalizeLayer6State_countSimple_wither_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        (.mechanic .wither) ≤
      KeywordAbility.countSimple st.kw (.mechanic .wither) :=
  finalizeLayer6State_countSimple_le (.mechanic .wither) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.80d: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... (.mechanic .wither) ≤ 1` across arbitrary numbers of grants,
counters, and removals. -/
theorem evalLayer6Loop_countSimple_wither_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .wither) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .wither) ≤ 1 :=
  evalLayer6Loop_countSimple_le_one (.mechanic .wither) rfl mode trackKw isOnBf tsOf
    entryApplies fuel rem cur hle

/-- CR 613.1f / 702.80d: `runLayer6Entries` preserves `countSimple ... (.mechanic .wither) ≤ 1`
whenever `initState` has at most one wither instance and `finalize` does not increase wither
count. -/
theorem runLayer6Entries_countSimple_wither_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .wither) ≤
      KeywordAbility.countSimple s.kw (.mechanic .wither))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .wither) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .wither) ≤ 1 :=
  runLayer6Entries_countSimple_le_one (.mechanic .wither) rfl needStaticsTs mode trackKw isOnBf
    oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.80d: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one wither
instance on any object whose base card (or LKI snapshot) has at most one printed wither
instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_wither_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .wither) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .wither) ≤ 1 :=
  evalLayer6Aux_countSimple_le_one (.mechanic .wither) rfl g needStaticsTs mode fuel o hle

/-- CR 702.80d / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.wither`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed wither instance. -/
theorem evalLayer6Fast_wither_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .wither) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw (.mechanic .wither) ≤ 1 :=
  evalLayer6Fast_countSimple_le_one (.mechanic .wither) rfl g o hle

/-- CR 702.80d / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.wither`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed wither instance. -/
theorem evalLayer6_wither_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .wither) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw (.mechanic .wither) ≤ 1 :=
  evalLayer6_countSimple_le_one (.mechanic .wither) rfl g o hle

/-- CR 702.80d / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.wither`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed wither instance. -/
theorem currentKeywords_wither_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .wither) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .wither) ≤ 1 :=
  currentKeywords_countSimple_le_one (.mechanic .wither) rfl g o hle

/-- CR 702.80d / 613.1f: Exact wither-instance count in `Game.currentKeywords g o` (`1` if
`g.hasWither o = true` and `0` if `g.hasWither o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed wither instance (`hle`). -/
theorem currentKeywords_wither_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .wither) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .wither) =
      if g.hasWither o then 1 else 0 :=
  currentKeywords_countSimple (.mechanic .wither) rfl g o hle

end Game
end Mtg.Engine
