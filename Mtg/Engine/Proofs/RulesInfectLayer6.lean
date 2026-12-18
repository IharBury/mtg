import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.90 Infect AST, Redundancy, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesInfectLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.90 (Infect)** (subrules **CR 702.90a–f** on the 6 November 2026 Comprehensive
Rules, completely off `Mtg.Engine.Game`, `Mtg.Engine.OracleParser`, and `Mtg.Engine.CardPrint`):

- **CR 702.90a** (static ability AST, `MechanicKeyword.infect` / `SimpleKeyword.mechanic .infect`
  canonical Oracle name `"infect"` and parsing across lowercase/title/uppercase forms, `KeywordTag`
  matching and `hasTag` equivalence with `KeywordAbility.hasInfect`, empty `KeywordAbility.expand`,
  zero expanded triggers, and Layer-3 text-change invariance across `Keyword.infect`, `hasInfect`,
  and `countSimple`)
- **CR 702.90d** (`EventObject` / `staticLkiHasKeyword` / `viewHasKeywordWith` LKI consistency)
- **CR 702.90f** (redundancy of multiple instances on the same object: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... (.mechanic .infect) ≤ 1`,
  and end-to-end Layer-6 `currentKeywords_infect_count_le_one` / `currentKeywords_infect_count`)
- **CR 122.1b** (no keyword counter grants infect: `CounterKind.grantedKeyword?_ne_infect`,
  `keywordCounterAbilities_hasInfect_false`, and `keywordCounterAbilities_infect_count_zero`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.90a,d–f / 708.2a**
  (CR 113.6 default battlefield-only grant filtering in `keywordFunctionsInZone`—consulted by
  `extractNonBattlefieldSelfL6` for off-battlefield `Max speed —` self-grants under CR 702.178b /
  113.6c—while preserving printed/copied infect across ALL zones in `baseKeywordsWithCounters` and
  `mkLayer6InitState` per CR 702.90e, `resolveProtectionKeywords`, `hasInfect_lkiSnapshot`,
  `hasInfect_lkiEventObjectAsGameObject`, `hasInfect_damageSourceObjectFromLki`,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` / `evalLayer6Loop` /
  `runLayer6Entries` / `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6` agreement, and
  `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesInfect`, which adds multi-zone & LKI damage-source
resolution (`Game.damageSourceHasInfect`), combat & noncombat player poison-counter replacement
(`Game.dealCombatStepToPlayerDealt`, `Game.dealCombatStepToPlayerPrevented`,
`Game.dealDamageToPlayer`, `Game.applyDeferredClampedDamageLossSince`), combat & noncombat
creature `-1 / -1`-counter damage replacement (`Game.applyMarkedDamage`, `Game.markDamageOn`,
`Game.dealCombatStepToCreature`, `Game.dealDamageToPermanentCore`), poison-counter and
`-1 / -1`-counter state reducers, Layer-7c P/T reduction, cleanup persistence, and
CR 104.3d / 704.5c,f,g,h,q / 704.6b / 810.8a,d / 810.10 / 702.2b / 702.12b state-based action
theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.infect` -/

theorem hasInfect_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasInfect ks = ks.toList.any (· == Keyword.infect) :=
  KeywordAbility.hasSimple_eq_any_list ks (.mechanic .infect)

theorem hasInfect_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasInfect (a.push k) =
      (KeywordAbility.hasInfect a || (k == Keyword.infect)) :=
  KeywordAbility.hasSimple_push a k (.mechanic .infect)

/-! ### 1. CR 702.90a — Static Ability AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.90a: Canonical Oracle text name of `MechanicKeyword.infect`. -/
theorem infect_oracleName : MechanicKeyword.infect.oracleName = "infect" := rfl

/-- CR 702.90a: `MechanicKeyword.infect` belongs to `MechanicKeyword.all`. -/
theorem infect_mem_all : MechanicKeyword.infect ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .infect

/-- CR 702.90a: `MechanicKeyword.ofName?` parses `"infect"` to `some .infect`. -/
theorem infect_ofName? : MechanicKeyword.ofName? "infect" = some .infect := rfl

/-- CR 702.90f: Multiple instances of infect on the same object are redundant
(`MechanicKeyword.isCumulative = false`). -/
theorem infect_not_cumulative : MechanicKeyword.infect.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.90a: Canonical Oracle text name of `SimpleKeyword.mechanic .infect`. -/
theorem infect_oracleName :
    (SimpleKeyword.mechanic .infect).oracleName = "infect" := rfl

/-- CR 702.90a: `SimpleKeyword.mechanic .infect` belongs to `SimpleKeyword.all`. -/
theorem infect_mem_all : SimpleKeyword.mechanic .infect ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .infect)

/-- CR 702.90a: `SimpleKeyword.ofName?` parses `"infect"` to `some (.mechanic .infect)`. -/
theorem infect_ofName? :
    SimpleKeyword.ofName? "infect" = some (.mechanic .infect) := by
  unfold SimpleKeyword.ofName?
  have htr : "infect".trimAscii.copy = "infect" :=
    trimAscii_copy_eq_self_of_no_ws "infect" (by decide)
  have hlow : "infect".map Char.toLower = "infect" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.90a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Infect"` to
`some (.mechanic .infect)`. -/
theorem infect_ofName?_title :
    SimpleKeyword.ofName? "Infect" = some (.mechanic .infect) := by
  unfold SimpleKeyword.ofName?
  have htr : "Infect".trimAscii.copy = "Infect" :=
    trimAscii_copy_eq_self_of_no_ws "Infect" (by decide)
  have hlow : "Infect".map Char.toLower = "infect" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.90a: `SimpleKeyword.ofName?` parses uppercase `"INFECT"` to
`some (.mechanic .infect)`. -/
theorem infect_ofName?_upper :
    SimpleKeyword.ofName? "INFECT" = some (.mechanic .infect) := by
  unfold SimpleKeyword.ofName?
  have htr : "INFECT".trimAscii.copy = "INFECT" :=
    trimAscii_copy_eq_self_of_no_ws "INFECT" (by decide)
  have hlow : "INFECT".map Char.toLower = "infect" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.90f: Multiple instances of infect on the same object are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem infect_not_cumulative :
    (SimpleKeyword.mechanic .infect).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.90a: Layer-3 text-changing effects leave `Keyword.infect` unchanged. -/
theorem applyTextChanges_infect (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.infect = Keyword.infect :=
  applyTextChanges_simple (.mechanic .infect) tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.90a: `KeywordAbility.ofSimpleName?` parses `"infect"` to `some Keyword.infect`. -/
theorem ofSimpleName?_infect :
    KeywordAbility.ofSimpleName? "infect" = some Keyword.infect := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "infect".trimAscii.copy = "infect" :=
    trimAscii_copy_eq_self_of_no_ws "infect" (by decide)
  have hlow : "infect".map Char.toLower = "infect" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.infect_ofName?]
  rfl

/-- CR 702.90a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Infect"` to
`some Keyword.infect`. -/
theorem ofSimpleName?_infect_title :
    KeywordAbility.ofSimpleName? "Infect" = some Keyword.infect := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Infect".trimAscii.copy = "Infect" :=
    trimAscii_copy_eq_self_of_no_ws "Infect" (by decide)
  have hlow : "Infect".map Char.toLower = "infect" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.infect_ofName?]
  rfl

/-- CR 702.90a: `KeywordAbility.ofSimpleName?` parses uppercase `"INFECT"` to
`some Keyword.infect`. -/
theorem ofSimpleName?_infect_upper :
    KeywordAbility.ofSimpleName? "INFECT" = some Keyword.infect := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "INFECT".trimAscii.copy = "INFECT" :=
    trimAscii_copy_eq_self_of_no_ws "INFECT" (by decide)
  have hlow : "INFECT".map Char.toLower = "infect" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.infect_ofName?]
  rfl

/-- CR 702.90a: `Keyword.infect` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .infect`. -/
theorem matchesTag_infect_simple_iff (sk : SimpleKeyword) :
    Keyword.infect.matchesTag (.simple sk) = true ↔ sk = .mechanic .infect :=
  matchesTag_simple_simple_iff (.mechanic .infect) sk

/-- CR 702.90a: `Keyword.infect` never matches any parameterized keyword tag. -/
theorem matchesTag_infect_param (pt : ParamKeywordTag) :
    Keyword.infect.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .infect) (by decide) pt

/-- CR 702.90a: Any keyword `kw` matches `.simple (.mechanic .infect)` iff `kw = Keyword.infect`. -/
theorem matchesTag_eq_simple_infect_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .infect)) = true ↔ kw = Keyword.infect :=
  matchesTag_eq_simple_iff (.mechanic .infect) kw

/-- CR 702.90a: `KeywordAbility.hasTag ks (.simple (.mechanic .infect))` agrees with
`KeywordAbility.hasInfect ks`. -/
theorem hasTag_infect_eq_hasInfect (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .infect)) = KeywordAbility.hasInfect ks :=
  hasTag_simple_eq_hasSimple (.mechanic .infect) ks

/-- CR 702.90a: Infect is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, additional/alternative-cost, or spell-instruction
abilities). -/
theorem expand_infect_empty :
    KeywordAbility.expand Keyword.infect = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.90a: Layer-3 text-changing effects neither add nor remove infect
from any keyword array. -/
theorem hasInfect_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasInfect (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasInfect ks :=
  hasSimple_applyTextChanges (.mechanic .infect) tcs ks

/-- CR 612.2 / 613.1c / 702.90a: Layer-3 text-changing effects preserve the exact number of
infect instances in any keyword array. -/
theorem countSimple_applyTextChanges_infect (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .infect) =
      KeywordAbility.countSimple ks (.mechanic .infect) :=
  countSimple_applyTextChanges (.mechanic .infect) tcs ks

/-! ### 2. CR 702.90f — Redundancy & Deduplication of Multiple Infect Instances -/

/-- CR 702.90f: Multiple instances of infect on the same object are redundant. -/
theorem infect_not_cumulative : Keyword.infect.isCumulative = false := rfl

/-- `KeywordAbility.hasInfect ks = true` if and only if `Keyword.infect ∈ ks`. -/
theorem hasInfect_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasInfect ks = true ↔ Keyword.infect ∈ ks :=
  hasSimple_iff_mem (.mechanic .infect) ks

/-- `0 < KeywordAbility.countSimple ks (.mechanic .infect)` if and only if
`KeywordAbility.hasInfect ks = true`. -/
theorem countSimple_infect_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .infect) ↔
      KeywordAbility.hasInfect ks = true :=
  countSimple_pos_iff (.mechanic .infect) ks

/-- CR 702.90f: Adding `Keyword.infect` to a keyword array that already has infect is a no-op. -/
theorem add_infect_of_hasInfect {ks : Array KeywordAbility}
    (h : KeywordAbility.hasInfect ks = true) :
    KeywordAbility.add ks Keyword.infect = ks :=
  add_simple_of_hasSimple (.mechanic .infect) rfl h

/-- Adding `Keyword.infect` guarantees `hasInfect = true`. -/
theorem add_infect_hasInfect (ks : Array KeywordAbility) :
    KeywordAbility.hasInfect (KeywordAbility.add ks Keyword.infect) = true :=
  add_simple_hasSimple (.mechanic .infect) rfl ks

/-- Adding any keyword `k` yields `hasInfect = true` iff `ks` already had infect or
`k = Keyword.infect`. -/
theorem add_hasInfect_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasInfect (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasInfect ks = true ∨ k = Keyword.infect :=
  add_hasSimple_iff (.mechanic .infect) ks k

/-- CR 702.90f: Merging two infect instances deduplicates to a single instance. -/
theorem merge_infect_dup :
    KeywordAbility.merge #[Keyword.infect] #[Keyword.infect] = #[Keyword.infect] :=
  merge_simple_dup (.mechanic .infect) rfl

/-- CR 702.90f: Merging `#[Keyword.infect]` into an array that already has infect is a no-op. -/
theorem merge_infect_of_hasInfect {ks : Array KeywordAbility}
    (h : KeywordAbility.hasInfect ks = true) :
    KeywordAbility.merge ks #[Keyword.infect] = ks :=
  merge_simple_of_hasSimple (.mechanic .infect) rfl h

/-- Merging two keyword arrays has infect iff either input array has infect. -/
theorem merge_hasInfect_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasInfect (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasInfect a = true ∨ KeywordAbility.hasInfect b = true :=
  merge_hasSimple_iff (.mechanic .infect) a b

/-- CR 702.90f: Adding `Keyword.infect` to an array with at most one infect instance produces
exactly one infect instance (never two). -/
theorem countSimple_add_infect_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .infect) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.infect) (.mechanic .infect) = 1 :=
  countSimple_add_simple_of_le_one (.mechanic .infect) rfl hle

/-- CR 702.90f: Adding any keyword `k` to an array with at most one infect instance preserves
`countSimple ... (.mechanic .infect) ≤ 1`. -/
theorem countSimple_add_infect_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .infect) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .infect) ≤ 1 :=
  countSimple_add_le_one (.mechanic .infect) rfl ks k hle

/-- CR 702.90f: Merging any keyword array `b` (even containing repeated infect entries) into an
array `a` with at most one infect instance never exceeds one infect instance. -/
theorem countSimple_merge_infect_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .infect) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .infect) ≤ 1 :=
  countSimple_merge_le_one (.mechanic .infect) rfl a b hle

/-- `KeywordAbility.mergeAll kss` has infect iff some input array in `kss` has infect. -/
theorem mergeAll_hasInfect_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasInfect (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasInfect ks = true :=
  mergeAll_hasSimple_iff (.mechanic .infect) kss

/-- CR 702.90f: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.infect` instance, regardless of how many infect entries appear across `kss`. -/
theorem countSimple_mergeAll_infect_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .infect) ≤ 1 :=
  countSimple_mergeAll_le_one (.mechanic .infect) rfl kss

end KeywordAbility

/-! ### 3. CR 113.7a / 702.90d — LKI `EventObject` Consistency & `viewHasKeywordWith` -/

namespace EventObject

/-- CR 113.7a / 702.90a,d: `EventObject.hasSimpleKeyword o (.mechanic .infect)` agrees with
`KeywordAbility.hasInfect o.keywords`. -/
theorem hasSimpleKeyword_infect_eq_hasInfect (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .infect) = KeywordAbility.hasInfect o.keywords := rfl

/-- CR 113.7a / 702.90a,d: `o.hasSimpleKeyword (.mechanic .infect) = true` if and only if
`Keyword.infect ∈ o.keywords`. -/
theorem hasSimpleKeyword_infect_iff_mem (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .infect) = true ↔ Keyword.infect ∈ o.keywords :=
  KeywordAbility.hasInfect_iff_mem o.keywords

/-- CR 113.7a / 702.90d: Reconstructing a `CardDef` from an `EventObject` with `printed = none`
preserves infect (neither changeling merging nor toxic injection adds or removes infect). -/
theorem hasSimpleKeyword_infect_toCardDef_none (o : EventObject) (hpr : o.printed = none) :
    o.toCardDef.hasSimpleKeyword (.mechanic .infect) =
      o.hasSimpleKeyword (.mechanic .infect) := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasInfect (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasInfect kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasInfect_push]
      change (KeywordAbility.hasInfect kws || false) = KeywordAbility.hasInfect kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasInfect
      (if o.changeling = true then KeywordAbility.merge o.keywords #[Keyword.changeling]
       else o.keywords) = KeywordAbility.hasInfect o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasInfect_iff]
      have hne : KeywordAbility.hasInfect #[Keyword.changeling] = false := by
        rw [hasInfect_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasInfect o.toCardDef.keywords = KeywordAbility.hasInfect o.keywords
  unfold EventObject.toCardDef
  simp only [hpr]
  rw [htoxic, hch]

/-- CR 113.7a / 702.90d: Reconstructing a `CardDef` from an `EventObject` with `printed = some c`
yields `c.hasSimpleKeyword (.mechanic .infect)`. -/
theorem hasSimpleKeyword_infect_toCardDef_some (o : EventObject) (c : CardDef)
    (hpr : o.printed = some c) :
    o.toCardDef.hasSimpleKeyword (.mechanic .infect) =
      c.hasSimpleKeyword (.mechanic .infect) := by
  unfold EventObject.toCardDef
  simp [hpr]

end EventObject

namespace EvalExpr

/-- CR 113.7a / 702.90a,d: Evaluating an `ObjectPred.hasKeyword` infect test against any LKI
`EventObject` view agrees with `KeywordAbility.hasInfect eo.keywords`. -/
theorem viewHasKeywordWith_lki_infect (ops : CharacteristicOps) (g : Game)
    (eo : EventObject) :
    viewHasKeywordWith ops g (.lki eo) (.simple (.mechanic .infect)) =
      KeywordAbility.hasInfect eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_infect_eq_hasInfect]
  cases KeywordAbility.hasInfect eo.keywords <;> rfl

/-- CR 113.7a / 702.90a,d: Evaluating an `ObjectPred.hasKeyword` infect test against any live
LKI-snapshot `GameObject` view (`o.isLkiSnapshot = true`) agrees with
`KeywordAbility.hasInfect o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_infect (ops : CharacteristicOps) (g : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops g (.live o) (.simple (.mechanic .infect)) =
      KeywordAbility.hasInfect o.printed.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  simp only [hlki, ↓reduceIte]
  unfold Game.staticLkiHasKeyword
  rw [KeywordAbility.hasTag_infect_eq_hasInfect]
  cases KeywordAbility.hasInfect o.printed.keywords <;> rfl

end EvalExpr

/-! ### 4. CR 122.1b — No Infect Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.infect`. -/
theorem grantedKeyword?_ne_infect (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.infect :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.infect rfl

end CounterKind

namespace Game

/-- CR 113.7a / 702.90a,d: `staticLkiHasKeyword` for the infect tag agrees with
`KeywordAbility.hasInfect` on the LKI snapshot's frozen keywords. -/
theorem staticLkiHasKeyword_infect (o : GameObject) :
    staticLkiHasKeyword o (.simple (.mechanic .infect)) =
      KeywordAbility.hasInfect o.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_infect_eq_hasInfect]
  cases KeywordAbility.hasInfect o.printed.keywords <;> rfl

/-- CR 122.1b / 702.90a: Keyword counters on `o` never grant `Keyword.infect`. -/
theorem keywordCounterAbilities_hasInfect_false (o : GameObject) :
    KeywordAbility.hasInfect (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .infect)
    CounterKind.grantedKeyword?_ne_infect o

/-- CR 122.1b / 702.90f: `keywordCounterAbilities o` always contains zero `Keyword.infect`
instances. -/
theorem keywordCounterAbilities_infect_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .infect) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .infect)
    CounterKind.grantedKeyword?_ne_infect o

/-! ### 5. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.90a,d–f / 708.2a — Layer 6 -/

/-- CR 113.6: Because infect does not state which zones it functions in, `keywordFunctionsInZone`
applies the CR 113.6 default and classifies `Keyword.infect` as battlefield-only (consulted by
`extractNonBattlefieldSelfL6` for off-battlefield `Max speed —` self-grants under CR 702.178b /
113.6c). Printed/copied infect on non-battlefield objects (stack, graveyard, hand, exile, library,
command, etc.) is preserved separately by `baseKeywordsWithCounters` and `mkLayer6InitState` so
the infect damage rules function from every zone per CR 702.90e. -/
theorem keywordFunctionsInZone_infect (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.infect = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.90a: Any multiplicity of `Keyword.infect` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_infect_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.infect) = #[] :=
  expandedKeywordTriggers_replicate_empty Keyword.infect rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.infect`. -/
theorem resolveProtectionKeywords_hasInfect (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasInfect (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasInfect ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .infect) src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.infect`. -/
theorem resolveProtectionKeywords_countSimple_infect (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) (.mechanic .infect) =
      KeywordAbility.countSimple ks (.mechanic .infect) :=
  resolveProtectionKeywords_countSimple (.mechanic .infect) src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.90a,d: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded infect status. -/
theorem baseKeywordsWithCounters_lki_hasInfect (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasInfect (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasInfect o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .infect) g o hlki

/-- CR 708.2a / 122.1b / 702.90a: A face-down masked non-LKI object has no infect in
`baseKeywordsWithCounters` (printed infect is masked and no keyword counter grants infect). -/
theorem baseKeywordsWithCounters_faceDown_hasInfect_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasInfect (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .infect)
    CounterKind.grantedKeyword?_ne_infect g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.90a,e: A face-up non-LKI object in ANY zone (`o.zone`
unconstrained) has infect in `baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card
has infect (regardless of Layer-3 text changes or counters). -/
theorem baseKeywordsWithCounters_faceUp_hasInfect (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasInfect (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasInfect (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .infect)
    CounterKind.grantedKeyword?_ne_infect g o hlki hfd

/-- CR 113.7a / 702.90a,d: On an LKI snapshot, `Game.hasInfect` evaluates directly to
`KeywordAbility.hasInfect o.printed.keywords`. -/
theorem hasInfect_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasInfect o = KeywordAbility.hasInfect o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .infect) g o hlki

/-- CR 113.7a / 608.2h / 702.90d: Reconstructing an LKI `GameObject` from an `EventObject`
snapshot via `lkiEventObjectAsGameObject` preserves its exact infect status (neither changeling
merging nor toxic injection alters infect). -/
theorem hasInfect_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasInfect (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasInfect eo.keywords := by
  have hlki : (lkiEventObjectAsGameObject eo prepared).isLkiSnapshot = true := rfl
  rw [hasInfect_lkiSnapshot g _ hlki]
  change KeywordAbility.hasInfect
      (let kws := if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
                  else eo.keywords
       if eo.toxic > 0 && KeywordAbility.toxicTotal kws == 0 then kws.push (.toxic eo.toxic)
       else kws) =
    KeywordAbility.hasInfect eo.keywords
  have hchg : KeywordAbility.hasInfect
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasInfect eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasInfect_iff]
      have hno : KeywordAbility.hasInfect #[Keyword.changeling] = false := by
        rw [hasInfect_eq_any_list]; rfl
      simp [hno]
  generalize hkws :
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = kws at hchg ⊢
  dsimp only
  split
  · rw [hasInfect_push]
    have htox : (KeywordAbility.toxic eo.toxic == Keyword.infect) = false := rfl
    rw [htox, Bool.or_false]
    exact hchg
  · exact hchg

/-- CR 113.7a / 608.2h / 702.90d: `damageSourceObjectFromLki` preserves exact infect status. -/
theorem hasInfect_damageSourceObjectFromLki (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasInfect (damageSourceObjectFromLki eo prepared) =
      KeywordAbility.hasInfect eo.keywords :=
  hasInfect_lkiEventObjectAsGameObject g eo prepared

/-- CR 613.1f / 702.90a: `"loses all abilities"` (`AbilityRemoval.all`) removes infect. -/
theorem applyLayer6Removal_all_hasInfect (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasInfect (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .infect) trackKw isOnBf st

/-- CR 613.1f / 702.90a: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
infect unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_infect (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasInfect
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasInfect st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .infect) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.90a: `"loses [keywords]"` removes infect when `Keyword.infect ∈ ks`. -/
theorem applyLayer6Removal_loseInfect_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.infect ∈ ks) :
    KeywordAbility.hasInfect
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .infect) isOnBf ks st hmem

/-- CR 613.1f / 702.90a: `"loses [keywords]"` leaves infect untouched when
`Keyword.infect ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_infect (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.infect ∉ ks) :
    KeywordAbility.hasInfect
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasInfect st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .infect) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.90f: Layer-6 ability removals never increase the count of infect instances. -/
theorem applyLayer6Removal_countSimple_infect_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple
        (applyLayer6Removal trackKw isOnBf rem st).kw (.mechanic .infect) ≤
      KeywordAbility.countSimple st.kw (.mechanic .infect) :=
  applyLayer6Removal_countSimple_le (.mechanic .infect) trackKw isOnBf rem st

/-- CR 613.1f / 702.90a: Any Layer-6 entry whose `addKw` contains infect grants infect to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasInfect_of_addInfect (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasInfect e.addKw = true) :
    KeywordAbility.hasInfect (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .infect) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.90f: Applying any Layer-6 entry preserves the single-instance infect bound
`countSimple ... (.mechanic .infect) ≤ 1`. -/
theorem applyLayer6Entry_countSimple_infect_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .infect) ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw (.mechanic .infect) ≤ 1 :=
  applyLayer6Entry_countSimple_le_one (.mechanic .infect) rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.90a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasInfect`. -/
theorem evalLayer6Fast_hasInfect_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasInfect (g.evalLayer6Fast o).kw =
      KeywordAbility.hasInfect (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasInfect (g.evalLayer6Fast_kw o)

/-- CR 113.7a / 613.1f / 702.90a,d,e: `Game.snapshot g o` records the exact Layer-6 infect status
from `Game.evalLayer6Fast g o`, across every zone. -/
theorem snapshot_hasInfect_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasInfect (g.snapshot o).keywords =
      KeywordAbility.hasInfect (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.90a,d,e: `Game.snapshot g o` agrees with full Layer-6 evaluation
`Game.evalLayer6 g o` on `KeywordAbility.hasInfect`. -/
theorem snapshot_hasInfect_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasInfect (g.snapshot o).keywords =
      KeywordAbility.hasInfect (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasInfect_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.90a,d,e: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` yields the exact Layer-6 infect status from `g.evalLayer6 o`. -/
theorem hasInfect_lkiEventObjectAsGameObject_snapshot (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    g.hasInfect (lkiEventObjectAsGameObject (g.snapshot o) prepared) =
      KeywordAbility.hasInfect (g.evalLayer6 o).kw :=
  (hasInfect_lkiEventObjectAsGameObject g (g.snapshot o) prepared).trans
    (snapshot_hasInfect_eq_evalLayer6 g o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed infect. -/
theorem mkLayer6InitState_masked_hasInfect (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasInfect
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .infect) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.90a,e: For any unmasked, unstripped object in ANY zone (`o.zone`
unconstrained), `mkLayer6InitState` preserves `KeywordAbility.hasInfect bc.keywords` when
tracking keywords (`trackKw = true`), regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasInfect (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasInfect
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasInfect bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .infect) mode true (by simp) o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.90f: `mkLayer6InitState` produces at most as many infect instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_infect_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw (.mechanic .infect) ≤
      KeywordAbility.countSimple bc.keywords (.mechanic .infect) :=
  mkLayer6InitState_countSimple_le (.mechanic .infect) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.90f: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of infect instances. -/
theorem finalizeLayer6State_countSimple_infect_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        (.mechanic .infect) ≤
      KeywordAbility.countSimple st.kw (.mechanic .infect) :=
  finalizeLayer6State_countSimple_le (.mechanic .infect) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.90f: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... (.mechanic .infect) ≤ 1` across arbitrary numbers of grants,
counters, and removals. -/
theorem evalLayer6Loop_countSimple_infect_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .infect) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .infect) ≤ 1 :=
  evalLayer6Loop_countSimple_le_one (.mechanic .infect) rfl mode trackKw isOnBf tsOf
    entryApplies fuel rem cur hle

/-- CR 613.1f / 702.90f: `runLayer6Entries` preserves `countSimple ... (.mechanic .infect) ≤ 1`
whenever `initState` has at most one infect instance and `finalize` does not increase infect
count. -/
theorem runLayer6Entries_countSimple_infect_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .infect) ≤
      KeywordAbility.countSimple s.kw (.mechanic .infect))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .infect) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .infect) ≤ 1 :=
  runLayer6Entries_countSimple_le_one (.mechanic .infect) rfl needStaticsTs mode trackKw isOnBf
    oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.90f: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one infect
instance on any object whose base card (or LKI snapshot) has at most one printed infect
instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_infect_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .infect) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .infect) ≤ 1 :=
  evalLayer6Aux_countSimple_le_one (.mechanic .infect) rfl g needStaticsTs mode fuel o hle

/-- CR 702.90f / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.infect`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed infect instance. -/
theorem evalLayer6Fast_infect_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .infect) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw (.mechanic .infect) ≤ 1 :=
  evalLayer6Fast_countSimple_le_one (.mechanic .infect) rfl g o hle

/-- CR 702.90f / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.infect`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed infect instance. -/
theorem evalLayer6_infect_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .infect) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw (.mechanic .infect) ≤ 1 :=
  evalLayer6_countSimple_le_one (.mechanic .infect) rfl g o hle

/-- CR 702.90f / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.infect`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed infect instance. -/
theorem currentKeywords_infect_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .infect) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .infect) ≤ 1 :=
  currentKeywords_countSimple_le_one (.mechanic .infect) rfl g o hle

/-- CR 702.90f / 613.1f: Exact infect-instance count in `Game.currentKeywords g o` (`1` if
`g.hasInfect o = true` and `0` if `g.hasInfect o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed infect instance (`hle`). -/
theorem currentKeywords_infect_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .infect) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .infect) =
      if g.hasInfect o then 1 else 0 :=
  currentKeywords_countSimple (.mechanic .infect) rfl g o hle

end Game
end Mtg.Engine
