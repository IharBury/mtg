import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.20 Vigilance AST, Counter, Layer-6 & Combat-Query Proofs (`Mtg.Engine.Proofs.RulesVigilanceLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.20 (Vigilance)** (`Game/Layers/CombatQueries.lean` +
`Game/Layers/Snapshot.lean` + `Proofs/LayersLayer6Agreement.lean`, completely off
`Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.20a** (static ability, AST, canonical name, `SimpleKeyword.ofName?`,
  `KeywordAbility.ofSimpleName?`, tag matching & `hasTag` equivalence, direct empty
  `KeywordAbility.expand`, zero expanded triggers, Layer-3 text-change invariance,
  and LKI `EventObject.hasSimpleKeyword` / `viewHasKeywordWith` / `staticLkiHasKeyword`
  consistency)
- **CR 702.20c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... .vigilance ≤ 1`,
  and `currentKeywords_vigilance_count_le_one` / `currentKeywords_vigilance_count`)
- **CR 122.1b** (vigilance keyword counters and single-instance deduplication)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a** (battlefield-only
  zone scope, `resolveProtectionKeywords`, `baseKeywordsWithCounters`, `hasVigilance_lkiSnapshot`,
  `hasVigilance_lkiEventObjectAsGameObject`, `mkLayer6InitState`, `applyLayer6Removal` /
  `applyLayer6Entry` / `finalizeLayer6State` / `evalLayer6Aux`, `evalLayer6Fast` vs.
  `evalLayer6`, and `Game.snapshot` agreement on vigilance)
- **CR 508.1a / 509.1a / 702.20a–b** (attacking and blocking tapped-status boundaries on
  `Game.canAttack` and `Game.canBlock`: vigilance does not allow an already-tapped creature
  to attack and does not bypass summoning sickness or defender, while remaining untapped
  preserves `Game.canBlock`'s untapped requirement).

Re-exported by `Mtg.Engine.Proofs.RulesVigilance`, which adds CR 702.20b / CR 508.1f
declare-attackers tapping, non-tapping, exertion-without-tapping, and zone-entry tapped-status
boundary proofs (`Game/Combat.lean`, `Game/State/`).
-/

namespace Mtg.Engine

/-! ### Private `BEq`, String & Array Helpers for `Keyword.vigilance` -/

private theorem simpleKeyword_beq_vigilance_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.vigilance) = true ↔ sk = .vigilance :=
  simpleKeyword_beq_iff sk .vigilance

private theorem keyword_beq_vigilance_iff (k : KeywordAbility) :
    (k == Keyword.vigilance) = true ↔ k = Keyword.vigilance :=
  keyword_beq_simple_iff k .vigilance

private theorem hasVigilance_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasVigilance ks = ks.toList.any (· == Keyword.vigilance) :=
  KeywordAbility.hasSimple_eq_any_list ks .vigilance

private theorem hasVigilance_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasVigilance (a.push k) =
      (KeywordAbility.hasVigilance a || (k == Keyword.vigilance)) :=
  KeywordAbility.hasSimple_push a k .vigilance

/-! ### 1. CR 702.20a — Static Ability AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.20a: Canonical Oracle text name of `SimpleKeyword.vigilance`. -/
theorem vigilance_oracleName :
    SimpleKeyword.vigilance.oracleName = "vigilance" := rfl

/-- CR 702.20a: `SimpleKeyword.vigilance` belongs to `SimpleKeyword.all`. -/
theorem vigilance_mem_all : SimpleKeyword.vigilance ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.20a: `SimpleKeyword.ofName?` parses `"vigilance"` to `some .vigilance`. -/
theorem vigilance_ofName? :
    SimpleKeyword.ofName? "vigilance" = some .vigilance := by
  unfold SimpleKeyword.ofName?
  have htr : "vigilance".trimAscii.copy = "vigilance" :=
    trimAscii_copy_eq_self_of_no_ws "vigilance" (by decide)
  have hlow : "vigilance".map Char.toLower = "vigilance" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.20a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Vigilance"` to
`some .vigilance`. -/
theorem vigilance_ofName?_title :
    SimpleKeyword.ofName? "Vigilance" = some .vigilance := by
  unfold SimpleKeyword.ofName?
  have htr : "Vigilance".trimAscii.copy = "Vigilance" :=
    trimAscii_copy_eq_self_of_no_ws "Vigilance" (by decide)
  have hlow : "Vigilance".map Char.toLower = "vigilance" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.20c: Multiple instances of vigilance on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem vigilance_not_cumulative :
    SimpleKeyword.vigilance.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.20a: Layer-3 text-changing effects leave `Keyword.vigilance`
unchanged. -/
theorem applyTextChanges_vigilance (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.vigilance = Keyword.vigilance :=
  applyTextChanges_simple .vigilance tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.20a: `KeywordAbility.ofSimpleName?` parses `"vigilance"` to
`some Keyword.vigilance`. -/
theorem ofSimpleName?_vigilance :
    KeywordAbility.ofSimpleName? "vigilance" = some Keyword.vigilance := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "vigilance".trimAscii.copy = "vigilance" :=
    trimAscii_copy_eq_self_of_no_ws "vigilance" (by decide)
  have hlow : "vigilance".map Char.toLower = "vigilance" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.vigilance_ofName?]
  rfl

/-- CR 702.20a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Vigilance"` to
`some Keyword.vigilance`. -/
theorem ofSimpleName?_vigilance_title :
    KeywordAbility.ofSimpleName? "Vigilance" = some Keyword.vigilance := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Vigilance".trimAscii.copy = "Vigilance" :=
    trimAscii_copy_eq_self_of_no_ws "Vigilance" (by decide)
  have hlow : "Vigilance".map Char.toLower = "vigilance" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.vigilance_ofName?]
  rfl

/-- CR 702.20a: `Keyword.vigilance` matches the simple keyword tag `.simple sk` if and only if
`sk = .vigilance`. -/
theorem matchesTag_vigilance_simple_iff (sk : SimpleKeyword) :
    Keyword.vigilance.matchesTag (.simple sk) = true ↔ sk = .vigilance :=
  matchesTag_simple_simple_iff .vigilance sk

/-- CR 702.20a: `Keyword.vigilance` never matches any parameterized keyword tag. -/
theorem matchesTag_vigilance_param (pt : ParamKeywordTag) :
    Keyword.vigilance.matchesTag (.param pt) = false :=
  matchesTag_simple_param .vigilance (by decide) pt

/-- CR 702.20a: A keyword `kw` matches the vigilance tag `.simple .vigilance` if and only if
`kw = Keyword.vigilance`. -/
theorem matchesTag_eq_simple_vigilance_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple .vigilance) = true ↔ kw = Keyword.vigilance := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.vigilance) = true ↔
      KeywordAbility.simple sk = Keyword.vigilance
    rw [simpleKeyword_beq_vigilance_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.20a: `KeywordAbility.hasTag ks (.simple .vigilance)` agrees with
`KeywordAbility.hasVigilance ks`. -/
theorem hasTag_vigilance_eq_hasVigilance (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple .vigilance) = KeywordAbility.hasVigilance ks := by
  unfold KeywordAbility.hasTag
  rw [hasVigilance_eq_any_list, ← Array.any_toList]
  have hfun : (fun kw : KeywordAbility => kw.matchesTag (.simple .vigilance)) =
      (fun kw : KeywordAbility => kw == Keyword.vigilance) := by
    funext kw
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_vigilance_iff kw).trans (keyword_beq_vigilance_iff kw).symm)
  exact congrArg (List.any ks.toList) hfun

/-- CR 702.20a: Vigilance is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_vigilance_empty :
    KeywordAbility.expand Keyword.vigilance = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.20a: Layer-3 text-changing effects neither add nor remove vigilance
from any keyword array. -/
theorem hasVigilance_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasVigilance (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasVigilance ks :=
  hasSimple_applyTextChanges .vigilance tcs ks

/-- CR 612.2 / 613.1c / 702.20a: Layer-3 text-changing effects preserve the exact number of
vigilance instances in any keyword array. -/
theorem countSimple_applyTextChanges_vigilance (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .vigilance =
      KeywordAbility.countSimple ks .vigilance :=
  countSimple_applyTextChanges .vigilance tcs ks

/-! ### 2. CR 702.20c — Redundancy & Deduplication of Multiple Vigilance Instances -/

/-- CR 702.20c: Multiple instances of vigilance on the same creature are redundant. -/
theorem vigilance_not_cumulative : Keyword.vigilance.isCumulative = false := rfl

/-- `KeywordAbility.hasVigilance ks = true` if and only if `Keyword.vigilance ∈ ks`. -/
theorem hasVigilance_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasVigilance ks = true ↔ Keyword.vigilance ∈ ks :=
  hasSimple_iff_mem .vigilance ks

/-- `0 < KeywordAbility.countSimple ks .vigilance` if and only if
`KeywordAbility.hasVigilance ks = true`. -/
theorem countSimple_vigilance_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .vigilance ↔
      KeywordAbility.hasVigilance ks = true :=
  countSimple_pos_iff .vigilance ks

/-- CR 702.20c: Adding `Keyword.vigilance` to a keyword array that already has vigilance is a
no-op. -/
theorem add_vigilance_of_hasVigilance {ks : Array KeywordAbility}
    (h : KeywordAbility.hasVigilance ks = true) :
    KeywordAbility.add ks Keyword.vigilance = ks :=
  add_simple_of_hasSimple .vigilance rfl h

/-- Adding `Keyword.vigilance` guarantees `hasVigilance = true`. -/
theorem add_vigilance_hasVigilance (ks : Array KeywordAbility) :
    KeywordAbility.hasVigilance (KeywordAbility.add ks Keyword.vigilance) = true :=
  add_simple_hasSimple .vigilance rfl ks

/-- Adding any keyword `k` yields `hasVigilance = true` iff `ks` already had vigilance or
`k = Keyword.vigilance`. -/
theorem add_hasVigilance_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasVigilance (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasVigilance ks = true ∨ k = Keyword.vigilance :=
  add_hasSimple_iff .vigilance ks k

/-- CR 702.20c: Merging two vigilance instances deduplicates to a single instance. -/
theorem merge_vigilance_dup :
    KeywordAbility.merge #[Keyword.vigilance] #[Keyword.vigilance] =
      #[Keyword.vigilance] :=
  merge_simple_dup .vigilance rfl

/-- CR 702.20c: Merging `#[Keyword.vigilance]` into an array that already has vigilance is a
no-op. -/
theorem merge_vigilance_of_hasVigilance {ks : Array KeywordAbility}
    (h : KeywordAbility.hasVigilance ks = true) :
    KeywordAbility.merge ks #[Keyword.vigilance] = ks :=
  merge_simple_of_hasSimple .vigilance rfl h

/-- Merging two keyword arrays has vigilance iff either input array has vigilance. -/
theorem merge_hasVigilance_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasVigilance (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasVigilance a = true ∨ KeywordAbility.hasVigilance b = true :=
  merge_hasSimple_iff .vigilance a b

/-- CR 702.20c: Adding `Keyword.vigilance` to an array with at most one vigilance instance
produces exactly one vigilance instance (never two). -/
theorem countSimple_add_vigilance_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .vigilance ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.vigilance) .vigilance = 1 :=
  countSimple_add_simple_of_le_one .vigilance rfl hle

/-- CR 702.20c: Adding any keyword `k` to an array with at most one vigilance instance preserves
`countSimple ... .vigilance ≤ 1`. -/
theorem countSimple_add_vigilance_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .vigilance ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .vigilance ≤ 1 :=
  countSimple_add_le_one .vigilance rfl ks k hle

/-- CR 702.20c: Merging any keyword array `b` (even containing repeated vigilance entries) into
an array `a` with at most one vigilance instance never exceeds one vigilance instance. -/
theorem countSimple_merge_vigilance_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .vigilance ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .vigilance ≤ 1 :=
  countSimple_merge_le_one .vigilance rfl a b hle

/-- `KeywordAbility.mergeAll kss` has vigilance iff some input array in `kss` has vigilance. -/
theorem mergeAll_hasVigilance_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasVigilance (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasVigilance ks = true :=
  mergeAll_hasSimple_iff .vigilance kss

/-- CR 702.20c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.vigilance` instance, regardless of how many vigilance entries appear across `kss`. -/
theorem countSimple_mergeAll_vigilance_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .vigilance ≤ 1 :=
  countSimple_mergeAll_le_one .vigilance rfl kss

end KeywordAbility

/-! ### 3. CR 113.7a — LKI `EventObject` Consistency & `viewHasKeywordWith` -/

namespace EventObject

/-- CR 702.20a / 113.7a: `EventObject.hasSimpleKeyword o .vigilance` agrees with
`KeywordAbility.hasVigilance` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_vigilance_eq_hasVigilance (o : EventObject) :
    o.hasSimpleKeyword .vigilance = KeywordAbility.hasVigilance o.keywords := rfl

/-- CR 702.20a / 113.7a: `o.hasSimpleKeyword .vigilance = true` iff
`Keyword.vigilance ∈ o.keywords`. -/
theorem hasSimpleKeyword_vigilance_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .vigilance = true ↔ Keyword.vigilance ∈ o.keywords :=
  KeywordAbility.hasVigilance_iff_mem o.keywords

/-- CR 113.7a / 702.20a: Reconstructing a `CardDef` from an `EventObject` with `printed = none`
preserves vigilance (neither changeling merging nor toxic injection adds or removes
vigilance). -/
theorem hasSimpleKeyword_vigilance_toCardDef_none (o : EventObject) (hpr : o.printed = none) :
    o.toCardDef.hasSimpleKeyword .vigilance = o.hasSimpleKeyword .vigilance := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasVigilance (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasVigilance kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasVigilance_push]
      change (KeywordAbility.hasVigilance kws || false) = KeywordAbility.hasVigilance kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasVigilance
      (if o.changeling = true then KeywordAbility.merge o.keywords #[Keyword.changeling]
       else o.keywords) = KeywordAbility.hasVigilance o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasVigilance_iff]
      have hne : KeywordAbility.hasVigilance #[Keyword.changeling] = false := by
        rw [hasVigilance_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasVigilance o.toCardDef.keywords =
    KeywordAbility.hasVigilance o.keywords
  unfold EventObject.toCardDef
  simp only [hpr]
  rw [htoxic, hch]

/-- CR 113.7a / 702.20a: Reconstructing a `CardDef` from an `EventObject` with `printed = some c`
yields `c.hasSimpleKeyword .vigilance`. -/
theorem hasSimpleKeyword_vigilance_toCardDef_some (o : EventObject) (c : CardDef)
    (hpr : o.printed = some c) :
    o.toCardDef.hasSimpleKeyword .vigilance = c.hasSimpleKeyword .vigilance := by
  unfold EventObject.toCardDef
  simp [hpr]

end EventObject

namespace EvalExpr

/-- CR 113.7a / 702.20a: Evaluating an `ObjectPred.hasKeyword` vigilance test against any LKI
`EventObject` view agrees with `KeywordAbility.hasVigilance eo.keywords`. -/
theorem viewHasKeywordWith_lki_vigilance (ops : CharacteristicOps) (g : Game)
    (eo : EventObject) :
    viewHasKeywordWith ops g (.lki eo) (.simple .vigilance) =
      KeywordAbility.hasVigilance eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_vigilance_eq_hasVigilance]
  cases KeywordAbility.hasVigilance eo.keywords <;> rfl

/-- CR 113.7a / 702.20a: Evaluating an `ObjectPred.hasKeyword` vigilance test against any live
LKI-snapshot `GameObject` view (`o.isLkiSnapshot = true`) agrees with
`KeywordAbility.hasVigilance o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_vigilance (ops : CharacteristicOps) (g : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops g (.live o) (.simple .vigilance) =
      KeywordAbility.hasVigilance o.printed.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  simp only [hlki, ↓reduceIte]
  unfold Game.staticLkiHasKeyword
  rw [KeywordAbility.hasTag_vigilance_eq_hasVigilance]
  cases KeywordAbility.hasVigilance o.printed.keywords <;> rfl

end EvalExpr

/-! ### 4. CR 122.1b — Vigilance Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.20a: Canonical Oracle name of `CounterKind.vigilance`. -/
theorem vigilance_oracleName :
    CounterKind.vigilance.oracleName = "vigilance" := rfl

/-- CR 122.1b / 702.20a: A vigilance counter grants `Keyword.vigilance`. -/
theorem vigilance_grantedKeyword? :
    CounterKind.vigilance.grantedKeyword? = some Keyword.vigilance := rfl

/-- CR 122.1b: Only `CounterKind.vigilance` grants `Keyword.vigilance` among all counter
kinds. -/
theorem grantedKeyword?_eq_vigilance_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.vigilance ↔ k = .vigilance := by
  cases k <;> simp [grantedKeyword?, Keyword.vigilance]

/-- CR 122.1b: `(.vigilance, Keyword.vigilance)` is present in
`CounterKind.keywordCounters`. -/
theorem vigilance_mem_keywordCounters :
    (CounterKind.vigilance, Keyword.vigilance) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.vigilance]

end CounterKind

namespace Game

/-- CR 113.7a / 702.20a: `staticLkiHasKeyword` for the vigilance tag agrees with
`KeywordAbility.hasVigilance` on the LKI snapshot's frozen keywords. -/
theorem staticLkiHasKeyword_vigilance (o : GameObject) :
    staticLkiHasKeyword o (.simple .vigilance) =
      KeywordAbility.hasVigilance o.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_vigilance_eq_hasVigilance]
  cases KeywordAbility.hasVigilance o.printed.keywords <;> rfl

/-- CR 122.1b / 702.20a: `keywordCounterAbilities o` grants `Keyword.vigilance` if and only if
`o` has at least one vigilance counter. -/
theorem keywordCounterAbilities_hasVigilance_iff (o : GameObject) :
    KeywordAbility.hasVigilance (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .vigilance :=
  keywordCounterAbilities_hasSimple_iff .vigilance .vigilance rfl
    CounterKind.grantedKeyword?_eq_vigilance_iff CounterKind.vigilance_mem_keywordCounters o

/-- CR 122.1b / 702.20c: Regardless of how many vigilance counters are on `o`,
`keywordCounterAbilities o` contains `1` vigilance instance when `o` has at least one
vigilance counter and `0` otherwise. -/
theorem keywordCounterAbilities_vigilance_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .vigilance =
      if 0 < o.status.counterCount .vigilance then 1 else 0 :=
  keywordCounterAbilities_countSimple_of_counter .vigilance .vigilance rfl
    CounterKind.grantedKeyword?_eq_vigilance_iff CounterKind.vigilance_mem_keywordCounters o

/-! ### 5. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Layer 6 & Snapshots -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies `Keyword.vigilance` as
battlefield-only for off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`). -/
theorem keywordFunctionsInZone_vigilance (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.vigilance = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.20a: Any multiplicity of `Keyword.vigilance` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_vigilance_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.vigilance) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .vigilance) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.vigilance`. -/
theorem resolveProtectionKeywords_hasVigilance (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasVigilance (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasVigilance ks :=
  resolveProtectionKeywords_hasSimple .vigilance src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.vigilance`. -/
theorem resolveProtectionKeywords_countSimple_vigilance (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .vigilance =
      KeywordAbility.countSimple ks .vigilance :=
  resolveProtectionKeywords_countSimple .vigilance src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.20a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded vigilance status. -/
theorem baseKeywordsWithCounters_lki_hasVigilance (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasVigilance (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasVigilance o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .vigilance g o hlki

/-- CR 708.2a / 122.1b / 702.20a: A face-down masked non-LKI object has no printed vigilance in
`baseKeywordsWithCounters`; it has vigilance there iff it has a vigilance counter. -/
theorem baseKeywordsWithCounters_faceDown_hasVigilance_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasVigilance (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .vigilance :=
  baseKeywordsWithCounters_faceDown_hasSimple_of_counter .vigilance .vigilance rfl
    CounterKind.grantedKeyword?_eq_vigilance_iff CounterKind.vigilance_mem_keywordCounters g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.20a: A face-up non-LKI object has vigilance in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has vigilance or it has a
vigilance counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasVigilance_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasVigilance (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasVigilance (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .vigilance :=
  baseKeywordsWithCounters_faceUp_hasSimple_of_counter .vigilance .vigilance rfl
    CounterKind.grantedKeyword?_eq_vigilance_iff CounterKind.vigilance_mem_keywordCounters g o hlki hfd

/-- CR 113.7a / 702.20a: On an LKI snapshot, `Game.hasVigilance` evaluates directly to
`KeywordAbility.hasVigilance o.printed.keywords`. -/
theorem hasVigilance_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasVigilance o = KeywordAbility.hasVigilance o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .vigilance g o hlki

/-- CR 113.7a / 702.20a: Reconstructing an LKI `GameObject` from an `EventObject` snapshot via
`lkiEventObjectAsGameObject` preserves its exact `hasVigilance` status (neither changeling
merging nor toxic injection alters vigilance). -/
theorem hasVigilance_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasVigilance (lkiEventObjectAsGameObject eo prepared) =
      eo.hasSimpleKeyword .vigilance := by
  have hlki : (lkiEventObjectAsGameObject eo prepared).isLkiSnapshot = true := rfl
  rw [hasVigilance_lkiSnapshot g _ hlki]
  change KeywordAbility.hasVigilance
      (let kws := if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
                  else eo.keywords
       if eo.toxic > 0 && KeywordAbility.toxicTotal kws == 0 then kws.push (.toxic eo.toxic)
       else kws) =
    KeywordAbility.hasVigilance eo.keywords
  have hchg : KeywordAbility.hasVigilance
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasVigilance eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasVigilance_iff]
      have hno : KeywordAbility.hasVigilance #[Keyword.changeling] = false := by
        rw [hasVigilance_eq_any_list]; rfl
      simp [hno]
  generalize hkws :
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = kws at hchg ⊢
  dsimp only
  split
  · rw [hasVigilance_push, hchg]
    change (KeywordAbility.hasVigilance eo.keywords || false) =
      KeywordAbility.hasVigilance eo.keywords
    exact Bool.or_false _
  · exact hchg

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes vigilance. -/
theorem applyLayer6Removal_all_hasVigilance (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasVigilance (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .vigilance trackKw isOnBf st

/-- CR 613.1f: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
vigilance unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_vigilance (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasVigilance
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasVigilance st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .vigilance (by decide) trackKw isOnBf st

/-- CR 613.1f: `"loses [keywords]"` removes vigilance when `Keyword.vigilance ∈ ks`. -/
theorem applyLayer6Removal_loseVigilance_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.vigilance ∈ ks) :
    KeywordAbility.hasVigilance
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .vigilance isOnBf ks st hmem

/-- CR 613.1f: `"loses [keywords]"` leaves vigilance untouched when
`Keyword.vigilance ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_vigilance (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.vigilance ∉ ks) :
    KeywordAbility.hasVigilance
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasVigilance st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .vigilance trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.20c: Layer-6 ability removals never increase the count of vigilance
instances. -/
theorem applyLayer6Removal_countSimple_vigilance_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .vigilance ≤
      KeywordAbility.countSimple st.kw .vigilance :=
  applyLayer6Removal_countSimple_le .vigilance trackKw isOnBf rem st

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains vigilance grants vigilance to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasVigilance_of_addVigilance (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasVigilance e.addKw = true) :
    KeywordAbility.hasVigilance
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .vigilance mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.20c: Applying any Layer-6 entry preserves the single-instance vigilance
bound `countSimple ... .vigilance ≤ 1`. -/
theorem applyLayer6Entry_countSimple_vigilance_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .vigilance ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .vigilance ≤ 1 :=
  applyLayer6Entry_countSimple_le_one .vigilance rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasVigilance`. -/
theorem evalLayer6Fast_hasVigilance_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasVigilance (g.evalLayer6Fast o).kw =
      KeywordAbility.hasVigilance (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasVigilance (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed vigilance. -/
theorem mkLayer6InitState_masked_hasVigilance (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasVigilance
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .vigilance mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasVigilance bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasVigilance (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasVigilance
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasVigilance bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasVigilance]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasVigilance_applyTextChanges]

/-- CR 613.1f / 702.20c: `mkLayer6InitState` produces at most as many vigilance instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_vigilance_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .vigilance ≤
      KeywordAbility.countSimple bc.keywords .vigilance :=
  mkLayer6InitState_countSimple_le .vigilance mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.20c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of vigilance instances. -/
theorem finalizeLayer6State_countSimple_vigilance_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .vigilance ≤
      KeywordAbility.countSimple st.kw .vigilance :=
  finalizeLayer6State_countSimple_le .vigilance g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.20c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .vigilance ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_vigilance_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .vigilance ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .vigilance ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .vigilance rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.20c: `runLayer6Entries` preserves `countSimple ... .vigilance ≤ 1` whenever
`initState` has at most one vigilance instance and `finalize` does not increase vigilance
count. -/
theorem runLayer6Entries_countSimple_vigilance_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .vigilance ≤
      KeywordAbility.countSimple s.kw .vigilance)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .vigilance ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .vigilance ≤ 1 :=
  runLayer6Entries_countSimple_le_one .vigilance rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.20c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
vigilance instance on any object whose base card (or LKI snapshot) has at most one printed
vigilance instance (`hle`), regardless of vigilance counters, Auras, Equipment, static
abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_vigilance_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .vigilance ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .vigilance ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .vigilance rfl g needStaticsTs mode fuel o hle

/-- CR 702.20c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.vigilance`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed vigilance
instance (`hle`). -/
theorem evalLayer6Fast_vigilance_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .vigilance ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .vigilance ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .vigilance rfl g o hle

/-- CR 702.20c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.vigilance`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed vigilance
instance (`hle`). -/
theorem evalLayer6_vigilance_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .vigilance ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .vigilance ≤ 1 :=
  evalLayer6_countSimple_le_one .vigilance rfl g o hle

/-- CR 702.20c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.vigilance`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed vigilance
instance (`hle`). -/
theorem currentKeywords_vigilance_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .vigilance ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .vigilance ≤ 1 :=
  currentKeywords_countSimple_le_one .vigilance rfl g o hle

/-- CR 702.20c / 613.1f: Exact vigilance-instance count in `Game.currentKeywords g o` (`1` if
`g.hasVigilance o = true` and `0` if `g.hasVigilance o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed vigilance instance (`hle`). -/
theorem currentKeywords_vigilance_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .vigilance ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .vigilance =
      if g.hasVigilance o then 1 else 0 :=
  currentKeywords_countSimple .vigilance rfl g o hle

/-- CR 113.7a / 613.1f / 702.20a: `Game.snapshot g o` records the exact Layer-6 vigilance
status of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasVigilance_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .vigilance =
      KeywordAbility.hasVigilance (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.20a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on `EventObject.hasSimpleKeyword .vigilance`. -/
theorem snapshot_hasVigilance_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .vigilance =
      KeywordAbility.hasVigilance (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasVigilance_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.20a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` yields the exact Layer-6 vigilance status from
`g.evalLayer6 o`. -/
theorem hasVigilance_lkiEventObjectAsGameObject_snapshot (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    g.hasVigilance (lkiEventObjectAsGameObject (g.snapshot o) prepared) =
      KeywordAbility.hasVigilance (g.evalLayer6 o).kw :=
  (hasVigilance_lkiEventObjectAsGameObject g (g.snapshot o) prepared).trans
    (snapshot_hasVigilance_eq_evalLayer6 g o)

/-! ### 6. CR 508.1a / 509.1a / 702.20a–b — Attacking & Blocking Tapped-Status Boundaries -/

/-- CR 508.1a / 702.20b: A tapped creature cannot be declared as an attacker under
`Game.canAttack`, even if it has vigilance. -/
theorem canAttack_false_of_tapped (g : Game) (o : GameObject)
    (htap : o.status.tapped = true) :
    g.canAttack o = false := by
  unfold canAttack
  simp [htap]

/-- CR 508.1a: Any creature eligible to be declared as an attacker under `Game.canAttack`
must be untapped (`o.status.tapped = false`). -/
theorem canAttack_requires_untapped (g : Game) (o : GameObject)
    (h : g.canAttack o = true) :
    o.status.tapped = false := by
  cases htap : o.status.tapped with
  | false => rfl
  | true => exact absurd ((canAttack_false_of_tapped g o htap) ▸ h) Bool.noConfusion

/-- CR 302.6 / 508.1a / 702.20a: Vigilance does not bypass summoning sickness under
`Game.canAttack`. -/
theorem canAttack_false_of_summoningSickness_vigilance (g : Game) (o : GameObject)
    (hsick : g.hasSummoningSickness o = true) :
    g.canAttack o = false := by
  unfold canAttack
  simp [hsick]

/-- CR 702.3b / 508.1c / 702.20a: Vigilance does not override defender under `Game.canAttack`
when no CR 609.4 `.attackDespiteDefender` override is active. -/
theorem canAttack_false_of_defender_vigilance (g : Game) (o : GameObject)
    (hdef : g.hasDefender o = true)
    (hnoOv : g.mayAttackDespiteDefender o = false) :
    g.canAttack o = false := by
  unfold canAttack
  simp [hdef, hnoOv]

/-- CR 509.1a: A tapped creature cannot block under `Game.canBlock`. -/
theorem canBlock_false_of_tapped (g : Game) (blocker attacker : GameObject)
    (htap : blocker.status.tapped = true) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [htap]

/-- CR 509.1a / 702.20b: Any legal blocker under `Game.canBlock` must be untapped
(`blocker.status.tapped = false`), matching why remaining untapped when attacking with
vigilance preserves blocking eligibility. -/
theorem canBlock_requires_untapped (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true) :
    blocker.status.tapped = false := by
  cases htap : blocker.status.tapped with
  | false => rfl
  | true => exact absurd ((canBlock_false_of_tapped g blocker attacker htap) ▸ h) Bool.noConfusion

end Game
end Mtg.Engine
