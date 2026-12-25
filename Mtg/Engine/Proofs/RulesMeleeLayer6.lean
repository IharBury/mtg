import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.121 Melee AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesMeleeLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.121 (Melee)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.121a** (AST, `MechanicKeyword.melee` / `SimpleKeyword.mechanic .melee` canonical Oracle
  name `"melee"` and parsing across lowercase/title/uppercase forms, `KeywordTag` matching and
  `hasTag` equivalence with `KeywordAbility.hasMelee`, exact `KeywordAbility.expand Keyword.melee`
  producing the sole `"Whenever this creature attacks, it gets +1/+1 until end of turn for each
  opponent you attacked with a creature this combat."` triggered ability `meleeTrigger` with zero
  static/activated/special-action/additional-cost/alternative-cost/spell-instruction expansions,
  `usesLookBack = false` per CR 603.10, `isAttackTrigger = true` per CR 508.3a / 603.2d,
  `activeZones = #[.battlefield]` per CR 113.6, `interveningIf? = none` per CR 603.4,
  `effect.targets = .none` per CR 115.10a, `grouping = .perOccurrence` per CR 603.2c,
  `limit = .unlimited`, `isManaAbility = false` per CR 605.1b, `isManaSpentCastScry = false`,
  Layer-3 text-change invariance across `Keyword.melee`, `hasMelee`, `meleeCount`, and
  `meleeTrigger` per CR 612.2 / 613.1c, and `EventObject` / `staticLkiHasKeyword` /
  `viewHasKeywordWith` LKI consistency)
- **CR 702.121b** (cumulative multiplicity of multiple melee instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.melee` instance additively
  rather than deduplicating, `KeywordAbility.meleeCount` exact additivity across `add`, `merge`,
  `mergeAll`, and `Array.replicate`, `KeywordAbility.expandAll` emitting one `meleeTrigger` per
  `Keyword.melee` instance, and exact `expandedKeywordTriggers` bijection with
  `KeywordAbility.meleeCount` across arbitrary keyword arrays)
- **CR 122.1b** (absence of melee keyword counters: `CounterKind.grantedKeyword?_ne_melee`,
  `keywordCounterAbilities_hasMelee_false`, and `keywordCounterAbilities_meleeCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.121a–b / 708.2a**
  (CR 113.6 / 702.121a battlefield-only zone filter in `keywordFunctionsInZone`,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState`
  face-down/stripped masking and face-up multiplicity preservation, `applyLayer6Removal` across
  `.all`, `.loseIndestructible`, and selective `.loseKeywords`, `applyLayer6Entry` cumulative
  addition, `finalizeLayer6State` CR 101.2 `cantHaveKeywords` suppression and `.full`-mode trigger
  preservation, `evalLayer6Fast` vs. `evalLayer6` agreement on keywords, melee count, and
  triggered abilities, and `Game.snapshot` / `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesMelee`, which adds CR 702.121a–b trigger-pattern matching
(`BatchEventMask`, `patternCouldMatchMask`, `matchCombatPattern`, `matchAtomicPattern`,
`evalTriggerPred` on `.sameAs .this`), Declare Attackers firing across player, planeswalker, and
battle attack targets (CR 506.3 / 508.1m / 508.3a / 702.121a) while excluding entering-attacking
(`becameAttacking`, CR 508.3a / 508.4) and non-`attackersDeclared` combat events
(CR 506.4 / 509.1g–h / 509.3d), unconditional firing (`triggerConditionHolds`, CR 603.4),
CR 603.2d trigger doubling (`extraTriggerCopies`), CR 800.4d departed-controller suppression
(`enqueueWaitingTriggers`), combat state reducers (`applyCombatEvent`) and phased-out battlefield
exclusion (CR 110.1 / 702.26b), resolution-time distinct attacked-opponent counting
(`collectDeclaredAttackedOpponents`, `opponentsAttackedThisCombatGo`, `opponentsAttackedThisCombat`,
and `EvalExpr.evalValue` on `meleeBonusExpr` — deduplicating multiple attackers against the same
opponent, excluding planeswalkers/battles/self/teammates/entering-attacking creatures/other players'
declarations/prior turns/prior combat phases, and preserving departed opponents and removed or
departed attackers), trigger-resolution effect installation (`execInstallEffect`, `pumpPermanent`),
CR 611.2c post-resolution lock-in invariance, Layer 7c additive `+k/+k` P/T evaluation &
multi-instance accumulation (CR 702.121b), Layer 7d P/T-switch ordering (CR 613.4c–d), and
CR 514.2 cleanup expiry.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- The CR 702.121a resolution-time bonus value expression: the number of distinct opponents you
attacked with a creature this combat. -/
def meleeBonusExpr : ValueExpr :=
  .playerMetric .opponentsAttackedThisCombat .you

/-- The CR 702.121a triggered ability expanded from `Melee`:
`"Whenever this creature attacks, it gets +1/+1 until end of turn for each opponent you attacked
with a creature this combat."` -/
def meleeTrigger : TriggeredAbility :=
  { word := .whenever
    pattern := .attacks (.sameAs .this)
    effect := {
      body := .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT meleeBonusExpr meleeBonusExpr)) } }

/-- True when `ks` contains any `Melee` keyword ability (CR 702.121a). -/
def hasMelee (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasSimple ks (.mechanic .melee)

/-- Number of `Melee` instances in `ks` (CR 702.121b cumulative multiplicity). -/
def meleeCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countSimple ks (.mechanic .melee)

/-- Recognizer matching exclusively `KeywordAbility.meleeTrigger` (used to establish an exact
bijection between `Keyword.melee` instances and expanded melee triggers across arbitrary keyword
arrays). -/
def isMeleeTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word with
  | .whenever =>
    match tr.pattern with
    | .attacks (.sameAs .this) .any false 1 none false none =>
      match tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
          tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
          tr.effect.body with
      | .perOccurrence, none, [.battlefield], .unlimited, [], [],
        .installEffect (.applyContinuous .untilEndOfTurn .this
          (.modifyPT (.playerMetric .opponentsAttackedThisCombat .you)
            (.playerMetric .opponentsAttackedThisCombat .you))) => true
      | _, _, _, _, _, _, _ => false
    | _ => false
  | _ => false

theorem isMeleeTrigger_meleeTrigger :
    isMeleeTrigger meleeTrigger = true := rfl

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Melee` keyword ability in Layer 6 (CR 702.121a). -/
def hasMelee (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .melee)

/-- Number of `Melee` instances currently on `o` in Layer 6 keywords (CR 702.121b). -/
def meleeCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.meleeCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.melee` -/

private theorem array_filter_meleeCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.meleeCount (ks.filter p) =
      if p Keyword.melee then KeywordAbility.meleeCount ks else 0 :=
  KeywordAbility.array_filter_countSimple_eq (.mechanic .melee) ks p

private theorem foldl_meleeCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.melee then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.melee then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.melee) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

/-! ### 1. CR 702.121a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer-3 Invariance -/

namespace MechanicKeyword

/-- CR 702.121a: Canonical Oracle text name of `MechanicKeyword.melee`. -/
theorem melee_oracleName : MechanicKeyword.melee.oracleName = "melee" := rfl

/-- CR 702.121a: `MechanicKeyword.melee` belongs to `MechanicKeyword.all`. -/
theorem melee_mem_all : MechanicKeyword.melee ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .melee

/-- CR 702.121a: `MechanicKeyword.ofName?` parses `"melee"` to `some .melee`. -/
theorem melee_ofName? : MechanicKeyword.ofName? "melee" = some .melee := rfl

/-- CR 702.121b: Multiple instances of melee on the same creature trigger separately
(`MechanicKeyword.isCumulative = true`). -/
theorem melee_isCumulative : MechanicKeyword.melee.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.121a: Canonical Oracle text name of `SimpleKeyword.mechanic .melee`. -/
theorem melee_oracleName :
    (SimpleKeyword.mechanic .melee).oracleName = "melee" := rfl

/-- CR 702.121a: `SimpleKeyword.mechanic .melee` belongs to `SimpleKeyword.all`. -/
theorem melee_mem_all : SimpleKeyword.mechanic .melee ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .melee)

/-- CR 702.121a: `SimpleKeyword.ofName?` parses `"melee"` to `some (.mechanic .melee)`. -/
theorem melee_ofName? :
    SimpleKeyword.ofName? "melee" = some (.mechanic .melee) := by
  unfold SimpleKeyword.ofName?
  have htr : "melee".trimAscii.copy = "melee" :=
    trimAscii_copy_eq_self_of_no_ws "melee" (by decide)
  have hlow : "melee".map Char.toLower = "melee" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.121a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Melee"` to
`some (.mechanic .melee)`. -/
theorem melee_ofName?_title :
    SimpleKeyword.ofName? "Melee" = some (.mechanic .melee) := by
  have heq : SimpleKeyword.ofName? "Melee" = SimpleKeyword.ofName? "melee" := by
    unfold SimpleKeyword.ofName?
    have htr1 : "Melee".trimAscii.copy = "Melee" :=
      trimAscii_copy_eq_self_of_no_ws "Melee" (by decide)
    have htr2 : "melee".trimAscii.copy = "melee" :=
      trimAscii_copy_eq_self_of_no_ws "melee" (by decide)
    have hlow1 : "Melee".map Char.toLower = "melee" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    have hlow2 : "melee".map Char.toLower = "melee" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr1, htr2, hlow1, hlow2]
  exact heq.trans melee_ofName?

/-- CR 702.121b: Multiple instances of melee on the same creature trigger separately
(`SimpleKeyword.isCumulative = true`). -/
theorem melee_isCumulative : (SimpleKeyword.mechanic .melee).isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.121a: Layer-3 text-changing effects leave `Keyword.melee`
unchanged. -/
theorem applyTextChanges_melee (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.melee = Keyword.melee :=
  applyTextChanges_simple (.mechanic .melee) tcs

/-- CR 612.2 / 613.1c / 702.121a: Empty Layer-3 text-change list leaves `meleeTrigger`
unchanged. -/
theorem applyTextChanges_empty_meleeTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.meleeTrigger =
      KeywordAbility.meleeTrigger := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.121b: `Keyword.melee` is cumulative (`isCumulative = true`). -/
theorem melee_isCumulative : Keyword.melee.isCumulative = true := rfl

/-- CR 702.121a: `KeywordAbility.ofSimpleName?` parses lowercase `"melee"` to
`some Keyword.melee`. -/
theorem ofSimpleName?_melee :
    KeywordAbility.ofSimpleName? "melee" = some Keyword.melee := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "melee".trimAscii.copy = "melee" :=
    trimAscii_copy_eq_self_of_no_ws "melee" (by decide)
  have hlow : "melee".map Char.toLower = "melee" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.melee_ofName?]
  rfl

/-- CR 702.121a: `KeywordAbility.ofSimpleName?` parses title-case `"Melee"` to
`some Keyword.melee`. -/
theorem ofSimpleName?_melee_title :
    KeywordAbility.ofSimpleName? "Melee" = some Keyword.melee := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Melee".trimAscii.copy = "Melee" :=
    trimAscii_copy_eq_self_of_no_ws "Melee" (by decide)
  have hlow : "Melee".map Char.toLower = "melee" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.melee_ofName?]
  rfl

/-- CR 702.121a: `KeywordAbility.ofSimpleName?` parses uppercase `"MELEE"` to
`some Keyword.melee`. -/
theorem ofSimpleName?_melee_upper :
    KeywordAbility.ofSimpleName? "MELEE" = some Keyword.melee := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "MELEE".trimAscii.copy = "MELEE" :=
    trimAscii_copy_eq_self_of_no_ws "MELEE" (by decide)
  have hlow : "MELEE".map Char.toLower = "melee" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.melee_ofName?]
  rfl

/-- CR 702.121a: `Keyword.melee` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .melee`. -/
theorem matchesTag_melee_simple_iff (sk : SimpleKeyword) :
    Keyword.melee.matchesTag (.simple sk) = true ↔ sk = .mechanic .melee :=
  matchesTag_simple_simple_iff (.mechanic .melee) sk

/-- CR 702.121a: `Keyword.melee` never matches any parameterized keyword tag. -/
theorem matchesTag_melee_param (pt : ParamKeywordTag) :
    Keyword.melee.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .melee) (by decide) pt

/-- CR 702.121a: A `KeywordAbility` matches `KeywordTag.simple (.mechanic .melee)` if and only if
it is `Keyword.melee`. -/
theorem matchesTag_eq_simple_melee_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .melee)) = true ↔ kw = Keyword.melee :=
  matchesTag_eq_simple_iff (.mechanic .melee) kw

/-- CR 702.121a: `KeywordAbility.hasTag ks (.simple (.mechanic .melee))` agrees identically with
`KeywordAbility.hasMelee ks`. -/
theorem hasTag_melee_eq_hasMelee (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .melee)) =
      KeywordAbility.hasMelee ks :=
  hasTag_simple_eq_hasSimple (.mechanic .melee) ks

/-- CR 702.121a: `KeywordAbility.expand Keyword.melee` expands purely to the sole
`"Whenever this creature attacks, it gets +1/+1 until end of turn for each opponent you attacked
with a creature this combat."` triggered ability `meleeTrigger`, with zero static, activated,
special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_melee :
    KeywordAbility.expand Keyword.melee =
      { triggeredAbilities := #[KeywordAbility.meleeTrigger] } := rfl

/-- CR 702.121a: Component projection of `KeywordAbility.expand Keyword.melee`. -/
theorem expand_melee_components :
    (KeywordAbility.expand Keyword.melee).triggeredAbilities = #[KeywordAbility.meleeTrigger] ∧
    (KeywordAbility.expand Keyword.melee).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.melee).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.melee).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.melee).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.melee).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.melee).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.121a / 113.6 / 115.10a / 508.3a / 603.2c–d / 603.4 / 603.10 / 605.1b: Exact structural
fields of `KeywordAbility.meleeTrigger` — `.whenever`, `.attacks (.sameAs .this)`, non-look-back,
attack trigger (`isAttackTrigger = true`), `.perOccurrence` grouping, no intervening-if,
battlefield-only `activeZones`, `.unlimited` per-turn limit, not a mana ability, not a
mana-spent-cast scry trigger, untargeted (`TargetSpec.none`), and until-end-of-turn `.this` P/T
modification by `meleeBonusExpr` / `meleeBonusExpr`. -/
theorem meleeTrigger_fields :
    meleeTrigger.word = .whenever ∧
    meleeTrigger.pattern = .attacks (.sameAs .this) ∧
    meleeTrigger.pattern.usesLookBack = false ∧
    meleeTrigger.pattern.isAttackTrigger = true ∧
    meleeTrigger.grouping = .perOccurrence ∧
    meleeTrigger.interveningIf? = none ∧
    meleeTrigger.activeZones = #[.battlefield] ∧
    meleeTrigger.limit = .unlimited ∧
    meleeTrigger.isManaAbility = false ∧
    meleeTrigger.isManaSpentCastScry = false ∧
    meleeTrigger.effect.targets = .none ∧
    meleeTrigger.effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT meleeBonusExpr meleeBonusExpr)) := by
  have hmana : meleeTrigger.isManaAbility = false := by
    simp [meleeTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.121a: Layer-3 text-changing effects neither add nor remove melee from
any keyword array. -/
theorem hasMelee_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasMelee (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasMelee ks :=
  hasSimple_applyTextChanges (.mechanic .melee) tcs ks

/-- CR 612.2 / 613.1c / 702.121a–b: Layer-3 text-changing effects preserve the exact number of
melee instances in any keyword array. -/
theorem meleeCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.meleeCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.meleeCount ks :=
  countSimple_applyTextChanges (.mechanic .melee) tcs ks

/-! ### 2. CR 702.121b — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.meleeCount ks` is definitionally
`KeywordAbility.countSimple ks (.mechanic .melee)`. -/
theorem meleeCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.meleeCount ks = KeywordAbility.countSimple ks (.mechanic .melee) := rfl

/-- `KeywordAbility.hasMelee ks = true` if and only if `Keyword.melee ∈ ks`. -/
theorem hasMelee_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasMelee ks = true ↔ Keyword.melee ∈ ks :=
  hasSimple_iff_mem (.mechanic .melee) ks

/-- `0 < KeywordAbility.meleeCount ks` if and only if `KeywordAbility.hasMelee ks = true`. -/
theorem meleeCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.meleeCount ks ↔ KeywordAbility.hasMelee ks = true :=
  countSimple_pos_iff (.mechanic .melee) ks

/-- `KeywordAbility.meleeCount ks = 0` if and only if `KeywordAbility.hasMelee ks = false`. -/
theorem meleeCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.meleeCount ks = 0 ↔ KeywordAbility.hasMelee ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasMelee ks with
    | false => rfl
    | true =>
      have hpos := (meleeCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple (.mechanic .melee)

/-- CR 702.121b: Adding `Keyword.melee` always appends a new instance (never deduplicating). -/
theorem add_melee (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.melee = ks.push Keyword.melee := rfl

/-- CR 702.121b: Adding `Keyword.melee` increments `meleeCount` by exactly `1`, even when `ks`
already contains one or more melee instances. -/
theorem meleeCount_add_melee (ks : Array KeywordAbility) :
    KeywordAbility.meleeCount (KeywordAbility.add ks Keyword.melee) =
      KeywordAbility.meleeCount ks + 1 := by
  rw [add_melee, meleeCount_eq_countSimple, countSimple_push]
  rfl

/-- CR 702.121b: `KeywordAbility.add ks k` increases `meleeCount` by `1` when `k = Keyword.melee`
and leaves `meleeCount` unchanged for every other keyword `k`. -/
theorem meleeCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.meleeCount (KeywordAbility.add ks k) =
      KeywordAbility.meleeCount ks + (if k == Keyword.melee then 1 else 0) := by
  by_cases hk : k = Keyword.melee
  · subst hk
    rw [meleeCount_add_melee]
    rfl
  · have hbeq : (k == KeywordAbility.simple (.mechanic .melee)) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .melee)).mp h)
    have hbeq' : (k == Keyword.melee) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · rw [meleeCount_eq_countSimple, countSimple_push, hbeq]
      rfl
    · rfl

/-- CR 702.121b: Merging two melee arrays retains both instances rather than deduplicating. -/
theorem merge_melee_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.melee] #[Keyword.melee] =
      #[Keyword.melee, Keyword.melee] := rfl

/-- CR 702.121b: `KeywordAbility.merge` sums `meleeCount` additively across both arrays. -/
theorem meleeCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.meleeCount (KeywordAbility.merge a b) =
      KeywordAbility.meleeCount a + KeywordAbility.meleeCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.meleeCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.meleeCount acc +
          xs.foldl (fun n k => if k == Keyword.melee then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), meleeCount_add]
      rw [foldl_meleeCount_add_init rest (if k == Keyword.melee then 1 else 0)]
      cases (k == Keyword.melee) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.meleeCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.121a: `KeywordAbility.merge a b` has melee if and only if `a` or `b` has melee. -/
theorem merge_hasMelee_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasMelee (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasMelee a = true ∨ KeywordAbility.hasMelee b = true :=
  merge_hasSimple_iff (.mechanic .melee) a b

/-- CR 702.121b: `KeywordAbility.mergeAll` sums `meleeCount` additively across all arrays. -/
theorem meleeCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.meleeCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.meleeCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.meleeCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.meleeCount ks)
          (KeywordAbility.meleeCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), meleeCount_merge]
  exact h kss.toList #[]

/-- CR 702.121a: `KeywordAbility.mergeAll kss` has melee if and only if at least one member array
has melee. -/
theorem mergeAll_hasMelee_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasMelee (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasMelee ks = true :=
  mergeAll_hasSimple_iff (.mechanic .melee) kss

/-- CR 702.121b: `Array.replicate k Keyword.melee` has exact `meleeCount = k`. -/
theorem meleeCount_replicate (k : Nat) :
    KeywordAbility.meleeCount (Array.replicate k Keyword.melee) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.melee =
        (Array.replicate n Keyword.melee).push Keyword.melee := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, meleeCount_eq_countSimple, countSimple_push]
    change KeywordAbility.meleeCount (Array.replicate n Keyword.melee) + 1 = n + 1
    rw [ih]

/-- CR 702.121a–b: `KeywordAbility.expandAll` on `k` melee instances produces exactly `k`
independent copies of `meleeTrigger` and zero non-trigger components. -/
theorem expandAll_melee_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.melee) =
      { triggeredAbilities := Array.replicate k KeywordAbility.meleeTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.melee)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.meleeTrigger } by
    have h := this k ExpandedKeyword.empty
    simpa [ExpandedKeyword.empty] using h
  intro n
  induction n with
  | zero =>
    intro acc
    simp
  | succ m ih =>
    intro acc
    simp only [List.replicate_succ, List.foldl_cons]
    rw [ih]
    have hstep :
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.melee) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.meleeTrigger] } := by
      simp [ExpandedKeyword.merge, expand_melee]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 113.7a / 702.121a: `EventObject.hasSimpleKeyword (.mechanic .melee)` agrees with
`KeywordAbility.hasMelee eo.keywords`. -/
theorem hasSimpleKeyword_melee_eq_hasMelee (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .melee) = KeywordAbility.hasMelee eo.keywords := rfl

/-- CR 113.7a / 702.121a: `EventObject.hasSimpleKeyword (.mechanic .melee)` holds if and only if
`Keyword.melee ∈ eo.keywords`. -/
theorem hasSimpleKeyword_melee_iff (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .melee) = true ↔ Keyword.melee ∈ eo.keywords :=
  KeywordAbility.hasMelee_iff_mem eo.keywords

end EventObject

namespace Game

/-- CR 113.7a / 702.121a: `staticLkiHasKeyword` for the melee keyword tag checks
`KeywordAbility.hasMelee target.printed.keywords`. -/
theorem staticLkiHasKeyword_melee (target : GameObject) :
    staticLkiHasKeyword target (.simple (.mechanic .melee)) =
      KeywordAbility.hasMelee target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_melee_eq_hasMelee]
  cases KeywordAbility.hasMelee target.printed.keywords <;> rfl

end Game

namespace EvalExpr

/-- CR 113.7a / 702.121a: `viewHasKeywordWith` on an LKI `EventObject` checks
`KeywordAbility.hasMelee eo.keywords`. -/
theorem viewHasKeywordWith_lki_melee (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple (.mechanic .melee)) =
      KeywordAbility.hasMelee eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_melee_eq_hasMelee]
  cases KeywordAbility.hasMelee eo.keywords <;> rfl

/-- CR 113.7a / 702.121a: `viewHasKeywordWith` on a live LKI-snapshot `GameObject` checks
`KeywordAbility.hasMelee o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_melee (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple (.mechanic .melee)) =
      KeywordAbility.hasMelee o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_melee o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of Melee Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants melee (melee is not in the CR 122.1b list of keyword
counters). -/
theorem grantedKeyword?_ne_melee (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.melee :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.melee rfl

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant melee. -/
theorem keywordCounterAbilities_hasMelee_false (o : GameObject) :
    KeywordAbility.hasMelee (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .melee)
    CounterKind.grantedKeyword?_ne_melee o

/-- CR 122.1b: Keyword counters contribute `0` melee instances. -/
theorem keywordCounterAbilities_meleeCount_zero (o : GameObject) :
    KeywordAbility.meleeCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .melee)
    CounterKind.grantedKeyword?_ne_melee o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.121a–b / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / 702.121a: Melee functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_melee (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.melee = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.121a: `expandedKeywordTriggers` expands a single `Melee` instance into its
`KeywordAbility.expand` declare-attackers triggered ability. -/
theorem expandedKeywordTriggers_melee_singleton :
    expandedKeywordTriggers #[Keyword.melee] =
      (KeywordAbility.expand Keyword.melee).triggeredAbilities := rfl

/-- CR 702.121b: `expandedKeywordTriggers` preserves multiplicity for multiple `Melee` instances so
each triggers separately. -/
theorem expandedKeywordTriggers_melee_pair :
    expandedKeywordTriggers #[Keyword.melee, Keyword.melee] =
      (KeywordAbility.expand Keyword.melee).triggeredAbilities ++
        (KeywordAbility.expand Keyword.melee).triggeredAbilities := rfl

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_ml (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_shared a b

/-- CR 702.121a–b: Pushing `Keyword.melee` onto `ks` appends `meleeTrigger` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_melee (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.melee) =
      (expandedKeywordTriggers ks).push KeywordAbility.meleeTrigger := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_ml,
    expandedKeywordTriggers_melee_singleton, KeywordAbility.expand_melee]
  rfl

/-- CR 702.121b: `expandedKeywordTriggers` on `k` instances of `Keyword.melee` produces exactly
`k` copies of `meleeTrigger`. -/
theorem expandedKeywordTriggers_melee_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.melee) =
      Array.replicate k KeywordAbility.meleeTrigger := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_melee, ih, Array.replicate_succ]

private theorem isMeleeTrigger_imp_wheneverAttacks (tr : TriggeredAbility)
    (h : KeywordAbility.isMeleeTrigger tr = true) : isWheneverAttacksTrigger tr = true := by
  unfold KeywordAbility.isMeleeTrigger at h
  cases hw : tr.word with
  | whenever =>
    cases hp : tr.pattern with
    | attacks => simp [isWheneverAttacksTrigger, hw, hp]
    | _ => rw [hw, hp] at h; exact Bool.noConfusion h
  | _ => rw [hw] at h; exact Bool.noConfusion h

private theorem expandKwTrigStep_filter_nonMelee_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.melee) :
    (expandKwTrigStep #[] k).filter KeywordAbility.isMeleeTrigger = #[] :=
  expandKwTrigStep_filter_empty_of_wheneverAttacks KeywordAbility.isMeleeTrigger
    isMeleeTrigger_imp_wheneverAttacks k
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun hk => absurd hk hnon)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- CR 702.121a–b: Across ANY keyword array `ks` (containing Melee alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `isMeleeTrigger` yields exactly
`Array.replicate (KeywordAbility.meleeCount ks) KeywordAbility.meleeTrigger` — proving an exact
multiplicity-preserving bijection with zero spurious melee triggers from other keywords. -/
theorem expandedKeywordTriggers_filter_isMeleeTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isMeleeTrigger =
      Array.replicate (KeywordAbility.meleeCount ks) KeywordAbility.meleeTrigger :=
  expandedKeywordTriggers_filter_of_singleton (.mechanic .melee)
    KeywordAbility.meleeTrigger KeywordAbility.isMeleeTrigger rfl
    KeywordAbility.isMeleeTrigger_meleeTrigger expandKwTrigStep_filter_nonMelee_empty ks

/-- CR 702.121a: If `Keyword.melee ∈ ks`, then
`KeywordAbility.meleeTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_melee_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.melee ∈ ks) :
    KeywordAbility.meleeTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.meleeCount ks :=
    (KeywordAbility.meleeCount_pos_iff ks).mpr ((KeywordAbility.hasMelee_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.meleeTrigger ∈
      Array.replicate (KeywordAbility.meleeCount ks) KeywordAbility.meleeTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isMeleeTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

/-- CR 613.1f / 702.121a: Resolving dynamic protection placeholders neither adds nor removes
melee. -/
theorem resolveProtectionKeywords_hasMelee (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasMelee (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasMelee ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .melee) src ks isLki

/-- CR 613.1f / 702.121b: Resolving dynamic protection placeholders preserves exact
`meleeCount`. -/
theorem resolveProtectionKeywords_meleeCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.meleeCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.meleeCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .melee) src ks isLki

/-- CR 113.7a / 702.121a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
melee presence. -/
theorem baseKeywordsWithCounters_lki_hasMelee (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasMelee (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasMelee o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .melee) g o hlki

/-- CR 113.7a / 702.121b: `baseKeywordsWithCounters` on an LKI snapshot preserves its exact
`meleeCount`. -/
theorem baseKeywordsWithCounters_lki_meleeCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.meleeCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.meleeCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_meleeCount o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.121a: A face-down masked non-LKI permanent has no base melee
(printed melee is hidden face down, and no keyword counter grants melee). -/
theorem baseKeywordsWithCounters_faceDown_hasMelee_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasMelee (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .melee)
    CounterKind.grantedKeyword?_ne_melee g o hlki hfd

/-- CR 708.2a / 122.1b / 702.121b: A face-down masked non-LKI permanent has base
`meleeCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_meleeCount_zero (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.meleeCount (g.baseKeywordsWithCounters o) = 0 :=
  (KeywordAbility.meleeCount_eq_zero_iff _).mpr
    (baseKeywordsWithCounters_faceDown_hasMelee_false g o hlki hfd)

/-- CR 613.1a,c / 122.1b / 702.121a: On a face-up non-LKI object, `baseKeywordsWithCounters` has
melee if and only if its Layer-1 `baseCard` has melee. -/
theorem baseKeywordsWithCounters_faceUp_hasMelee (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasMelee (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasMelee (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .melee)
    CounterKind.grantedKeyword?_ne_melee g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.121b: On a face-up non-LKI object, `baseKeywordsWithCounters` has
the exact `meleeCount` of its Layer-1 `baseCard`. -/
theorem baseKeywordsWithCounters_faceUp_meleeCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.meleeCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.meleeCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.meleeCount_merge, resolveProtectionKeywords_meleeCount,
    keywordCounterAbilities_meleeCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.meleeCount_applyTextChanges]

/-- CR 113.7a / 702.121a: `Game.hasMelee` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasMelee_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasMelee o = KeywordAbility.hasMelee o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .melee) g o hlki

/-- CR 113.7a / 702.121a: `Game.hasMelee` on `lkiEventObjectAsGameObject eo` recovers
`KeywordAbility.hasMelee eo.keywords`. -/
theorem hasMelee_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasMelee (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasMelee eo.keywords := by
  rw [hasMelee_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasMelee (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasMelee kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasMelee
      rw [KeywordAbility.hasSimple_push]
      change (KeywordAbility.hasSimple kws (.mechanic .melee) || false) =
        KeywordAbility.hasSimple kws (.mechanic .melee)
      exact Bool.or_false _
  have hch : KeywordAbility.hasMelee
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords) =
      KeywordAbility.hasMelee eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasMelee_iff]
      have hnc : KeywordAbility.hasMelee #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasMelee
        rw [KeywordAbility.hasSimple_eq_any_list]
        rfl
      simp [hnc]
  change KeywordAbility.hasMelee (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasMelee eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 708.2a / 305.7 / 702.121a: `mkLayer6InitState` masks all base melee when face down or
stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_hasMelee (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasMelee
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .melee) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 708.2a / 305.7 / 702.121b: `mkLayer6InitState` yields `meleeCount = 0` when face down or
stripped by CR 305.7. -/
theorem mkLayer6InitState_masked_meleeCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.meleeCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
  (KeywordAbility.meleeCount_eq_zero_iff _).mpr
    (mkLayer6InitState_masked_hasMelee mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 613.1a,c,f / 702.121a: `mkLayer6InitState` on a face-up unstripped object preserves base
melee presence whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_hasMelee (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasMelee
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasMelee bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .melee) mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.121b: `mkLayer6InitState` on a face-up unstripped object preserves the
exact printed `meleeCount` (including multiple printed melee instances) whenever keywords are
tracked. -/
theorem mkLayer6InitState_faceUp_meleeCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.meleeCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.meleeCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_meleeCount]
  split
  · rfl
  · exact KeywordAbility.meleeCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / 702.121a: `"loses all abilities"` (`AbilityRemoval.all`) removes all melee. -/
theorem applyLayer6Removal_all_hasMelee (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasMelee (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .melee) trackKw isOnBf st

/-- CR 613.1f / 702.121b: `"loses all abilities"` reduces `meleeCount` to `0`. -/
theorem applyLayer6Removal_all_meleeCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.meleeCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 :=
  (KeywordAbility.meleeCount_eq_zero_iff _).mpr
    (applyLayer6Removal_all_hasMelee trackKw isOnBf st)

/-- CR 613.1f / 702.121a: `"loses indestructible"` leaves melee presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasMelee (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasMelee (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasMelee st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .melee) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.121b: `"loses indestructible"` preserves exact `meleeCount`. -/
theorem applyLayer6Removal_loseIndestructible_meleeCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.meleeCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.meleeCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_meleeCount_eq]
    rfl
  · rfl

/-- CR 613.1f / 702.121a: `"loses [keywords]"` removes melee whenever `Keyword.melee ∈ ks`. -/
theorem applyLayer6Removal_loseMelee_hasMelee (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.melee ∈ ks) :
    KeywordAbility.hasMelee (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .melee) isOnBf ks st hmem

/-- CR 613.1f / 702.121b: `"loses [keywords]"` zeroes `meleeCount` (removing every melee instance)
whenever `Keyword.melee ∈ ks`. -/
theorem applyLayer6Removal_loseMelee_meleeCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.melee ∈ ks) :
    KeywordAbility.meleeCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 :=
  (KeywordAbility.meleeCount_eq_zero_iff _).mpr
    (applyLayer6Removal_loseMelee_hasMelee isOnBf ks st hmem)

/-- CR 613.1f / 702.121a: `"loses [keywords]"` leaves melee presence untouched whenever
`Keyword.melee ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_melee (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.melee ∉ ks) :
    KeywordAbility.hasMelee (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasMelee st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .melee) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.121b: `"loses [keywords]"` preserves exact `meleeCount` whenever
`Keyword.melee ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_meleeCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.melee ∉ ks) :
    KeywordAbility.meleeCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.meleeCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_meleeCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [Bool.not_eq_true', ← Array.any_toList] at hfalse
      have hex : ∃ r ∈ ks.toList,
          (match r, Keyword.melee with
           | .hexproof none, .hexproof _ => true
           | .protection .any, .protection _ => true
           | .landwalk p1, .landwalk p2 => p1 == .all #[] || p1 == p2
           | .ward c1, .ward c2 => c1.items.isEmpty || c1 == c2
           | .disguise c1, .disguise c2 => c1.items.isEmpty || c1 == c2
           | .outlast c1, .outlast c2 => c1.items.isEmpty || c1 == c2
           | .blitz c1, .blitz c2 => c1.items.isEmpty || c1 == c2
           | .reinforce n1? c1, .reinforce n2? c2 =>
             (n1?.isNone && c1.items.isEmpty) || (n1? == n2? && (c1.items.isEmpty || c1 == c2))
           | .transfigure c1, .transfigure c2 => c1.items.isEmpty || c1 == c2
           | .transmute c1, .transmute c2 => c1.items.isEmpty || c1 == c2
           | .scavenge c1, .scavenge c2 => c1.items.isEmpty || c1 == c2
           | .entwine c1, .entwine c2 => c1.items.isEmpty || c1 == c2
           | .escalate c1, .escalate c2 => c1.items.isEmpty || c1 == c2
           | .buyback c1, .buyback c2 => c1.items.isEmpty || c1 == c2
           | .recover c1, .recover c2 => c1.items.isEmpty || c1 == c2
           | .fortify c1, .fortify c2 => c1.items.isEmpty || c1 == c2
           | .auraSwap c1, .auraSwap c2 => c1.items.isEmpty || c1 == c2
           | .freerunning c1, .freerunning c2 => c1.items.isEmpty || c1 == c2
           | .surge c1, .surge c2 => c1.items.isEmpty || c1 == c2
           | .offspring c1, .offspring c2 => c1.items.isEmpty || c1 == c2
           | .prowl c1, .prowl c2 => c1.items.isEmpty || c1 == c2
           | .emerge c1 q1?, .emerge c2 q2? =>
             (c1.items.isEmpty && q1?.isNone) || (q1? == q2? && (c1.items.isEmpty || c1 == c2))
           | a, b => a == b) = true := by
        cases h : ks.toList.any _ with
        | false => exact absurd h hfalse
        | true => exact List.any_eq_true.mp h
      rcases hex with ⟨r, hr, hmatch⟩
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk' =>
        have hsk : sk' = .mechanic .melee :=
          (simpleKeyword_beq_iff sk' (.mechanic .melee)).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? => cases q? <;> exact Bool.noConfusion hmatch
      | protection pq => cases pq <;> exact Bool.noConfusion hmatch
      | ward _ | disguise _ | outlast _ | blitz _ | reinforce _ _ | transfigure _ | transmute _ | scavenge _ | entwine _
      | freerunning _ | surge _ | offspring _ | prowl _ | emerge _ _ =>
        exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.121b: Layer-6 ability removals never increase `meleeCount`. -/
theorem applyLayer6Removal_meleeCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.meleeCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.meleeCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .melee) trackKw isOnBf rem st

/-- CR 613.1f / 702.121a: Any Layer-6 entry whose `addKw` contains melee grants melee to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasMelee_of_addMelee (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasMelee e.addKw = true) :
    KeywordAbility.hasMelee (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .melee) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.121b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` adds `e.addKw`'s `meleeCount` cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_meleeCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.meleeCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.meleeCount cur.kw + KeywordAbility.meleeCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.meleeCount_merge cur.kw e.addKw

/-- CR 101.2 / 613.1f / 702.121b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases `meleeCount`. -/
theorem finalizeLayer6State_meleeCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.meleeCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.meleeCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .melee) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 101.2 / 613.1f / 702.121a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Melee instance in `fin.kw` as a `meleeTrigger` in the finalized `triggers` array
(while stripping any melee forbidden by `cantHaveKeywords`). -/
theorem finalizeLayer6State_full_melee_triggers (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    Keyword.melee ∈ fin.kw → KeywordAbility.meleeTrigger ∈ fin.triggers := by
  intro fin hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.meleeTrigger ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_melee_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hkw))))

/-- CR 702.121a–b / 613.1f: In `.full` mode, the number of `meleeTrigger` entries in the finalized
`triggers` array is always at least `KeywordAbility.meleeCount fin.kw` (one separate
`meleeTrigger` per finalized Melee instance). -/
theorem finalizeLayer6State_full_meleeTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.meleeCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isMeleeTrigger).size := by
  intro fin
  change KeywordAbility.meleeCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isMeleeTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isMeleeTrigger).size =
        (u.filter KeywordAbility.isMeleeTrigger).size +
          (v.filter KeywordAbility.isMeleeTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isMeleeTrigger =
        u.filter KeywordAbility.isMeleeTrigger ++
          v.filter KeywordAbility.isMeleeTrigger := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isMeleeTrigger, Array.size_replicate]
  omega

/-- CR 613.1f / 702.121a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasMelee`. -/
theorem evalLayer6Fast_hasMelee_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasMelee (g.evalLayer6Fast o).kw =
      KeywordAbility.hasMelee (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasMelee (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.121b: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.meleeCount`
over `.kw`. -/
theorem evalLayer6Fast_meleeCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.meleeCount (g.evalLayer6Fast o).kw =
      KeywordAbility.meleeCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.meleeCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.121a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Melee triggers). -/
theorem triggeredAbilities_eq_evalLayer6_melee (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.121a: `Game.snapshot g o` records the exact Layer-6 melee presence of
`o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasMelee_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasMelee (g.snapshot o).keywords =
      KeywordAbility.hasMelee (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.121a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on melee presence. -/
theorem snapshot_hasMelee_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasMelee (g.snapshot o).keywords =
      KeywordAbility.hasMelee (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasMelee_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.121b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on keyword-array `meleeCount`. -/
theorem snapshot_meleeCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.meleeCount (g.snapshot o).keywords =
      KeywordAbility.meleeCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_meleeCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.121a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_melee (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 702.121a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its Layer-6 melee presence. -/
theorem hasMelee_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.hasMelee (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.hasMelee (g.evalLayer6 o).kw := by
  rw [hasMelee_lkiEventObjectAsGameObject, snapshot_hasMelee_eq_evalLayer6]

end Game
end Mtg.Engine
