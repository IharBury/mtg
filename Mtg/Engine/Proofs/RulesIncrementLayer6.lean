import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.191 Increment AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesIncrementLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.191 (Increment)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.191a** (AST, `MechanicKeyword.increment` / `SimpleKeyword.mechanic .increment` canonical
  Oracle name `"increment"` and parsing across lowercase/title/uppercase forms, `KeywordTag` matching
  and `hasTag` equivalence with `KeywordAbility.hasIncrement`, exact
  `KeywordAbility.expand Keyword.increment` producing the sole `"Whenever you cast a spell, if this
  permanent is a creature and the amount of mana spent to cast that spell is greater than this
  creature's power or this creature's toughness, put a +1/+1 counter on this creature."` triggered
  ability `incrementTrigger` with zero static/activated/special-action/additional-cost/
  alternative-cost/spell-instruction expansions, `usesLookBack = false` per CR 603.10,
  `isAttackTrigger = false` per CR 508.3a, `activeZones = #[.battlefield]` per CR 113.6,
  `interveningIf? = some incrementInterveningIf` per CR 603.4, `effect.targets = .none` per
  CR 115.10a, `grouping = .perOccurrence` per CR 603.2c, `limit = .unlimited`,
  `isManaAbility = false` per CR 605.1b, `isManaSpentCastScry = false`,
  `KeywordAbility.manaSpentInterest` reporting `{ anyAmount := true }`, Layer-3 text-change
  invariance across `Keyword.increment`, `hasIncrement`, `incrementCount`, and `incrementTrigger`
  per CR 612.2 / 613.1c, and `EventObject` / `staticLkiHasKeyword` / `viewHasKeywordWith` LKI
  consistency)
- **CR 702.191b** (cumulative multiplicity of multiple increment instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.increment` instance additively
  rather than deduplicating, `KeywordAbility.incrementCount` exact additivity across `add`, `merge`,
  `mergeAll`, and `Array.replicate`, `KeywordAbility.expandAll` emitting one `incrementTrigger` per
  `Keyword.increment` instance, and exact `expandedKeywordTriggers` bijection with
  `KeywordAbility.incrementCount` across arbitrary keyword arrays)
- **CR 122.1b** (absence of increment keyword counters: `CounterKind.grantedKeyword?_ne_increment`,
  `keywordCounterAbilities_hasIncrement_false`, and `keywordCounterAbilities_incrementCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.191a–b / 708.2a**
  (CR 113.6 / 702.191a battlefield-only zone filter in `keywordFunctionsInZone`,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState`
  face-down/stripped masking and face-up multiplicity preservation, `applyLayer6Removal` across
  `.all`, `.loseIndestructible`, and selective `.loseKeywords`, `applyLayer6Entry` cumulative
  addition, `finalizeLayer6State` CR 101.2 `cantHaveKeywords` suppression and `.full`-mode trigger
  preservation, `evalLayer6Fast` vs. `evalLayer6` agreement on keywords, increment count, and
  triggered abilities, and `Game.snapshot` / `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesIncrement`, which adds CR 702.191a–b cast trigger-pattern
matching (`BatchEventMask`, `patternCouldMatchMask`, `matchCastAndTargetPattern`,
`matchAtomicPattern`, `matchTriggerPlayerFilter`), CR 603.4 intervening-`"if"` evaluation at both
trigger time (`triggerConditionHolds`) and resolution time (`triggerInterveningHolds`,
`applyTriggeredAbility`) including mana-spent tracking (`manaUnitsSpentOn`, live and departed LKI
spells, uncast stack copies), signed power/toughness comparisons (CR 107.1b), noncreature
suppression, CR 603.2d trigger doubling (`extraTriggerCopies`), CR 800.4d departed-controller
suppression (`enqueueWaitingTriggers`), stack queueing (`applyTriggerQueueEvent`), trigger
resolution (`execPermanent`, `execCounterOpStep`, `addPlusOnePlusOneTo`, `putCountersCore`,
`recordCounterPutAndReconcile`), CR 702.191b / CR 603.4 multi-instance resolution interaction,
permanent counter reducers (`applyPermanentCounterEvent`), Layer 7c `+1/+1` counter P/T evaluation
& Layer 7d P/T-switch ordering (CR 613.4c–d), CR 514.2 cleanup persistence, and CR 704.5q
`+1/+1` / `-1 / -1` counter annihilation SBA semantics.
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Increment` keyword ability (CR 702.191a). -/
def increment : KeywordAbility := .simple (.mechanic .increment)

end Keyword

namespace KeywordAbility

/-- The CR 702.191a trigger pattern `"Whenever you cast a spell"`. -/
def incrementPattern : TriggerPattern :=
  .castSpell .you .anyObject

/-- The CR 702.191a / CR 603.4 intervening-`"if"` condition:
`"if this permanent is a creature and the amount of mana spent to cast that spell is greater than
this creature's power or this creature's toughness"`. -/
def incrementInterveningIf : Condition :=
  .all #[
    .forAll .this (.hasType .creature),
    .any #[
      .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .power .this),
      .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .toughness .this)]]

/-- The CR 702.191a resolution body `"put a +1/+1 counter on this creature"`. -/
def incrementBody : Instruction :=
  .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this)

/-- The CR 702.191a triggered ability expanded from `Increment`:
`"Whenever you cast a spell, if this permanent is a creature and the amount of mana spent to cast
that spell is greater than this creature's power or this creature's toughness, put a +1/+1 counter
on this creature."` -/
def incrementTrigger : TriggeredAbility :=
  { word := .whenever
    pattern := incrementPattern
    interveningIf? := some incrementInterveningIf
    effect := { body := incrementBody } }

/-- True when `ks` contains any `Increment` keyword ability (CR 702.191a). -/
def hasIncrement (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasSimple ks (.mechanic .increment)

/-- Number of `Increment` instances in `ks` (CR 702.191b cumulative multiplicity). -/
def incrementCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countSimple ks (.mechanic .increment)

/-- Recognizer matching exclusively `KeywordAbility.incrementTrigger` (used to establish an exact
bijection between `Keyword.increment` instances and expanded increment triggers across arbitrary
keyword arrays). -/
def isIncrementTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word with
  | .whenever =>
    match tr.pattern with
    | .castSpell { relation := .you, pred := .any } .anyObject none none false none none none none false none false false false =>
      match tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
          tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
          tr.effect.body with
      | .perOccurrence,
        some (.all #[
          .forAll .this (.hasType .creature),
          .any #[
            .cmp .gt (.manaSpent .triggerSubject false false) (.objectStat .power .this),
            .cmp .gt (.manaSpent .triggerSubject false false) (.objectStat .toughness .this)]]),
        [.battlefield], .unlimited, [], [],
        .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) => true
      | _, _, _, _, _, _, _ => false
    | _ => false
  | _ => false

theorem isIncrementTrigger_incrementTrigger :
    isIncrementTrigger incrementTrigger = true := rfl

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Increment` keyword ability in Layer 6 (CR 702.191a). -/
def hasIncrement (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .increment)

/-- Number of `Increment` instances currently on `o` in Layer 6 keywords (CR 702.191b). -/
def incrementCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.incrementCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.increment` -/

private theorem array_filter_incrementCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.incrementCount (ks.filter p) =
      if p Keyword.increment then KeywordAbility.incrementCount ks else 0 :=
  KeywordAbility.array_filter_countSimple_eq (.mechanic .increment) ks p

private theorem foldl_incrementCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.increment then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.increment then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.increment) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

/-! ### 1. CR 702.191a — AST, Canonical Name, Parsing, Tag Matching, Expansion, Mana-Spent Interest & Layer-3 Invariance -/

namespace MechanicKeyword

/-- CR 702.191a: Canonical Oracle text name of `MechanicKeyword.increment`. -/
theorem increment_oracleName : MechanicKeyword.increment.oracleName = "increment" := rfl

/-- CR 702.191a: `MechanicKeyword.increment` belongs to `MechanicKeyword.all`. -/
theorem increment_mem_all : MechanicKeyword.increment ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .increment

/-- CR 702.191a: `MechanicKeyword.ofName?` parses `"increment"` to `some .increment`. -/
theorem increment_ofName? : MechanicKeyword.ofName? "increment" = some .increment := rfl

/-- CR 702.191b: Multiple instances of increment on the same creature trigger separately
(`MechanicKeyword.isCumulative = true`). -/
theorem increment_isCumulative : MechanicKeyword.increment.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.191a: Canonical Oracle text name of `SimpleKeyword.mechanic .increment`. -/
theorem increment_oracleName :
    (SimpleKeyword.mechanic .increment).oracleName = "increment" := rfl

/-- CR 702.191a: `SimpleKeyword.mechanic .increment` belongs to `SimpleKeyword.all`. -/
theorem increment_mem_all : SimpleKeyword.mechanic .increment ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .increment)

/-- CR 702.191a: `SimpleKeyword.ofName?` parses `"increment"` to `some (.mechanic .increment)`. -/
theorem increment_ofName? :
    SimpleKeyword.ofName? "increment" = some (.mechanic .increment) := by
  unfold SimpleKeyword.ofName?
  have htr : "increment".trimAscii.copy = "increment" :=
    trimAscii_copy_eq_self_of_no_ws "increment" (by decide)
  have hlow : "increment".map Char.toLower = "increment" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.191a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Increment"` to
`some (.mechanic .increment)`. -/
theorem increment_ofName?_title :
    SimpleKeyword.ofName? "Increment" = some (.mechanic .increment) := by
  have heq : SimpleKeyword.ofName? "Increment" = SimpleKeyword.ofName? "increment" := by
    unfold SimpleKeyword.ofName?
    have htr1 : "Increment".trimAscii.copy = "Increment" :=
      trimAscii_copy_eq_self_of_no_ws "Increment" (by decide)
    have htr2 : "increment".trimAscii.copy = "increment" :=
      trimAscii_copy_eq_self_of_no_ws "increment" (by decide)
    have hlow1 : "Increment".map Char.toLower = "increment" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    have hlow2 : "increment".map Char.toLower = "increment" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr1, htr2, hlow1, hlow2]
  exact heq.trans increment_ofName?

/-- CR 702.191b: Multiple instances of increment on the same creature trigger separately
(`SimpleKeyword.isCumulative = true`). -/
theorem increment_isCumulative : (SimpleKeyword.mechanic .increment).isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.191a: Layer-3 text-changing effects leave `Keyword.increment`
unchanged. -/
theorem applyTextChanges_increment (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.increment = Keyword.increment :=
  applyTextChanges_simple (.mechanic .increment) tcs

/-- CR 612.2 / 613.1c / 702.191a: Empty Layer-3 text-change list leaves `incrementTrigger`
unchanged. -/
theorem applyTextChanges_empty_incrementTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.incrementTrigger =
      KeywordAbility.incrementTrigger := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.191b: `Keyword.increment` is cumulative (`isCumulative = true`). -/
theorem increment_isCumulative : Keyword.increment.isCumulative = true := rfl

/-- CR 702.191a: `KeywordAbility.ofSimpleName?` parses lowercase `"increment"` to
`some Keyword.increment`. -/
theorem ofSimpleName?_increment :
    KeywordAbility.ofSimpleName? "increment" = some Keyword.increment := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "increment".trimAscii.copy = "increment" :=
    trimAscii_copy_eq_self_of_no_ws "increment" (by decide)
  have hlow : "increment".map Char.toLower = "increment" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.increment_ofName?]
  rfl

/-- CR 702.191a: `KeywordAbility.ofSimpleName?` parses title-case `"Increment"` to
`some Keyword.increment`. -/
theorem ofSimpleName?_increment_title :
    KeywordAbility.ofSimpleName? "Increment" = some Keyword.increment := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Increment".trimAscii.copy = "Increment" :=
    trimAscii_copy_eq_self_of_no_ws "Increment" (by decide)
  have hlow : "Increment".map Char.toLower = "increment" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.increment_ofName?]
  rfl

/-- CR 702.191a: `KeywordAbility.ofSimpleName?` parses uppercase `"INCREMENT"` to
`some Keyword.increment`. -/
theorem ofSimpleName?_increment_upper :
    KeywordAbility.ofSimpleName? "INCREMENT" = some Keyword.increment := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "INCREMENT".trimAscii.copy = "INCREMENT" :=
    trimAscii_copy_eq_self_of_no_ws "INCREMENT" (by decide)
  have hlow : "INCREMENT".map Char.toLower = "increment" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.increment_ofName?]
  rfl

/-- CR 702.191a: `Keyword.increment` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .increment`. -/
theorem matchesTag_increment_simple_iff (sk : SimpleKeyword) :
    Keyword.increment.matchesTag (.simple sk) = true ↔ sk = .mechanic .increment :=
  matchesTag_simple_simple_iff (.mechanic .increment) sk

/-- CR 702.191a: `Keyword.increment` never matches any parameterized keyword tag. -/
theorem matchesTag_increment_param (pt : ParamKeywordTag) :
    Keyword.increment.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .increment) (by decide) pt

/-- CR 702.191a: A `KeywordAbility` matches `KeywordTag.simple (.mechanic .increment)` if and only
if it is `Keyword.increment`. -/
theorem matchesTag_eq_simple_increment_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .increment)) = true ↔ kw = Keyword.increment :=
  matchesTag_eq_simple_iff (.mechanic .increment) kw

/-- CR 702.191a: `KeywordAbility.hasTag ks (.simple (.mechanic .increment))` agrees identically with
`KeywordAbility.hasIncrement ks`. -/
theorem hasTag_increment_eq_hasIncrement (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .increment)) =
      KeywordAbility.hasIncrement ks :=
  hasTag_simple_eq_hasSimple (.mechanic .increment) ks

/-- CR 702.191a: `KeywordAbility.expand Keyword.increment` expands purely to the sole
`"Whenever you cast a spell, if this permanent is a creature and the amount of mana spent to cast
that spell is greater than this creature's power or this creature's toughness, put a +1/+1 counter
on this creature."` triggered ability `incrementTrigger`, with zero static, activated,
special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_increment :
    KeywordAbility.expand Keyword.increment =
      { triggeredAbilities := #[KeywordAbility.incrementTrigger] } := rfl

/-- CR 702.191a: Component projection of `KeywordAbility.expand Keyword.increment`. -/
theorem expand_increment_components :
    (KeywordAbility.expand Keyword.increment).triggeredAbilities = #[KeywordAbility.incrementTrigger] ∧
    (KeywordAbility.expand Keyword.increment).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.increment).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.increment).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.increment).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.increment).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.increment).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.191a / 113.6 / 115.10a / 508.3a / 603.2c / 603.4 / 603.10 / 605.1b: Exact structural
fields of `KeywordAbility.incrementTrigger` — `.whenever`, `.castSpell .you .anyObject`,
non-look-back, non-attack trigger (`isAttackTrigger = false`), `.perOccurrence` grouping,
CR 603.4 intervening-if `some incrementInterveningIf`, battlefield-only `activeZones`, `.unlimited`
per-turn limit, not a mana ability, not a mana-spent-cast scry trigger, untargeted
(`TargetSpec.none`), and body `.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this)`. -/
theorem incrementTrigger_fields :
    incrementTrigger.word = .whenever ∧
    incrementTrigger.pattern = .castSpell .you .anyObject ∧
    incrementTrigger.pattern.usesLookBack = false ∧
    incrementTrigger.pattern.isAttackTrigger = false ∧
    incrementTrigger.grouping = .perOccurrence ∧
    incrementTrigger.interveningIf? = some incrementInterveningIf ∧
    incrementTrigger.activeZones = #[.battlefield] ∧
    incrementTrigger.limit = .unlimited ∧
    incrementTrigger.isManaAbility = false ∧
    incrementTrigger.isManaSpentCastScry = false ∧
    incrementTrigger.effect.targets = .none ∧
    incrementTrigger.effect.body =
      .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this) := by
  have hmana : incrementTrigger.isManaAbility = false := by
    simp [incrementTrigger, incrementPattern, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  have hscry : incrementTrigger.isManaSpentCastScry = false := by
    change (_ && (_ && (_ && ((none == (some ManaSpentPred.fromSource : Option ManaSpentPred)) && _)))) = false
    have hnone : ((none : Option ManaSpentPred) == some .fromSource) = false := rfl
    simp [hnone]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, hscry, rfl, rfl⟩

/-- CR 702.191a: `Keyword.increment` declares `anyAmount = true` mana-spent tracking interest
(matching its expanded `incrementTrigger` intervening-if `.manaSpent .triggerSubject false`). -/
theorem manaSpentInterest_increment :
    KeywordAbility.manaSpentInterest Keyword.increment = { anyAmount := true } := rfl

/-- CR 612.2 / 613.1c / 702.191a: Layer-3 text-changing effects neither add nor remove increment
from any keyword array. -/
theorem hasIncrement_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasIncrement (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasIncrement ks :=
  hasSimple_applyTextChanges (.mechanic .increment) tcs ks

/-- CR 612.2 / 613.1c / 702.191a–b: Layer-3 text-changing effects preserve the exact number of
increment instances in any keyword array. -/
theorem incrementCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.incrementCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.incrementCount ks :=
  countSimple_applyTextChanges (.mechanic .increment) tcs ks

/-! ### 2. CR 702.191b — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.incrementCount ks` is definitionally
`KeywordAbility.countSimple ks (.mechanic .increment)`. -/
theorem incrementCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.incrementCount ks = KeywordAbility.countSimple ks (.mechanic .increment) := rfl

/-- `KeywordAbility.hasIncrement ks = true` if and only if `Keyword.increment ∈ ks`. -/
theorem hasIncrement_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasIncrement ks = true ↔ Keyword.increment ∈ ks :=
  hasSimple_iff_mem (.mechanic .increment) ks

/-- `0 < KeywordAbility.incrementCount ks` if and only if `KeywordAbility.hasIncrement ks = true`. -/
theorem incrementCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.incrementCount ks ↔ KeywordAbility.hasIncrement ks = true :=
  countSimple_pos_iff (.mechanic .increment) ks

/-- `KeywordAbility.incrementCount ks = 0` if and only if
`KeywordAbility.hasIncrement ks = false`. -/
theorem incrementCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.incrementCount ks = 0 ↔ KeywordAbility.hasIncrement ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasIncrement ks with
    | false => rfl
    | true =>
      have hpos := (incrementCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple (.mechanic .increment)

/-- CR 702.191b: Adding `Keyword.increment` always appends a new instance (never deduplicating). -/
theorem add_increment (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.increment = ks.push Keyword.increment := rfl

/-- CR 702.191b: Adding `Keyword.increment` increments `incrementCount` by exactly `1`, even when
`ks` already contains one or more increment instances. -/
theorem incrementCount_add_increment (ks : Array KeywordAbility) :
    KeywordAbility.incrementCount (KeywordAbility.add ks Keyword.increment) =
      KeywordAbility.incrementCount ks + 1 := by
  rw [add_increment, incrementCount_eq_countSimple, countSimple_push]
  rfl

/-- CR 702.191b: `KeywordAbility.add ks k` increases `incrementCount` by `1` when
`k = Keyword.increment` and leaves `incrementCount` unchanged for every other keyword `k`. -/
theorem incrementCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.incrementCount (KeywordAbility.add ks k) =
      KeywordAbility.incrementCount ks + (if k == Keyword.increment then 1 else 0) := by
  by_cases hk : k = Keyword.increment
  · subst hk
    rw [incrementCount_add_increment]
    rfl
  · have hbeq : (k == KeywordAbility.simple (.mechanic .increment)) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .increment)).mp h)
    have hbeq' : (k == Keyword.increment) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · rw [incrementCount_eq_countSimple, countSimple_push, hbeq]
      rfl
    · rfl

/-- CR 702.191b: Merging two increment arrays retains both instances rather than deduplicating. -/
theorem merge_increment_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.increment] #[Keyword.increment] =
      #[Keyword.increment, Keyword.increment] := rfl

/-- CR 702.191b: `KeywordAbility.merge` sums `incrementCount` additively across both arrays. -/
theorem incrementCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.incrementCount (KeywordAbility.merge a b) =
      KeywordAbility.incrementCount a + KeywordAbility.incrementCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.incrementCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.incrementCount acc +
          xs.foldl (fun n k => if k == Keyword.increment then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), incrementCount_add]
      rw [foldl_incrementCount_add_init rest (if k == Keyword.increment then 1 else 0)]
      cases (k == Keyword.increment) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.incrementCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.191a: `KeywordAbility.merge a b` has increment if and only if `a` or `b` has
increment. -/
theorem merge_hasIncrement_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasIncrement (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasIncrement a = true ∨ KeywordAbility.hasIncrement b = true :=
  merge_hasSimple_iff (.mechanic .increment) a b

/-- CR 702.191b: `KeywordAbility.mergeAll` sums `incrementCount` additively across all arrays. -/
theorem incrementCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.incrementCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.incrementCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.incrementCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.incrementCount ks)
          (KeywordAbility.incrementCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), incrementCount_merge]
  exact h kss.toList #[]

/-- CR 702.191a: `KeywordAbility.mergeAll kss` has increment if and only if at least one member
array has increment. -/
theorem mergeAll_hasIncrement_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasIncrement (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasIncrement ks = true :=
  mergeAll_hasSimple_iff (.mechanic .increment) kss

/-- CR 702.191b: `Array.replicate k Keyword.increment` has exact `incrementCount = k`. -/
theorem incrementCount_replicate (k : Nat) :
    KeywordAbility.incrementCount (Array.replicate k Keyword.increment) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.increment =
        (Array.replicate n Keyword.increment).push Keyword.increment := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, incrementCount_eq_countSimple, countSimple_push]
    change KeywordAbility.incrementCount (Array.replicate n Keyword.increment) + 1 = n + 1
    rw [ih]

/-- CR 702.191a–b: `KeywordAbility.expandAll` on `k` increment instances produces exactly `k`
independent copies of `incrementTrigger` and zero non-trigger components. -/
theorem expandAll_increment_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.increment) =
      { triggeredAbilities := Array.replicate k KeywordAbility.incrementTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.increment)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.incrementTrigger } by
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
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.increment) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.incrementTrigger] } := by
      simp [ExpandedKeyword.merge, expand_increment]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 113.7a / 702.191a: `EventObject.hasSimpleKeyword (.mechanic .increment)` agrees with
`KeywordAbility.hasIncrement eo.keywords`. -/
theorem hasSimpleKeyword_increment_eq_hasIncrement (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .increment) = KeywordAbility.hasIncrement eo.keywords := rfl

/-- CR 113.7a / 702.191a: `EventObject.hasSimpleKeyword (.mechanic .increment)` holds if and only
if `Keyword.increment ∈ eo.keywords`. -/
theorem hasSimpleKeyword_increment_iff (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .increment) = true ↔ Keyword.increment ∈ eo.keywords :=
  KeywordAbility.hasIncrement_iff_mem eo.keywords

end EventObject

namespace Game

/-- CR 113.7a / 702.191a: `staticLkiHasKeyword` for the increment keyword tag checks
`KeywordAbility.hasIncrement target.printed.keywords`. -/
theorem staticLkiHasKeyword_increment (target : GameObject) :
    staticLkiHasKeyword target (.simple (.mechanic .increment)) =
      KeywordAbility.hasIncrement target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_increment_eq_hasIncrement]
  cases KeywordAbility.hasIncrement target.printed.keywords <;> rfl

end Game

namespace EvalExpr

/-- CR 113.7a / 702.191a: `viewHasKeywordWith` on an LKI `EventObject` checks
`KeywordAbility.hasIncrement eo.keywords`. -/
theorem viewHasKeywordWith_lki_increment (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple (.mechanic .increment)) =
      KeywordAbility.hasIncrement eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_increment_eq_hasIncrement]
  cases KeywordAbility.hasIncrement eo.keywords <;> rfl

/-- CR 113.7a / 702.191a: `viewHasKeywordWith` on a live LKI-snapshot `GameObject` checks
`KeywordAbility.hasIncrement o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_increment (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple (.mechanic .increment)) =
      KeywordAbility.hasIncrement o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_increment o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of Increment Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants increment (increment is not in the CR 122.1b list of
keyword counters). -/
theorem grantedKeyword?_ne_increment (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.increment :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.increment rfl

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant increment. -/
theorem keywordCounterAbilities_hasIncrement_false (o : GameObject) :
    KeywordAbility.hasIncrement (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .increment)
    CounterKind.grantedKeyword?_ne_increment o

/-- CR 122.1b: Keyword counters contribute `0` increment instances. -/
theorem keywordCounterAbilities_incrementCount_zero (o : GameObject) :
    KeywordAbility.incrementCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .increment)
    CounterKind.grantedKeyword?_ne_increment o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.191a–b / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / 702.191a: Increment functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_increment (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.increment = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.191a: `expandedKeywordTriggers` expands a single `Increment` instance into its
`KeywordAbility.expand` spell-cast triggered ability. -/
theorem expandedKeywordTriggers_increment_singleton :
    expandedKeywordTriggers #[Keyword.increment] =
      (KeywordAbility.expand Keyword.increment).triggeredAbilities := rfl

/-- CR 702.191b: `expandedKeywordTriggers` preserves multiplicity for multiple `Increment`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_increment_pair :
    expandedKeywordTriggers #[Keyword.increment, Keyword.increment] =
      (KeywordAbility.expand Keyword.increment).triggeredAbilities ++
        (KeywordAbility.expand Keyword.increment).triggeredAbilities := rfl

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_inc (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_shared a b

/-- CR 702.191a–b: Pushing `Keyword.increment` onto `ks` appends `incrementTrigger` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_increment (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.increment) =
      (expandedKeywordTriggers ks).push KeywordAbility.incrementTrigger := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_inc,
    expandedKeywordTriggers_increment_singleton, KeywordAbility.expand_increment]
  rfl

/-- CR 702.191b: `expandedKeywordTriggers` on `k` instances of `Keyword.increment` produces exactly
`k` copies of `incrementTrigger`. -/
theorem expandedKeywordTriggers_increment_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.increment) =
      Array.replicate k KeywordAbility.incrementTrigger := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_increment, ih, Array.replicate_succ]

private def isWheneverCastSpellTriggerInc (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern with
  | .whenever, .castSpell .. => true
  | _, _ => false

private theorem isIncrementTrigger_imp_wheneverCastSpell (tr : TriggeredAbility)
    (h : KeywordAbility.isIncrementTrigger tr = true) :
    isWheneverCastSpellTriggerInc tr = true := by
  unfold KeywordAbility.isIncrementTrigger at h
  cases hw : tr.word with
  | whenever =>
    cases hp : tr.pattern with
    | castSpell => simp [isWheneverCastSpellTriggerInc, hw, hp]
    | _ => rw [hw, hp] at h; exact Bool.noConfusion h
  | _ => rw [hw] at h; exact Bool.noConfusion h

private theorem array_filter_eq_empty_of_all_not_inc {α : Type} (xs : Array α) (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true)
    (hall : xs.toList.all (fun x => !q x) = true) :
    xs.filter p = #[] := by
  apply Array.ext'
  rw [Array.toList_filter]
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  have hnq : (!q x) = true := (List.all_eq_true.mp hall) x hx
  cases hp : p x with
  | false => simp
  | true =>
    have hq := hpq x hp
    rw [hq] at hnq
    exact Bool.noConfusion hnq

private theorem expandKwTrigStep_filter_nonIncrement_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.increment) :
    (expandKwTrigStep #[] k).filter KeywordAbility.isIncrementTrigger = #[] := by
  rcases expandKwTrigStep_eq_or #[] k with h0 | h1
  · rw [h0]; rfl
  · rw [h1, Array.empty_append]
    cases k with
    | simple sk =>
      cases sk with
      | prowess =>
        have hno : expandKwTrigStep #[] (.simple .prowess) = #[] := rfl
        rw [hno, Array.empty_append] at h1
        rw [← h1]; rfl
      | extort =>
        have hno : expandKwTrigStep #[] (.simple .extort) = #[] := rfl
        rw [hno, Array.empty_append] at h1
        rw [← h1]; rfl
      | mechanic mk =>
        cases mk with
        | increment => exact absurd rfl hnon
        | _ =>
          exact array_filter_eq_empty_of_all_not_inc _ KeywordAbility.isIncrementTrigger
            isWheneverCastSpellTriggerInc isIncrementTrigger_imp_wheneverCastSpell rfl
      | playtest pk =>
        cases pk <;>
          exact array_filter_eq_empty_of_all_not_inc _ KeywordAbility.isIncrementTrigger
            isWheneverCastSpellTriggerInc isIncrementTrigger_imp_wheneverCastSpell rfl
      | _ =>
        exact array_filter_eq_empty_of_all_not_inc _ KeywordAbility.isIncrementTrigger
          isWheneverCastSpellTriggerInc isIncrementTrigger_imp_wheneverCastSpell rfl
    | playtest pk =>
      cases pk <;>
        exact array_filter_eq_empty_of_all_not_inc _ KeywordAbility.isIncrementTrigger
          isWheneverCastSpellTriggerInc isIncrementTrigger_imp_wheneverCastSpell rfl
    | counted ck _ =>
      cases ck <;>
        exact array_filter_eq_empty_of_all_not_inc _ KeywordAbility.isIncrementTrigger
          isWheneverCastSpellTriggerInc isIncrementTrigger_imp_wheneverCastSpell rfl
    | mayhem cost =>
      have hno : expandKwTrigStep #[] (.mayhem cost) = #[] := rfl
      rw [hno, Array.empty_append] at h1
      rw [← h1]; rfl
    | _ =>
      exact array_filter_eq_empty_of_all_not_inc _ KeywordAbility.isIncrementTrigger
        isWheneverCastSpellTriggerInc isIncrementTrigger_imp_wheneverCastSpell rfl

/-- CR 702.191a–b: Across ANY keyword array `ks` (containing Increment alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `isIncrementTrigger` yields exactly
`Array.replicate (KeywordAbility.incrementCount ks) KeywordAbility.incrementTrigger` — proving an
exact multiplicity-preserving bijection with zero spurious increment triggers from other
keywords. -/
theorem expandedKeywordTriggers_filter_isIncrementTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isIncrementTrigger =
      Array.replicate (KeywordAbility.incrementCount ks) KeywordAbility.incrementTrigger :=
  expandedKeywordTriggers_filter_of_singleton (.mechanic .increment)
    KeywordAbility.incrementTrigger KeywordAbility.isIncrementTrigger rfl
    KeywordAbility.isIncrementTrigger_incrementTrigger
    expandKwTrigStep_filter_nonIncrement_empty ks

/-- CR 702.191a: If `Keyword.increment ∈ ks`, then
`KeywordAbility.incrementTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_increment_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.increment ∈ ks) :
    KeywordAbility.incrementTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.incrementCount ks :=
    (KeywordAbility.incrementCount_pos_iff ks).mpr ((KeywordAbility.hasIncrement_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.incrementTrigger ∈
      Array.replicate (KeywordAbility.incrementCount ks) KeywordAbility.incrementTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isIncrementTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

/-- CR 613.1f / 702.191a: Resolving dynamic protection placeholders neither adds nor removes
increment. -/
theorem resolveProtectionKeywords_hasIncrement (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasIncrement (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasIncrement ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .increment) src ks isLki

/-- CR 613.1f / 702.191b: Resolving dynamic protection placeholders preserves exact
`incrementCount`. -/
theorem resolveProtectionKeywords_incrementCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.incrementCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.incrementCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .increment) src ks isLki

/-- CR 113.7a / 702.191a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
increment presence. -/
theorem baseKeywordsWithCounters_lki_hasIncrement (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasIncrement (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasIncrement o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .increment) g o hlki

/-- CR 113.7a / 702.191b: `baseKeywordsWithCounters` on an LKI snapshot preserves its exact
`incrementCount`. -/
theorem baseKeywordsWithCounters_lki_incrementCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.incrementCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.incrementCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_incrementCount o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.191a: A face-down masked non-LKI permanent has no base increment
(printed increment is hidden face down, and no keyword counter grants increment). -/
theorem baseKeywordsWithCounters_faceDown_hasIncrement_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasIncrement (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .increment)
    CounterKind.grantedKeyword?_ne_increment g o hlki hfd

/-- CR 708.2a / 122.1b / 702.191b: A face-down masked non-LKI permanent has base
`incrementCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_incrementCount_zero (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.incrementCount (g.baseKeywordsWithCounters o) = 0 :=
  (KeywordAbility.incrementCount_eq_zero_iff _).mpr
    (baseKeywordsWithCounters_faceDown_hasIncrement_false g o hlki hfd)

/-- CR 613.1a,c / 122.1b / 702.191a: On a face-up non-LKI object, `baseKeywordsWithCounters` has
increment if and only if its Layer-1 `baseCard` has increment. -/
theorem baseKeywordsWithCounters_faceUp_hasIncrement (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasIncrement (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasIncrement (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .increment)
    CounterKind.grantedKeyword?_ne_increment g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.191b: On a face-up non-LKI object, `baseKeywordsWithCounters` has
the exact `incrementCount` of its Layer-1 `baseCard`. -/
theorem baseKeywordsWithCounters_faceUp_incrementCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.incrementCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.incrementCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.incrementCount_merge, resolveProtectionKeywords_incrementCount,
    keywordCounterAbilities_incrementCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.incrementCount_applyTextChanges]

/-- CR 113.7a / 702.191a: `Game.hasIncrement` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasIncrement_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasIncrement o = KeywordAbility.hasIncrement o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .increment) g o hlki

/-- CR 113.7a / 702.191a: `Game.hasIncrement` on `lkiEventObjectAsGameObject eo` recovers
`KeywordAbility.hasIncrement eo.keywords`. -/
theorem hasIncrement_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasIncrement (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasIncrement eo.keywords := by
  rw [hasIncrement_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasIncrement (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasIncrement kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasIncrement
      rw [KeywordAbility.hasSimple_push]
      change (KeywordAbility.hasSimple kws (.mechanic .increment) || false) =
        KeywordAbility.hasSimple kws (.mechanic .increment)
      exact Bool.or_false _
  have hch : KeywordAbility.hasIncrement
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords) =
      KeywordAbility.hasIncrement eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasIncrement_iff]
      have hnc : KeywordAbility.hasIncrement #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasIncrement
        rw [KeywordAbility.hasSimple_eq_any_list]
        rfl
      simp [hnc]
  change KeywordAbility.hasIncrement (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasIncrement eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 708.2a / 305.7 / 702.191a: `mkLayer6InitState` masks all base increment when face down or
stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_hasIncrement (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasIncrement
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .increment) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 708.2a / 305.7 / 702.191b: `mkLayer6InitState` yields `incrementCount = 0` when face down or
stripped by CR 305.7. -/
theorem mkLayer6InitState_masked_incrementCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.incrementCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
  (KeywordAbility.incrementCount_eq_zero_iff _).mpr
    (mkLayer6InitState_masked_hasIncrement mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 613.1a,c,f / 702.191a: `mkLayer6InitState` on a face-up unstripped object preserves base
increment presence whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_hasIncrement (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasIncrement
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasIncrement bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .increment) mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.191b: `mkLayer6InitState` on a face-up unstripped object preserves the
exact printed `incrementCount` (including multiple printed increment instances) whenever keywords
are tracked. -/
theorem mkLayer6InitState_faceUp_incrementCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.incrementCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.incrementCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_incrementCount]
  split
  · rfl
  · exact KeywordAbility.incrementCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / 702.191a: `"loses all abilities"` (`AbilityRemoval.all`) removes all increment. -/
theorem applyLayer6Removal_all_hasIncrement (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasIncrement (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .increment) trackKw isOnBf st

/-- CR 613.1f / 702.191b: `"loses all abilities"` reduces `incrementCount` to `0`. -/
theorem applyLayer6Removal_all_incrementCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.incrementCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 :=
  (KeywordAbility.incrementCount_eq_zero_iff _).mpr
    (applyLayer6Removal_all_hasIncrement trackKw isOnBf st)

/-- CR 613.1f / 702.191a: `"loses indestructible"` leaves increment presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasIncrement (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasIncrement (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasIncrement st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .increment) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.191b: `"loses indestructible"` preserves exact `incrementCount`. -/
theorem applyLayer6Removal_loseIndestructible_incrementCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.incrementCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.incrementCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_incrementCount_eq]
    rfl
  · rfl

/-- CR 613.1f / 702.191a: `"loses [keywords]"` removes increment whenever
`Keyword.increment ∈ ks`. -/
theorem applyLayer6Removal_loseIncrement_hasIncrement (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.increment ∈ ks) :
    KeywordAbility.hasIncrement (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .increment) isOnBf ks st hmem

/-- CR 613.1f / 702.191b: `"loses [keywords]"` zeroes `incrementCount` (removing every increment
instance) whenever `Keyword.increment ∈ ks`. -/
theorem applyLayer6Removal_loseIncrement_incrementCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.increment ∈ ks) :
    KeywordAbility.incrementCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 :=
  (KeywordAbility.incrementCount_eq_zero_iff _).mpr
    (applyLayer6Removal_loseIncrement_hasIncrement isOnBf ks st hmem)

/-- CR 613.1f / 702.191a: `"loses [keywords]"` leaves increment presence untouched whenever
`Keyword.increment ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_increment (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.increment ∉ ks) :
    KeywordAbility.hasIncrement (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasIncrement st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .increment) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.191b: `"loses [keywords]"` preserves exact `incrementCount` whenever
`Keyword.increment ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_incrementCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.increment ∉ ks) :
    KeywordAbility.incrementCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.incrementCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_incrementCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [Bool.not_eq_true', ← Array.any_toList] at hfalse
      have hex : ∃ r ∈ ks.toList,
          (match r, Keyword.increment with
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
        have hsk : sk' = .mechanic .increment :=
          (simpleKeyword_beq_iff sk' (.mechanic .increment)).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? => cases q? <;> exact Bool.noConfusion hmatch
      | protection pq => cases pq <;> exact Bool.noConfusion hmatch
      | ward _ | disguise _ | outlast _ | blitz _ | reinforce _ _ | transfigure _ | transmute _ | scavenge _ | entwine _
      | freerunning _ | surge _ | offspring _ | prowl _ | emerge _ _ =>
        exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.191b: Layer-6 ability removals never increase `incrementCount`. -/
theorem applyLayer6Removal_incrementCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.incrementCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.incrementCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .increment) trackKw isOnBf rem st

/-- CR 613.1f / 702.191a: Any Layer-6 entry whose `addKw` contains increment grants increment to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasIncrement_of_addIncrement (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasIncrement e.addKw = true) :
    KeywordAbility.hasIncrement (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .increment) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.191b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` adds `e.addKw`'s `incrementCount` cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_incrementCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.incrementCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.incrementCount cur.kw + KeywordAbility.incrementCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.incrementCount_merge cur.kw e.addKw

/-- CR 101.2 / 613.1f / 702.191b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases `incrementCount`. -/
theorem finalizeLayer6State_incrementCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.incrementCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.incrementCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .increment) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 101.2 / 613.1f / 702.191a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Increment instance in `fin.kw` as an `incrementTrigger` in the finalized `triggers`
array (while stripping any increment forbidden by `cantHaveKeywords`). -/
theorem finalizeLayer6State_full_increment_triggers (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    Keyword.increment ∈ fin.kw → KeywordAbility.incrementTrigger ∈ fin.triggers := by
  intro fin hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.incrementTrigger ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_increment_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hkw))))

/-- CR 702.191a–b / 613.1f: In `.full` mode, the number of `incrementTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.incrementCount fin.kw` (one separate
`incrementTrigger` per finalized Increment instance). -/
theorem finalizeLayer6State_full_incrementTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.incrementCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isIncrementTrigger).size := by
  intro fin
  change KeywordAbility.incrementCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isIncrementTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isIncrementTrigger).size =
        (u.filter KeywordAbility.isIncrementTrigger).size +
          (v.filter KeywordAbility.isIncrementTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isIncrementTrigger =
        u.filter KeywordAbility.isIncrementTrigger ++
          v.filter KeywordAbility.isIncrementTrigger := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isIncrementTrigger, Array.size_replicate]
  omega

/-- CR 613.1f / 702.191a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasIncrement`. -/
theorem evalLayer6Fast_hasIncrement_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasIncrement (g.evalLayer6Fast o).kw =
      KeywordAbility.hasIncrement (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasIncrement (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.191b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.incrementCount` over `.kw`. -/
theorem evalLayer6Fast_incrementCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.incrementCount (g.evalLayer6Fast o).kw =
      KeywordAbility.incrementCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.incrementCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.191a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Increment triggers). -/
theorem triggeredAbilities_eq_evalLayer6_increment (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.191a: `Game.snapshot g o` records the exact Layer-6 increment presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasIncrement_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasIncrement (g.snapshot o).keywords =
      KeywordAbility.hasIncrement (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.191a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on increment presence. -/
theorem snapshot_hasIncrement_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasIncrement (g.snapshot o).keywords =
      KeywordAbility.hasIncrement (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasIncrement_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.191b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on keyword-array `incrementCount`. -/
theorem snapshot_incrementCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.incrementCount (g.snapshot o).keywords =
      KeywordAbility.incrementCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_incrementCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.191a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_increment (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 702.191a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its Layer-6 increment presence. -/
theorem hasIncrement_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.hasIncrement (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.hasIncrement (g.evalLayer6 o).kw := by
  rw [hasIncrement_lkiEventObjectAsGameObject, snapshot_hasIncrement_eq_evalLayer6]

end Game
end Mtg.Engine
