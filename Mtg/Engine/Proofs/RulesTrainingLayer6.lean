import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.149 Training AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesTrainingLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.149 (Training)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.149a** (AST, `MechanicKeyword.training` / `SimpleKeyword.mechanic .training` canonical
  Oracle name `"training"` and parsing across lowercase/title/uppercase forms, `KeywordTag`
  matching and `hasTag` equivalence with `KeywordAbility.hasTraining`, exact
  `KeywordAbility.expand Keyword.training` producing the sole `"Whenever this creature and at least
  one other creature with power greater than this creature's power attack, put a +1/+1 counter on
  this creature."` triggered ability `trainingTrigger` with zero static/activated/special-action/
  additional-cost/alternative-cost/spell-instruction expansions, `usesLookBack = false` per
  CR 603.10, `isAttackTrigger = true` per CR 508.3a / 603.2d, `activeZones = #[.battlefield]` per
  CR 113.6, `interveningIf? = none` per CR 603.4, `effect.targets = .none` per CR 115.10a,
  `grouping = .perOccurrence` per CR 603.2c, `limit = .unlimited`, `isManaAbility = false` per
  CR 605.1b, `isManaSpentCastScry = false`, Layer-3 text-change invariance across
  `Keyword.training`, `hasTraining`, and `trainingCount` (plus empty text-change invariance on
  `trainingTrigger`) per CR 612.2 / 613.1c, and `EventObject` / `staticLkiHasKeyword` /
  `viewHasKeywordWith` LKI consistency)
- **CR 702.149b** (cumulative multiplicity of multiple training instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.training` instance additively
  rather than deduplicating, `KeywordAbility.trainingCount` exact additivity across `add`, `merge`,
  `mergeAll`, and `Array.replicate`, `KeywordAbility.expandAll` emitting one `trainingTrigger` per
  `Keyword.training` instance, and exact `expandedKeywordTriggers` bijection with
  `KeywordAbility.trainingCount` across arbitrary keyword arrays)
- **CR 122.1b** (absence of training keyword counters: `CounterKind.grantedKeyword?_ne_training`,
  `keywordCounterAbilities_hasTraining_false`, and `keywordCounterAbilities_trainingCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.149a–b / 702.178b / 708.2a**
  (CR 702.178b battlefield-only zone filter in `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down/stripped masking and
  face-up multiplicity preservation, `applyLayer6Removal` across `.all`, `.loseIndestructible`, and
  selective `.loseKeywords`, `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2
  `cantHaveKeywords` suppression and `.full`-mode trigger preservation, `evalLayer6Fast` vs.
  `evalLayer6` agreement on keywords, training count, and triggered abilities, and
  `Game.snapshot` / `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesTraining`, which adds CR 702.149a–c trigger-pattern matching
(`BatchEventMask` for `hasAttack` and `hasTrain`, `patternCouldMatchMask`, `matchCombatPattern` on
`.attacksWithGreaterPower (.sameAs .this)`, `matchPermanentStatePattern` on `.trains`, and
`matchAtomicPattern`), signed Layer-7 power comparisons (CR 107.1b) across arbitrary attack targets
(CR 310.9b / 506.3), single-hit deduplication across multiple stronger co-attackers (CR 603.2c),
entering-attacking exclusion (`becameAttacking`, CR 508.3a) and non-`attackersDeclared` exclusion
(CR 506.4 / 509.1g–h / 509.3c), unconditional firing without an intervening-if clause
(`triggerConditionHolds`, CR 603.4), CR 603.2d trigger doubling for both Training
(`isAttackTrigger = true`) and `"trains"` watchers (`isAttackTrigger = false`), CR 800.4d
departed-controller suppression (`enqueueWaitingTriggers`), combat reducers & phased-out
battlefield exclusion (CR 110.1 / 506.4 / 508.1m / 702.26b), trigger-resolution counter placement
and CR 702.149c `finishTrain` / `WorkStep.finishTrain` / `PermanentEvent.trained` iff
characterization (CR 101.2 / 110.1 / 113.7a / 115.10a / 122.1 / 400.7 / 506.4 / 603.4 / 616.1 /
700.7 / 702.26b), permanent counter reducers & CR 702.149b multi-instance accumulation, Layer 7c–7d
P/T & switch ordering (CR 122.1a / 613.4c–d), CR 514.2 cleanup persistence, and CR 704.5q
`+1/+1` / `-1 / -1` counter annihilation.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- The CR 702.149a trigger pattern `"Whenever this creature and at least one other creature with
power greater than this creature's power attack"`. -/
def trainingPattern : TriggerPattern :=
  .attacksWithGreaterPower (.sameAs .this)

/-- The CR 702.149a/c resolution body executing `PermanentOp.train .this` (put a `+1/+1` counter
on this creature and emit `PermanentEvent.trained` iff one or more `+1/+1` counters were actually
put on it). -/
def trainingBody : Instruction :=
  .permanent (.train .this)

/-- The CR 702.149a triggered ability expanded from `Training`:
`"Whenever this creature and at least one other creature with power greater than this creature's power attack, put a +1/+1 counter on this creature."` -/
def trainingTrigger : TriggeredAbility :=
  { word := .whenever
    pattern := trainingPattern
    effect := { body := trainingBody } }

/-- Number of `Training` instances in `ks` (CR 702.149b cumulative multiplicity). -/
def trainingCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countSimple ks (.mechanic .training)

/-- Recognizer matching exclusively `KeywordAbility.trainingTrigger` (used to establish an exact
bijection between `Keyword.training` instances and expanded training triggers across arbitrary
keyword arrays). -/
def isTrainingTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever,
    .attacksWithGreaterPower (.sameAs .this),
    .perOccurrence, none, [.battlefield], .unlimited, [], [],
    .permanent (.train .this) => true
  | _, _, _, _, _, _, _, _, _ => false

theorem isTrainingTrigger_trainingTrigger :
    isTrainingTrigger trainingTrigger = true := rfl

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Training` keyword ability in Layer 6 (CR 702.149a). -/
def hasTraining (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .training)

/-- Number of `Training` instances currently on `o` in Layer 6 keywords (CR 702.149b). -/
def trainingCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.trainingCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.training` -/

private theorem list_countSimple_training_filter_eq (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) (init : Nat) :
    (xs.filter p).foldl (fun n k => if k == Keyword.training then n + 1 else n) init =
      if p Keyword.training then
        xs.foldl (fun n k => if k == Keyword.training then n + 1 else n) init
      else init := by
  induction xs generalizing init with
  | nil =>
    cases p Keyword.training <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | true =>
      by_cases hk : k = Keyword.training
      · subst hk
        have hbeq : (Keyword.training == Keyword.training) = true :=
          (keyword_beq_simple_iff Keyword.training (.mechanic .training)).mpr rfl
        simp only [List.foldl_cons, hp, hbeq, ↓reduceIte]
        have h := ih (init + 1)
        simpa [hp] using h
      · have hbeq : (k == Keyword.training) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .training)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | false =>
      by_cases hk : k = Keyword.training
      · subst hk
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h := ih init
        simpa [hp] using h
      · have hbeq : (k == Keyword.training) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .training)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init

private theorem array_filter_trainingCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.trainingCount (ks.filter p) =
      if p Keyword.training then KeywordAbility.trainingCount ks else 0 := by
  unfold KeywordAbility.trainingCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_filter, ← Array.foldl_toList]
  exact list_countSimple_training_filter_eq p ks.toList 0

private theorem foldl_trainingCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.training then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.training then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.training) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

private theorem trainingCount_append (a b : Array KeywordAbility) :
    KeywordAbility.trainingCount (a ++ b) =
      KeywordAbility.trainingCount a + KeywordAbility.trainingCount b := by
  unfold KeywordAbility.trainingCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append, ← Array.foldl_toList,
    ← Array.foldl_toList]
  exact foldl_trainingCount_add_init b.toList _

/-! ### 1. CR 702.149a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer-3 Invariance -/

namespace MechanicKeyword

/-- CR 702.149a: Canonical Oracle text name of `MechanicKeyword.training`. -/
theorem training_oracleName : MechanicKeyword.training.oracleName = "training" := rfl

/-- CR 702.149a: `MechanicKeyword.training` belongs to `MechanicKeyword.all`. -/
theorem training_mem_all : MechanicKeyword.training ∈ MechanicKeyword.all := by
  simp [MechanicKeyword.all]

/-- CR 702.149a: `MechanicKeyword.ofName?` parses `"training"` to `some .training`. -/
theorem training_ofName? : MechanicKeyword.ofName? "training" = some .training := rfl

/-- CR 702.149b: Multiple instances of training on the same creature trigger separately
(`MechanicKeyword.isCumulative = true`). -/
theorem training_isCumulative : MechanicKeyword.training.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.149a: Canonical Oracle text name of `SimpleKeyword.mechanic .training`. -/
theorem training_oracleName :
    (SimpleKeyword.mechanic .training).oracleName = "training" := rfl

/-- CR 702.149a: `SimpleKeyword.mechanic .training` belongs to `SimpleKeyword.all`. -/
theorem training_mem_all : SimpleKeyword.mechanic .training ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all, MechanicKeyword.all]

/-- CR 702.149a: `SimpleKeyword.ofName?` parses `"training"` to `some (.mechanic .training)`. -/
theorem training_ofName? :
    SimpleKeyword.ofName? "training" = some (.mechanic .training) := by
  unfold SimpleKeyword.ofName?
  have htr : "training".trimAscii.copy = "training" :=
    trimAscii_copy_eq_self_of_no_ws "training" (by decide)
  have hlow : "training".map Char.toLower = "training" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.149a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Training"` to
`some (.mechanic .training)`. -/
theorem training_ofName?_title :
    SimpleKeyword.ofName? "Training" = some (.mechanic .training) := by
  unfold SimpleKeyword.ofName?
  have htr : "Training".trimAscii.copy = "Training" :=
    trimAscii_copy_eq_self_of_no_ws "Training" (by decide)
  have hlow : "Training".map Char.toLower = "training" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.149b: Multiple instances of training on the same creature trigger separately
(`SimpleKeyword.isCumulative = true`). -/
theorem training_isCumulative : (SimpleKeyword.mechanic .training).isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.149a: Layer-3 text-changing effects leave `Keyword.training`
unchanged. -/
theorem applyTextChanges_training (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.training = Keyword.training :=
  applyTextChanges_simple (.mechanic .training) tcs

/-- CR 612.2 / 613.1c / 702.149a: Empty Layer-3 text-change list leaves `trainingTrigger`
unchanged. -/
theorem applyTextChanges_empty_trainingTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.trainingTrigger =
      KeywordAbility.trainingTrigger := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.149b: `Keyword.training` is cumulative (`isCumulative = true`). -/
theorem training_isCumulative : Keyword.training.isCumulative = true := rfl

/-- CR 702.149a: `KeywordAbility.ofSimpleName?` parses lowercase `"training"` to
`some Keyword.training`. -/
theorem ofSimpleName?_training :
    KeywordAbility.ofSimpleName? "training" = some Keyword.training := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "training".trimAscii.copy = "training" :=
    trimAscii_copy_eq_self_of_no_ws "training" (by decide)
  have hlow : "training".map Char.toLower = "training" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.training_ofName?]
  rfl

/-- CR 702.149a: `KeywordAbility.ofSimpleName?` parses title-case `"Training"` to
`some Keyword.training`. -/
theorem ofSimpleName?_training_title :
    KeywordAbility.ofSimpleName? "Training" = some Keyword.training := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Training".trimAscii.copy = "Training" :=
    trimAscii_copy_eq_self_of_no_ws "Training" (by decide)
  have hlow : "Training".map Char.toLower = "training" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.training_ofName?]
  rfl

/-- CR 702.149a: `KeywordAbility.ofSimpleName?` parses uppercase `"TRAINING"` to
`some Keyword.training`. -/
theorem ofSimpleName?_training_upper :
    KeywordAbility.ofSimpleName? "TRAINING" = some Keyword.training := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "TRAINING".trimAscii.copy = "TRAINING" :=
    trimAscii_copy_eq_self_of_no_ws "TRAINING" (by decide)
  have hlow : "TRAINING".map Char.toLower = "training" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.training_ofName?]
  rfl

/-- CR 702.149a: `Keyword.training` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .training`. -/
theorem matchesTag_training_simple_iff (sk : SimpleKeyword) :
    Keyword.training.matchesTag (.simple sk) = true ↔ sk = .mechanic .training :=
  matchesTag_simple_simple_iff (.mechanic .training) sk

/-- CR 702.149a: `Keyword.training` never matches any parameterized keyword tag. -/
theorem matchesTag_training_param (pt : ParamKeywordTag) :
    Keyword.training.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .training) (by decide) pt

/-- CR 702.149a: A `KeywordAbility` matches `KeywordTag.simple (.mechanic .training)` if and only if
it is `Keyword.training`. -/
theorem matchesTag_eq_simple_training_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .training)) = true ↔ kw = Keyword.training := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .training) = true ↔
      KeywordAbility.simple sk = Keyword.training
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.149a: `KeywordAbility.hasTag ks (.simple (.mechanic .training))` agrees identically with
`KeywordAbility.hasTraining ks`. -/
theorem hasTag_training_eq_hasTraining (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .training)) =
      KeywordAbility.hasTraining ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag KeywordAbility.hasTraining
  rw [← Array.any_toList, List.any_eq_true, hasSimple_iff_mem]
  constructor
  · rintro ⟨k, hk, hm⟩
    rw [(matchesTag_eq_simple_training_iff k).mp hm] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨Keyword.training, Array.mem_toList_iff.mpr hmem,
      (matchesTag_eq_simple_training_iff Keyword.training).mpr rfl⟩

/-- CR 702.149a: `KeywordAbility.expand Keyword.training` expands purely to the sole
`"Whenever this creature and at least one other creature with power greater than this creature's power attack, put a +1/+1 counter on this creature."`
triggered ability `trainingTrigger`, with zero static, activated, special-action, additional-cost,
alternative-cost, or spell-instruction components. -/
theorem expand_training :
    KeywordAbility.expand Keyword.training =
      { triggeredAbilities := #[KeywordAbility.trainingTrigger] } := rfl

/-- CR 702.149a: Component projection of `KeywordAbility.expand Keyword.training`. -/
theorem expand_training_components :
    (KeywordAbility.expand Keyword.training).triggeredAbilities = #[KeywordAbility.trainingTrigger] ∧
    (KeywordAbility.expand Keyword.training).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.training).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.training).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.training).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.training).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.training).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.149a / 113.6 / 115.10a / 508.3a / 603.2c–d / 603.4 / 603.10 / 605.1b: Exact structural
fields of `KeywordAbility.trainingTrigger` — `.whenever`,
`.attacksWithGreaterPower (.sameAs .this)`, non-look-back, attack trigger (`isAttackTrigger = true`),
`.perOccurrence` grouping, no intervening-if, battlefield-only `activeZones`, `.unlimited` per-turn
limit, not a mana ability, not a mana-spent-cast scry trigger, untargeted (`TargetSpec.none`), and
resolving `PermanentOp.train .this`. -/
theorem trainingTrigger_fields :
    trainingTrigger.word = .whenever ∧
    trainingTrigger.pattern = trainingPattern ∧
    trainingTrigger.pattern.usesLookBack = false ∧
    trainingTrigger.pattern.isAttackTrigger = true ∧
    trainingTrigger.grouping = .perOccurrence ∧
    trainingTrigger.interveningIf? = none ∧
    trainingTrigger.activeZones = #[.battlefield] ∧
    trainingTrigger.limit = .unlimited ∧
    trainingTrigger.isManaAbility = false ∧
    trainingTrigger.isManaSpentCastScry = false ∧
    trainingTrigger.effect.targets = .none ∧
    trainingTrigger.effect.body = trainingBody := by
  have hmana : trainingTrigger.isManaAbility = false := by
    simp [trainingTrigger, trainingPattern, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.149a: Layer-3 text-changing effects neither add nor remove training
from any keyword array. -/
theorem hasTraining_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasTraining (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasTraining ks :=
  hasSimple_applyTextChanges (.mechanic .training) tcs ks

/-- CR 612.2 / 613.1c / 702.149a–b: Layer-3 text-changing effects preserve the exact number of
training instances in any keyword array. -/
theorem trainingCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.trainingCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.trainingCount ks :=
  countSimple_applyTextChanges (.mechanic .training) tcs ks

/-! ### 2. CR 702.149b — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.trainingCount ks` is definitionally
`KeywordAbility.countSimple ks (.mechanic .training)`. -/
theorem trainingCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.trainingCount ks = KeywordAbility.countSimple ks (.mechanic .training) := rfl

/-- `KeywordAbility.hasTraining ks = true` if and only if `Keyword.training ∈ ks`. -/
theorem hasTraining_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasTraining ks = true ↔ Keyword.training ∈ ks :=
  hasSimple_iff_mem (.mechanic .training) ks

/-- `0 < KeywordAbility.trainingCount ks` if and only if `KeywordAbility.hasTraining ks = true`. -/
theorem trainingCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.trainingCount ks ↔ KeywordAbility.hasTraining ks = true :=
  countSimple_pos_iff (.mechanic .training) ks

/-- `KeywordAbility.trainingCount ks = 0` if and only if `KeywordAbility.hasTraining ks = false`. -/
theorem trainingCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.trainingCount ks = 0 ↔ KeywordAbility.hasTraining ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasTraining ks with
    | false => rfl
    | true =>
      have hpos := (trainingCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple (.mechanic .training)

/-- CR 702.149b: Adding `Keyword.training` always appends a new instance (never deduplicating). -/
theorem add_training (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.training = ks.push Keyword.training := rfl

/-- CR 702.149b: Adding `Keyword.training` increments `trainingCount` by exactly `1`, even when
`ks` already contains one or more training instances. -/
theorem trainingCount_add_training (ks : Array KeywordAbility) :
    KeywordAbility.trainingCount (KeywordAbility.add ks Keyword.training) =
      KeywordAbility.trainingCount ks + 1 := by
  rw [add_training, trainingCount_eq_countSimple, countSimple_push]
  rfl

/-- CR 702.149b: `KeywordAbility.add ks k` increases `trainingCount` by `1` when
`k = Keyword.training` and leaves `trainingCount` unchanged for every other keyword `k`. -/
theorem trainingCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.trainingCount (KeywordAbility.add ks k) =
      KeywordAbility.trainingCount ks + (if k == Keyword.training then 1 else 0) := by
  by_cases hk : k = Keyword.training
  · subst hk
    rw [trainingCount_add_training]
    rfl
  · have hbeq : (k == KeywordAbility.simple (.mechanic .training)) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .training)).mp h)
    have hbeq' : (k == Keyword.training) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · rw [trainingCount_eq_countSimple, countSimple_push, hbeq]
      rfl
    · rfl

/-- CR 702.149b: Merging two training arrays retains both instances rather than deduplicating. -/
theorem merge_training_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.training] #[Keyword.training] =
      #[Keyword.training, Keyword.training] := rfl

/-- CR 702.149b: `KeywordAbility.merge` sums `trainingCount` additively across both arrays. -/
theorem trainingCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.trainingCount (KeywordAbility.merge a b) =
      KeywordAbility.trainingCount a + KeywordAbility.trainingCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.trainingCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.trainingCount acc +
          xs.foldl (fun n k => if k == Keyword.training then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), trainingCount_add]
      rw [foldl_trainingCount_add_init rest (if k == Keyword.training then 1 else 0)]
      cases (k == Keyword.training) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.trainingCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.149a: `KeywordAbility.merge a b` has training if and only if `a` or `b` has training. -/
theorem merge_hasTraining_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasTraining (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasTraining a = true ∨ KeywordAbility.hasTraining b = true :=
  merge_hasSimple_iff (.mechanic .training) a b

/-- CR 702.149b: `KeywordAbility.mergeAll` sums `trainingCount` additively across all arrays. -/
theorem trainingCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.trainingCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.trainingCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.trainingCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.trainingCount ks)
          (KeywordAbility.trainingCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), trainingCount_merge]
  exact h kss.toList #[]

/-- CR 702.149a: `KeywordAbility.mergeAll kss` has training if and only if at least one member
array has training. -/
theorem mergeAll_hasTraining_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasTraining (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasTraining ks = true :=
  mergeAll_hasSimple_iff (.mechanic .training) kss

/-- CR 702.149b: `Array.replicate k Keyword.training` has exact `trainingCount = k`. -/
theorem trainingCount_replicate (k : Nat) :
    KeywordAbility.trainingCount (Array.replicate k Keyword.training) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.training =
        (Array.replicate n Keyword.training).push Keyword.training := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, trainingCount_eq_countSimple, countSimple_push]
    change KeywordAbility.trainingCount (Array.replicate n Keyword.training) + 1 = n + 1
    rw [ih]

/-- CR 702.149a–b: `KeywordAbility.expandAll` on `k` training instances produces exactly `k`
independent copies of `trainingTrigger` and zero non-trigger components. -/
theorem expandAll_training_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.training) =
      { triggeredAbilities := Array.replicate k KeywordAbility.trainingTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.training)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.trainingTrigger } by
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
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.training) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.trainingTrigger] } := by
      simp [ExpandedKeyword.merge, expand_training]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 113.7a / 702.149a: `EventObject.hasSimpleKeyword (.mechanic .training)` agrees with
`KeywordAbility.hasTraining eo.keywords`. -/
theorem hasSimpleKeyword_training_eq_hasTraining (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .training) = KeywordAbility.hasTraining eo.keywords := rfl

/-- CR 113.7a / 702.149a: `EventObject.hasSimpleKeyword (.mechanic .training)` holds if and only if
`Keyword.training ∈ eo.keywords`. -/
theorem hasSimpleKeyword_training_iff (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .training) = true ↔ Keyword.training ∈ eo.keywords :=
  KeywordAbility.hasTraining_iff_mem eo.keywords

end EventObject

namespace Game

/-- CR 113.7a / 702.149a: `staticLkiHasKeyword` for the training keyword tag checks
`KeywordAbility.hasTraining target.printed.keywords`. -/
theorem staticLkiHasKeyword_training (target : GameObject) :
    staticLkiHasKeyword target (.simple (.mechanic .training)) =
      KeywordAbility.hasTraining target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_training_eq_hasTraining]
  cases KeywordAbility.hasTraining target.printed.keywords <;> rfl

end Game

namespace EvalExpr

/-- CR 113.7a / 702.149a: `viewHasKeywordWith` on an LKI `EventObject` checks
`KeywordAbility.hasTraining eo.keywords`. -/
theorem viewHasKeywordWith_lki_training (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple (.mechanic .training)) =
      KeywordAbility.hasTraining eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_training_eq_hasTraining]
  cases KeywordAbility.hasTraining eo.keywords <;> rfl

/-- CR 113.7a / 702.149a: `viewHasKeywordWith` on a live LKI-snapshot `GameObject` checks
`KeywordAbility.hasTraining o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_training (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple (.mechanic .training)) =
      KeywordAbility.hasTraining o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_training o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of Training Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants training (training is not in the CR 122.1b list of
keyword counters). -/
theorem grantedKeyword?_ne_training (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.training := by
  cases k <;> simp [CounterKind.grantedKeyword?, Keyword.training]

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant training. -/
theorem keywordCounterAbilities_hasTraining_false (o : GameObject) :
    KeywordAbility.hasTraining (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .training)
    CounterKind.grantedKeyword?_ne_training o

/-- CR 122.1b: Keyword counters contribute `0` training instances. -/
theorem keywordCounterAbilities_trainingCount_zero (o : GameObject) :
    KeywordAbility.trainingCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .training)
    CounterKind.grantedKeyword?_ne_training o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.149a–b / 702.178b / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / 702.149a / 702.178b: Training functions exclusively on the battlefield (so
off-battlefield `Max speed —` or non-battlefield zone filters never activate training outside
the battlefield). -/
theorem keywordFunctionsInZone_training (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.training = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.149a: `expandedKeywordTriggers` expands a single `Training` instance into its
`KeywordAbility.expand` declare-attackers triggered ability. -/
theorem expandedKeywordTriggers_training_singleton :
    expandedKeywordTriggers #[Keyword.training] =
      (KeywordAbility.expand Keyword.training).triggeredAbilities := rfl

/-- CR 702.149b: `expandedKeywordTriggers` preserves multiplicity for multiple `Training`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_training_pair :
    expandedKeywordTriggers #[Keyword.training, Keyword.training] =
      (KeywordAbility.expand Keyword.training).triggeredAbilities ++
        (KeywordAbility.expand Keyword.training).triggeredAbilities := rfl

/-- CR 702.149a–b: Pushing `Keyword.training` onto `ks` appends `trainingTrigger` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_training (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.training) =
      (expandedKeywordTriggers ks).push KeywordAbility.trainingTrigger := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_shared,
    expandedKeywordTriggers_training_singleton, KeywordAbility.expand_training]
  rfl

/-- CR 702.149b: `expandedKeywordTriggers` on `k` instances of `Keyword.training` produces exactly
`k` copies of `trainingTrigger`. -/
theorem expandedKeywordTriggers_training_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.training) =
      Array.replicate k KeywordAbility.trainingTrigger := by
  induction k with
  | zero => exact expandedKeywordTriggers_empty
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_training, ih, Array.replicate_succ]

private theorem expand_nonTraining_isTrainingTrigger_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.training) :
    (KeywordAbility.expand k).triggeredAbilities.filter KeywordAbility.isTrainingTrigger = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk with
      | training => exact absurd rfl hnon
      | _ => rfl
    | playtest pk =>
      cases pk <;> rfl
    | _ => rfl
  | playtest pk =>
    cases pk <;> rfl
  | counted ck n =>
    cases ck <;> rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

private theorem expandedKeywordTriggers_singleton_filter_nonTraining_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.training) :
    (expandedKeywordTriggers #[k]).filter KeywordAbility.isTrainingTrigger = #[] := by
  rcases expandedKeywordTriggers_singleton_eq_empty_or_expand k with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; exact expand_nonTraining_isTrainingTrigger_empty k hnon

/-- CR 702.149a–b: Across ANY keyword array `ks` (containing Training alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `isTrainingTrigger` yields exactly
`Array.replicate (KeywordAbility.trainingCount ks) KeywordAbility.trainingTrigger` — proving an
exact multiplicity-preserving bijection with zero spurious training triggers from other
keywords. -/
theorem expandedKeywordTriggers_filter_isTrainingTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isTrainingTrigger =
      Array.replicate (KeywordAbility.trainingCount ks) KeywordAbility.trainingTrigger := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filter KeywordAbility.isTrainingTrigger =
        Array.replicate (KeywordAbility.trainingCount xs.toArray) KeywordAbility.trainingTrigger by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil =>
    change (expandedKeywordTriggers #[]).filter KeywordAbility.isTrainingTrigger = #[]
    rw [expandedKeywordTriggers_empty]
    rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_shared, trainingCount_append]
    have hfApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filter KeywordAbility.isTrainingTrigger =
          u.filter KeywordAbility.isTrainingTrigger ++
            v.filter KeywordAbility.isTrainingTrigger := fun u v => by
      apply Array.ext'
      simp
    rw [hfApp, ih]
    by_cases htr : k = Keyword.training
    · subst htr
      have h1 : expandedKeywordTriggers #[Keyword.training] = #[KeywordAbility.trainingTrigger] := rfl
      have hc1 : KeywordAbility.trainingCount #[Keyword.training] = 1 := rfl
      rw [h1, hc1]
      apply Array.ext'
      rw [Array.toList_append, Array.toList_filter, Array.toList_replicate, Array.toList_replicate,
        Nat.add_comm 1, List.replicate_succ]
      change List.filter KeywordAbility.isTrainingTrigger [KeywordAbility.trainingTrigger] ++ _ = _
      rw [List.filter_cons, KeywordAbility.isTrainingTrigger_trainingTrigger]
      rfl
    · have h0 := expandedKeywordTriggers_singleton_filter_nonTraining_empty k htr
      have hc0 : KeywordAbility.trainingCount #[k] = 0 := by
        apply (KeywordAbility.trainingCount_eq_zero_iff _).mpr
        apply Bool.eq_false_iff.mpr
        intro hhas
        have hmem := (KeywordAbility.hasTraining_iff_mem #[k]).mp hhas
        simp at hmem
        exact htr hmem.symm
      rw [h0, hc0, Nat.zero_add, Array.empty_append]

/-- CR 702.149a: If `Keyword.training ∈ ks`, then
`KeywordAbility.trainingTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_training_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.training ∈ ks) :
    KeywordAbility.trainingTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.trainingCount ks :=
    (KeywordAbility.trainingCount_pos_iff ks).mpr ((KeywordAbility.hasTraining_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.trainingTrigger ∈
      Array.replicate (KeywordAbility.trainingCount ks) KeywordAbility.trainingTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isTrainingTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

/-- CR 613.1f / 702.149a: Resolving dynamic protection placeholders neither adds nor removes
training. -/
theorem resolveProtectionKeywords_hasTraining (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasTraining (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasTraining ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .training) src ks isLki

/-- CR 613.1f / 702.149b: Resolving dynamic protection placeholders preserves exact
`trainingCount`. -/
theorem resolveProtectionKeywords_trainingCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.trainingCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.trainingCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .training) src ks isLki

/-- CR 113.7a / 702.149a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
training presence. -/
theorem baseKeywordsWithCounters_lki_hasTraining (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasTraining (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasTraining o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .training) g o hlki

/-- CR 113.7a / 702.149b: `baseKeywordsWithCounters` on an LKI snapshot preserves its exact
`trainingCount`. -/
theorem baseKeywordsWithCounters_lki_trainingCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.trainingCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.trainingCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_trainingCount o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.149a: A face-down masked non-LKI permanent has no base training
(printed training is hidden face down, and no keyword counter grants training). -/
theorem baseKeywordsWithCounters_faceDown_hasTraining_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasTraining (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .training)
    CounterKind.grantedKeyword?_ne_training g o hlki hfd

/-- CR 708.2a / 122.1b / 702.149b: A face-down masked non-LKI permanent has base
`trainingCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_trainingCount_zero (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.trainingCount (g.baseKeywordsWithCounters o) = 0 :=
  (KeywordAbility.trainingCount_eq_zero_iff _).mpr
    (baseKeywordsWithCounters_faceDown_hasTraining_false g o hlki hfd)

/-- CR 613.1a,c / 122.1b / 702.149a: On a face-up non-LKI object, `baseKeywordsWithCounters` has
training if and only if its Layer-1 `baseCard` has training. -/
theorem baseKeywordsWithCounters_faceUp_hasTraining (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasTraining (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasTraining (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .training)
    CounterKind.grantedKeyword?_ne_training g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.149b: On a face-up non-LKI object, `baseKeywordsWithCounters` has
the exact `trainingCount` of its Layer-1 `baseCard`. -/
theorem baseKeywordsWithCounters_faceUp_trainingCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.trainingCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.trainingCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.trainingCount_merge, resolveProtectionKeywords_trainingCount,
    keywordCounterAbilities_trainingCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.trainingCount_applyTextChanges]

/-- CR 113.7a / 702.149a: `Game.hasTraining` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasTraining_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasTraining o = KeywordAbility.hasTraining o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .training) g o hlki

/-- CR 113.7a / 702.149a: `Game.hasTraining` on `lkiEventObjectAsGameObject eo` recovers
`KeywordAbility.hasTraining eo.keywords`. -/
theorem hasTraining_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasTraining (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasTraining eo.keywords := by
  rw [hasTraining_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasTraining (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasTraining kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasTraining
      rw [KeywordAbility.hasSimple_push]
      change (KeywordAbility.hasSimple kws (.mechanic .training) || false) =
        KeywordAbility.hasSimple kws (.mechanic .training)
      exact Bool.or_false _
  have hch : KeywordAbility.hasTraining
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords) =
      KeywordAbility.hasTraining eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasTraining_iff]
      have hnc : KeywordAbility.hasTraining #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasTraining
        rw [KeywordAbility.hasSimple_eq_any_list]
        rfl
      simp [hnc]
  change KeywordAbility.hasTraining (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasTraining eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 708.2a / 305.7 / 702.149a: `mkLayer6InitState` masks all base training when face down or
stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_hasTraining (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasTraining
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .training) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 708.2a / 305.7 / 702.149b: `mkLayer6InitState` yields `trainingCount = 0` when face down
or stripped by CR 305.7. -/
theorem mkLayer6InitState_masked_trainingCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.trainingCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
  (KeywordAbility.trainingCount_eq_zero_iff _).mpr
    (mkLayer6InitState_masked_hasTraining mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 613.1a,c,f / 702.149a: `mkLayer6InitState` on a face-up unstripped object preserves base
training presence whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_hasTraining (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasTraining
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasTraining bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .training) mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.149b: `mkLayer6InitState` on a face-up unstripped object preserves the
exact printed `trainingCount` (including multiple printed training instances) whenever keywords
are tracked. -/
theorem mkLayer6InitState_faceUp_trainingCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.trainingCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.trainingCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_trainingCount]
  split
  · rfl
  · exact KeywordAbility.trainingCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / 702.149a: `"loses all abilities"` (`AbilityRemoval.all`) removes all training. -/
theorem applyLayer6Removal_all_hasTraining (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasTraining (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .training) trackKw isOnBf st

/-- CR 613.1f / 702.149b: `"loses all abilities"` reduces `trainingCount` to `0`. -/
theorem applyLayer6Removal_all_trainingCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.trainingCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 :=
  (KeywordAbility.trainingCount_eq_zero_iff _).mpr
    (applyLayer6Removal_all_hasTraining trackKw isOnBf st)

/-- CR 613.1f / 702.149a: `"loses indestructible"` leaves training presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasTraining (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasTraining (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasTraining st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .training) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.149b: `"loses indestructible"` preserves exact `trainingCount`. -/
theorem applyLayer6Removal_loseIndestructible_trainingCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.trainingCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.trainingCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_trainingCount_eq]
    rfl
  · rfl

/-- CR 613.1f / 702.149a: `"loses [keywords]"` removes training whenever `Keyword.training ∈ ks`. -/
theorem applyLayer6Removal_loseTraining_hasTraining (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.training ∈ ks) :
    KeywordAbility.hasTraining (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .training) isOnBf ks st hmem

/-- CR 613.1f / 702.149b: `"loses [keywords]"` zeroes `trainingCount` (removing every training
instance) whenever `Keyword.training ∈ ks`. -/
theorem applyLayer6Removal_loseTraining_trainingCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.training ∈ ks) :
    KeywordAbility.trainingCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 :=
  (KeywordAbility.trainingCount_eq_zero_iff _).mpr
    (applyLayer6Removal_loseTraining_hasTraining isOnBf ks st hmem)

/-- CR 613.1f / 702.149a: `"loses [keywords]"` leaves training presence untouched whenever
`Keyword.training ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_training (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.training ∉ ks) :
    KeywordAbility.hasTraining (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasTraining st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .training) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.149b: `"loses [keywords]"` preserves exact `trainingCount` whenever
`Keyword.training ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_trainingCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.training ∉ ks) :
    KeywordAbility.trainingCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.trainingCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_trainingCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [Bool.not_eq_true', ← Array.any_toList] at hfalse
      have hex : ∃ r ∈ ks.toList,
          (match r, Keyword.training with
           | .hexproof none, .hexproof _ => true
           | .ward c1, .ward c2 => c1.items.isEmpty || c1 == c2
           | .outlast c1, .outlast c2 => c1.items.isEmpty || c1 == c2
           | .blitz c1, .blitz c2 => c1.items.isEmpty || c1 == c2
           | .reinforce n1? c1, .reinforce n2? c2 =>
             (n1?.isNone && c1.items.isEmpty) || (n1? == n2? && (c1.items.isEmpty || c1 == c2))
           | .transfigure c1, .transfigure c2 => c1.items.isEmpty || c1 == c2
           | .transmute c1, .transmute c2 => c1.items.isEmpty || c1 == c2
           | .scavenge c1, .scavenge c2 => c1.items.isEmpty || c1 == c2
           | .entwine c1, .entwine c2 => c1.items.isEmpty || c1 == c2
           | .freerunning c1, .freerunning c2 => c1.items.isEmpty || c1 == c2
           | a, b => a == b) = true := by
        cases h : ks.toList.any _ with
        | false => exact absurd h hfalse
        | true => exact List.any_eq_true.mp h
      rcases hex with ⟨r, hr, hmatch⟩
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk' =>
        have hsk : sk' = .mechanic .training :=
          (simpleKeyword_beq_iff sk' (.mechanic .training)).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? => cases q? <;> exact Bool.noConfusion hmatch
      | ward _ | outlast _ | blitz _ | reinforce _ _ | transfigure _ | transmute _ | scavenge _
      | entwine _ | freerunning _ =>
        exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.149b: Layer-6 ability removals never increase `trainingCount`. -/
theorem applyLayer6Removal_trainingCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.trainingCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.trainingCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .training) trackKw isOnBf rem st

/-- CR 613.1f / 702.149a: Any Layer-6 entry whose `addKw` contains training grants training to
the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasTraining_of_addTraining (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasTraining e.addKw = true) :
    KeywordAbility.hasTraining (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .training) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.149b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` adds `e.addKw`'s `trainingCount` cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_trainingCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.trainingCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.trainingCount cur.kw + KeywordAbility.trainingCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.trainingCount_merge cur.kw e.addKw

/-- CR 101.2 / 613.1f / 702.149b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases `trainingCount`. -/
theorem finalizeLayer6State_trainingCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.trainingCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.trainingCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .training) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 101.2 / 613.1f / 702.149a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Training instance in `fin.kw` as a `trainingTrigger` in the finalized `triggers`
array (while stripping any training forbidden by `cantHaveKeywords`). -/
theorem finalizeLayer6State_full_training_triggers (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    Keyword.training ∈ fin.kw → KeywordAbility.trainingTrigger ∈ fin.triggers := by
  intro fin hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.trainingTrigger ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_training_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl hkw)))

/-- CR 702.149a–b / 613.1f: In `.full` mode, the number of `trainingTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.trainingCount fin.kw` (one separate
`trainingTrigger` per finalized Training instance). -/
theorem finalizeLayer6State_full_trainingTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.trainingCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isTrainingTrigger).size := by
  intro fin
  change KeywordAbility.trainingCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isTrainingTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isTrainingTrigger).size =
        (u.filter KeywordAbility.isTrainingTrigger).size +
          (v.filter KeywordAbility.isTrainingTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isTrainingTrigger =
        u.filter KeywordAbility.isTrainingTrigger ++
          v.filter KeywordAbility.isTrainingTrigger := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isTrainingTrigger, Array.size_replicate]
  omega

/-- CR 613.1f / 702.149a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasTraining`. -/
theorem evalLayer6Fast_hasTraining_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasTraining (g.evalLayer6Fast o).kw =
      KeywordAbility.hasTraining (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasTraining (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.149b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.trainingCount` over `.kw`. -/
theorem evalLayer6Fast_trainingCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.trainingCount (g.evalLayer6Fast o).kw =
      KeywordAbility.trainingCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.trainingCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.149a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Training triggers). -/
theorem triggeredAbilities_eq_evalLayer6_training (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.149a: `Game.snapshot g o` records the exact Layer-6 training presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasTraining_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasTraining (g.snapshot o).keywords =
      KeywordAbility.hasTraining (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.149a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on training presence. -/
theorem snapshot_hasTraining_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasTraining (g.snapshot o).keywords =
      KeywordAbility.hasTraining (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasTraining_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.149b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on keyword-array `trainingCount`. -/
theorem snapshot_trainingCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.trainingCount (g.snapshot o).keywords =
      KeywordAbility.trainingCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_trainingCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.149a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_training (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 702.149a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its Layer-6 training presence. -/
theorem hasTraining_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.hasTraining (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.hasTraining (g.evalLayer6 o).kw := by
  rw [hasTraining_lkiEventObjectAsGameObject, snapshot_hasTraining_eq_evalLayer6]

end Game
end Mtg.Engine
