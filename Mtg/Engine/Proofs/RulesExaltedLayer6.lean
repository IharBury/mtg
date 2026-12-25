import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.83 Exalted AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesExaltedLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.83 (Exalted)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.83a** (AST, `SimpleKeyword.exalted` canonical Oracle name `"exalted"` and parsing across
  lowercase/title/uppercase forms, `KeywordTag` matching and `hasTag` equivalence with
  `KeywordAbility.hasExalted`, exact `KeywordAbility.expand Keyword.exalted` producing the sole
  `"Whenever a creature you control attacks alone, that creature gets +1/+1 until end of turn."`
  triggered ability `exaltedTrigger` with zero static/activated/special-action/additional-cost/
  alternative-cost/spell-instruction expansions, `usesLookBack = false` per CR 603.10,
  `isAttackTrigger = true` per CR 508.3a / 603.2d, `activeZones = #[.battlefield]` per CR 113.6,
  `interveningIf? = none` per CR 603.4, `effect.targets = .none` per CR 115.10a,
  `grouping = .perOccurrence` per CR 603.2c, `limit = .unlimited`, `isManaAbility = false` per
  CR 605.1b, `isManaSpentCastScry = false`, Layer-3 text-change invariance across
  `Keyword.exalted`, `hasExalted`, and `exaltedCount` (plus empty text-change invariance on
  `exaltedTrigger`) per CR 612.2 / 613.1c, and `EventObject` / `staticLkiHasKeyword` /
  `viewHasKeywordWith` LKI consistency)
- **CR 113.2c / 702.83a** (cumulative multiplicity of multiple exalted instances:
  `isCumulative = true`, `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.exalted`
  instance additively rather than deduplicating, `KeywordAbility.exaltedCount` exact additivity
  across `add`, `merge`, `mergeAll`, and `Array.replicate`, `KeywordAbility.expandAll` emitting one
  `exaltedTrigger` per `Keyword.exalted` instance, and exact `expandedKeywordTriggers` bijection
  with `KeywordAbility.exaltedCount` across arbitrary keyword arrays)
- **CR 122.1b / 113.2c / 613.1f** (cumulative exalted keyword counters: `CounterKind.exalted`
  canonical name, `CounterKind.all` and `CounterKind.keywordCounters` membership, unique
  `grantedKeyword?` characterization, exact cumulative multiplicity
  `exaltedCount (keywordCounterAbilities o) = o.status.counterCount .exalted` and
  `hasExalted ↔ 0 < counterCount .exalted`, `evalLayer6SelfPending` emitting
  `Array.replicate cnt Keyword.exalted` when `cnt > 0` and no `.counter .exalted` entry when
  `cnt = 0`, and `applyLayer6Entry_exaltedCounter_adds` adding `cnt` cumulative instances in
  Layer 6) and **CR 613.7c** (`.counter .exalted` counter timestamp source on
  `evalLayer6SelfPending_exalted_counter_mem` and timestamp resolution in
  `resolveL6Ts_counter_exalted`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 122.1b / 305.7 / 613.1a,c,f / 702.83a / 708.2a**
  (CR 113.6 battlefield-only zone filter in `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters` across LKI snapshots, face-down permanents retaining CR 122.1b exalted
  counters while masking printed exalted per CR 708.2a, and face-up objects summing printed exalted
  plus exalted counters, `mkLayer6InitState` face-down/stripped masking and face-up multiplicity
  preservation, `applyLayer6Removal` across `.all`, `.loseIndestructible`, and selective
  `.loseKeywords`, `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2
  `cantHaveKeywords` suppression and `.full`-mode trigger preservation, `evalLayer6Fast` vs.
  `evalLayer6` agreement on keywords, exalted count, and triggered abilities, and
  `Game.snapshot` / `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesExalted`, which adds CR 702.83a–b trigger-pattern matching
(`BatchEventMask` for `hasAttack`, `patternCouldMatchMask`, `evalTriggerPred`, `matchCombatPattern`,
and `matchAtomicPattern` on `.attacks (.all #[.hasType .creature, .controlledBy .you]) .any true`),
attacks-alone declaration test (CR 506.5 / 702.83b across sole vs. empty vs. multi-creature
declarations, independent of any other creatures already attacking per CR 508.4, arbitrary attack
targets per CR 506.3, controller-only filtering per CR 109.5 / 702.83a, creature-only attacker
filtering, noncreature exalted source support, entering-attacking exclusion per CR 508.3a, and
non-`attackersDeclared` exclusion per CR 506.4 / 509.1g–h / 509.3c), unconditional firing without
an intervening-if clause (`triggerConditionHolds`, CR 603.4 / 608.2a), CR 603.2d trigger doubling
(`extraTriggerCopies`), CR 800.4d departed-controller suppression (`enqueueWaitingTriggers`),
battlefield phased-out exclusion and combat reducers (`applyCombatEvent`, CR 110.1 / 506.4 /
508.1m / 508.4 / 702.26b), trigger resolution (`execInstallEffect`, `pumpPermanent`, CR 113.7a /
400.7 / 506.4 / 603.4 / 608.2a / 611.2a,c / 700.7 / 702.26b), CR 611.2c lock-in invariance, Layer
7c–7d `+1/+1` and P/T
switch ordering (`pumpOf`, `snapshotPT`, CR 113.2c / 613.4c–d), and CR 514.2 cleanup expiry.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- The CR 702.83a attacker predicate `"a creature you control"`. -/
def exaltedAttackerPred : ObjectPred :=
  .all #[.hasType .creature, .controlledBy .you]

/-- The CR 702.83a–b trigger pattern `"Whenever a creature you control attacks alone"`. -/
def exaltedPattern : TriggerPattern :=
  .attacks exaltedAttackerPred .any true

/-- The CR 702.83a resolution body `"that creature gets +1/+1 until end of turn"`. -/
def exaltedBody : Instruction :=
  Instruction.pumpFixed .triggerSubject 1 1

/-- The CR 702.83a triggered ability expanded from `Exalted`:
`"Whenever a creature you control attacks alone, that creature gets +1/+1 until end of turn."` -/
def exaltedTrigger : TriggeredAbility :=
  { word := .whenever
    pattern := exaltedPattern
    effect := { body := exaltedBody } }

/-- Number of `Exalted` instances in `ks` (CR 113.2c / 702.83a cumulative multiplicity). -/
def exaltedCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countSimple ks .exalted

/-- Recognizer matching exclusively `KeywordAbility.exaltedTrigger` (used to establish an exact
bijection between `Keyword.exalted` instances and expanded exalted triggers across arbitrary
keyword arrays). -/
def isExaltedTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word with
  | .whenever =>
    match tr.pattern with
    | .attacks (.all #[.hasType .creature, .controlledBy .you]) .any true 1 none false none false =>
      match tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
          tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
          tr.effect.body with
      | .perOccurrence, none, [.battlefield], .unlimited, [], [],
        .installEffect (.applyContinuous .untilEndOfTurn .triggerSubject
          (.modifyPT (.const 1) (.const 1))) => true
      | _, _, _, _, _, _, _ => false
    | _ => false
  | _ => false

theorem isExaltedTrigger_exaltedTrigger :
    isExaltedTrigger exaltedTrigger = true := rfl

end KeywordAbility

namespace Game

/-- Number of `Exalted` instances currently on `o` in Layer 6 keywords
(CR 113.2c / 702.83a). -/
def exaltedCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.exaltedCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.exalted` -/

private theorem list_countSimple_exalted_filter_eq (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) (init : Nat) :
    (xs.filter p).foldl (fun n k => if k == Keyword.exalted then n + 1 else n) init =
      if p Keyword.exalted then
        xs.foldl (fun n k => if k == Keyword.exalted then n + 1 else n) init
      else init := by
  induction xs generalizing init with
  | nil =>
    cases p Keyword.exalted <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | true =>
      by_cases hk : k = Keyword.exalted
      · subst hk
        have hbeq : (Keyword.exalted == Keyword.exalted) = true :=
          (keyword_beq_simple_iff Keyword.exalted .exalted).mpr rfl
        simp only [List.foldl_cons, hp, hbeq, ↓reduceIte]
        have h := ih (init + 1)
        simpa [hp] using h
      · have hbeq : (k == Keyword.exalted) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k .exalted).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | false =>
      by_cases hk : k = Keyword.exalted
      · subst hk
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h := ih init
        simpa [hp] using h
      · have hbeq : (k == Keyword.exalted) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k .exalted).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init

private theorem array_filter_exaltedCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.exaltedCount (ks.filter p) =
      if p Keyword.exalted then KeywordAbility.exaltedCount ks else 0 := by
  unfold KeywordAbility.exaltedCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_filter, ← Array.foldl_toList]
  exact list_countSimple_exalted_filter_eq p ks.toList 0

private theorem foldl_exaltedCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.exalted then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.exalted then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.exalted) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

private theorem exaltedCount_append (a b : Array KeywordAbility) :
    KeywordAbility.exaltedCount (a ++ b) =
      KeywordAbility.exaltedCount a + KeywordAbility.exaltedCount b := by
  unfold KeywordAbility.exaltedCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append, ← Array.foldl_toList,
    ← Array.foldl_toList]
  exact foldl_exaltedCount_add_init b.toList _

private theorem counterBag_count_eq_zero_of_isEmpty_ex {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

/-! ### 1. CR 702.83a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer-3 Invariance -/

namespace SimpleKeyword

/-- CR 702.83a: Canonical Oracle text name of `SimpleKeyword.exalted`. -/
theorem exalted_oracleName : SimpleKeyword.exalted.oracleName = "exalted" := rfl

/-- CR 702.83a: `SimpleKeyword.exalted` belongs to `SimpleKeyword.all`. -/
theorem exalted_mem_all : SimpleKeyword.exalted ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all .exalted

/-- CR 702.83a: `SimpleKeyword.ofName?` parses `"exalted"` to `some .exalted`. -/
theorem exalted_ofName? : SimpleKeyword.ofName? "exalted" = some .exalted := by
  unfold SimpleKeyword.ofName?
  have htr : "exalted".trimAscii.copy = "exalted" :=
    trimAscii_copy_eq_self_of_no_ws "exalted" (by decide)
  have hlow : "exalted".map Char.toLower = "exalted" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.83a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Exalted"` to
`some .exalted`. -/
theorem exalted_ofName?_title : SimpleKeyword.ofName? "Exalted" = some .exalted := by
  unfold SimpleKeyword.ofName?
  have htr : "Exalted".trimAscii.copy = "Exalted" :=
    trimAscii_copy_eq_self_of_no_ws "Exalted" (by decide)
  have hlow : "Exalted".map Char.toLower = "exalted" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 113.2c / 702.83a: Multiple instances of exalted on the same permanent each trigger
separately (`SimpleKeyword.isCumulative = true`). -/
theorem exalted_isCumulative : SimpleKeyword.exalted.isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.83a: Layer-3 text-changing effects leave `Keyword.exalted`
unchanged. -/
theorem applyTextChanges_exalted (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.exalted = Keyword.exalted :=
  applyTextChanges_simple .exalted tcs

/-- CR 612.2 / 613.1c / 702.83a: Empty Layer-3 text-change list leaves `exaltedTrigger`
unchanged. -/
theorem applyTextChanges_empty_exaltedTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.exaltedTrigger =
      KeywordAbility.exaltedTrigger := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 113.2c / 702.83a: `Keyword.exalted` is cumulative (`isCumulative = true`). -/
theorem exalted_isCumulative : Keyword.exalted.isCumulative = true := rfl

/-- CR 702.83a: `KeywordAbility.ofSimpleName?` parses lowercase `"exalted"` to
`some Keyword.exalted`. -/
theorem ofSimpleName?_exalted :
    KeywordAbility.ofSimpleName? "exalted" = some Keyword.exalted := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "exalted".trimAscii.copy = "exalted" :=
    trimAscii_copy_eq_self_of_no_ws "exalted" (by decide)
  have hlow : "exalted".map Char.toLower = "exalted" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.exalted_ofName?]
  rfl

/-- CR 702.83a: `KeywordAbility.ofSimpleName?` parses title-case `"Exalted"` to
`some Keyword.exalted`. -/
theorem ofSimpleName?_exalted_title :
    KeywordAbility.ofSimpleName? "Exalted" = some Keyword.exalted := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Exalted".trimAscii.copy = "Exalted" :=
    trimAscii_copy_eq_self_of_no_ws "Exalted" (by decide)
  have hlow : "Exalted".map Char.toLower = "exalted" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.exalted_ofName?]
  rfl

/-- CR 702.83a: `KeywordAbility.ofSimpleName?` parses uppercase `"EXALTED"` to
`some Keyword.exalted`. -/
theorem ofSimpleName?_exalted_upper :
    KeywordAbility.ofSimpleName? "EXALTED" = some Keyword.exalted := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "EXALTED".trimAscii.copy = "EXALTED" :=
    trimAscii_copy_eq_self_of_no_ws "EXALTED" (by decide)
  have hlow : "EXALTED".map Char.toLower = "exalted" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.exalted_ofName?]
  rfl

/-- CR 702.83a: `Keyword.exalted` matches the simple keyword tag `.simple sk` if and only if
`sk = .exalted`. -/
theorem matchesTag_exalted_simple_iff (sk : SimpleKeyword) :
    Keyword.exalted.matchesTag (.simple sk) = true ↔ sk = .exalted :=
  matchesTag_simple_simple_iff .exalted sk

/-- CR 702.83a: `Keyword.exalted` never matches any parameterized keyword tag. -/
theorem matchesTag_exalted_param (pt : ParamKeywordTag) :
    Keyword.exalted.matchesTag (.param pt) = false :=
  matchesTag_simple_param .exalted (by decide) pt

/-- CR 702.83a: A `KeywordAbility` matches `KeywordTag.simple .exalted` if and only if it is
`Keyword.exalted`. -/
theorem matchesTag_eq_simple_exalted_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple .exalted) = true ↔ kw = Keyword.exalted := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.exalted) = true ↔ KeywordAbility.simple sk = Keyword.exalted
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.83a: `KeywordAbility.hasTag ks (.simple .exalted)` agrees identically with
`KeywordAbility.hasExalted ks`. -/
theorem hasTag_exalted_eq_hasExalted (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple .exalted) = KeywordAbility.hasExalted ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag KeywordAbility.hasExalted
  rw [← Array.any_toList, List.any_eq_true, hasSimple_iff_mem]
  constructor
  · rintro ⟨k, hk, hm⟩
    rw [(matchesTag_eq_simple_exalted_iff k).mp hm] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨Keyword.exalted, Array.mem_toList_iff.mpr hmem,
      (matchesTag_eq_simple_exalted_iff Keyword.exalted).mpr rfl⟩

/-- CR 702.83a: `KeywordAbility.expand Keyword.exalted` expands purely to the sole
`"Whenever a creature you control attacks alone, that creature gets +1/+1 until end of turn."`
triggered ability `exaltedTrigger`, with zero static, activated, special-action, additional-cost,
alternative-cost, or spell-instruction components. -/
theorem expand_exalted :
    KeywordAbility.expand Keyword.exalted =
      { triggeredAbilities := #[KeywordAbility.exaltedTrigger] } := rfl

/-- CR 702.83a: Component projection of `KeywordAbility.expand Keyword.exalted`. -/
theorem expand_exalted_components :
    (KeywordAbility.expand Keyword.exalted).triggeredAbilities = #[KeywordAbility.exaltedTrigger] ∧
    (KeywordAbility.expand Keyword.exalted).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.exalted).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.exalted).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.exalted).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.exalted).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.exalted).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.83a–b / 113.6 / 115.10a / 508.3a / 603.2c–d / 603.4 / 603.10 / 605.1b: Exact structural
fields of `KeywordAbility.exaltedTrigger` — `.whenever`,
`.attacks (.all #[.hasType .creature, .controlledBy .you]) .any true`, non-look-back, attack
trigger (`isAttackTrigger = true`), `.perOccurrence` grouping, no intervening-if, battlefield-only
`activeZones`, `.unlimited` per-turn limit, not a mana ability, not a mana-spent-cast scry trigger,
untargeted (`TargetSpec.none`), and resolving `Instruction.pumpFixed .triggerSubject 1 1`. -/
theorem exaltedTrigger_fields :
    exaltedTrigger.word = .whenever ∧
    exaltedTrigger.pattern = exaltedPattern ∧
    exaltedTrigger.pattern.usesLookBack = false ∧
    exaltedTrigger.pattern.isAttackTrigger = true ∧
    exaltedTrigger.grouping = .perOccurrence ∧
    exaltedTrigger.interveningIf? = none ∧
    exaltedTrigger.activeZones = #[.battlefield] ∧
    exaltedTrigger.limit = .unlimited ∧
    exaltedTrigger.isManaAbility = false ∧
    exaltedTrigger.isManaSpentCastScry = false ∧
    exaltedTrigger.effect.targets = .none ∧
    exaltedTrigger.effect.body = exaltedBody := by
  have hmana : exaltedTrigger.isManaAbility = false := by
    simp [exaltedTrigger, exaltedPattern, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.83a: Layer-3 text-changing effects neither add nor remove exalted from
any keyword array. -/
theorem hasExalted_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasExalted (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasExalted ks :=
  hasSimple_applyTextChanges .exalted tcs ks

/-- CR 612.2 / 613.1c / 113.2c / 702.83a: Layer-3 text-changing effects preserve the exact number
of exalted instances in any keyword array. -/
theorem exaltedCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.exaltedCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.exaltedCount ks :=
  countSimple_applyTextChanges .exalted tcs ks

/-! ### 2. CR 113.2c / 702.83a — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.exaltedCount ks` is definitionally `KeywordAbility.countSimple ks .exalted`. -/
theorem exaltedCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.exaltedCount ks = KeywordAbility.countSimple ks .exalted := rfl

/-- `KeywordAbility.hasExalted ks = true` if and only if `Keyword.exalted ∈ ks`. -/
theorem hasExalted_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasExalted ks = true ↔ Keyword.exalted ∈ ks :=
  hasSimple_iff_mem .exalted ks

/-- `0 < KeywordAbility.exaltedCount ks` if and only if `KeywordAbility.hasExalted ks = true`. -/
theorem exaltedCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.exaltedCount ks ↔ KeywordAbility.hasExalted ks = true :=
  countSimple_pos_iff .exalted ks

/-- `KeywordAbility.exaltedCount ks = 0` if and only if `KeywordAbility.hasExalted ks = false`. -/
theorem exaltedCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.exaltedCount ks = 0 ↔ KeywordAbility.hasExalted ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasExalted ks with
    | false => rfl
    | true =>
      have hpos := (exaltedCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple .exalted

/-- CR 113.2c / 702.83a: Adding `Keyword.exalted` always appends a new instance (never
deduplicating). -/
theorem add_exalted (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.exalted = ks.push Keyword.exalted := rfl

/-- CR 113.2c / 702.83a: Adding `Keyword.exalted` increments `exaltedCount` by exactly `1`, even
when `ks` already contains one or more exalted instances. -/
theorem exaltedCount_add_exalted (ks : Array KeywordAbility) :
    KeywordAbility.exaltedCount (KeywordAbility.add ks Keyword.exalted) =
      KeywordAbility.exaltedCount ks + 1 := by
  rw [add_exalted, exaltedCount_eq_countSimple, countSimple_push]
  rfl

/-- CR 113.2c / 702.83a: `KeywordAbility.add ks k` increases `exaltedCount` by `1` when
`k = Keyword.exalted` and leaves `exaltedCount` unchanged for every other keyword `k`. -/
theorem exaltedCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.exaltedCount (KeywordAbility.add ks k) =
      KeywordAbility.exaltedCount ks + (if k == Keyword.exalted then 1 else 0) := by
  by_cases hk : k = Keyword.exalted
  · subst hk
    rw [exaltedCount_add_exalted]
    rfl
  · have hbeq : (k == KeywordAbility.simple .exalted) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k .exalted).mp h)
    have hbeq' : (k == Keyword.exalted) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · rw [exaltedCount_eq_countSimple, countSimple_push, hbeq]
      rfl
    · rfl

/-- CR 113.2c / 702.83a: Merging two exalted arrays retains both instances rather than
deduplicating. -/
theorem merge_exalted_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.exalted] #[Keyword.exalted] =
      #[Keyword.exalted, Keyword.exalted] := rfl

/-- CR 113.2c / 702.83a: `KeywordAbility.merge` sums `exaltedCount` additively across both
arrays. -/
theorem exaltedCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.exaltedCount (KeywordAbility.merge a b) =
      KeywordAbility.exaltedCount a + KeywordAbility.exaltedCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.exaltedCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.exaltedCount acc +
          xs.foldl (fun n k => if k == Keyword.exalted then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), exaltedCount_add]
      rw [foldl_exaltedCount_add_init rest (if k == Keyword.exalted then 1 else 0)]
      cases (k == Keyword.exalted) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.exaltedCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.83a: `KeywordAbility.merge a b` has exalted if and only if `a` or `b` has exalted. -/
theorem merge_hasExalted_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasExalted (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasExalted a = true ∨ KeywordAbility.hasExalted b = true :=
  merge_hasSimple_iff .exalted a b

/-- CR 113.2c / 702.83a: `KeywordAbility.mergeAll` sums `exaltedCount` additively across all
arrays. -/
theorem exaltedCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.exaltedCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.exaltedCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.exaltedCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.exaltedCount ks)
          (KeywordAbility.exaltedCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), exaltedCount_merge]
  exact h kss.toList #[]

/-- CR 702.83a: `KeywordAbility.mergeAll kss` has exalted if and only if at least one member array
has exalted. -/
theorem mergeAll_hasExalted_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasExalted (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasExalted ks = true :=
  mergeAll_hasSimple_iff .exalted kss

/-- CR 113.2c / 702.83a: `Array.replicate k Keyword.exalted` has exact `exaltedCount = k`. -/
theorem exaltedCount_replicate (k : Nat) :
    KeywordAbility.exaltedCount (Array.replicate k Keyword.exalted) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.exalted =
        (Array.replicate n Keyword.exalted).push Keyword.exalted := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, exaltedCount_eq_countSimple, countSimple_push]
    change KeywordAbility.exaltedCount (Array.replicate n Keyword.exalted) + 1 = n + 1
    rw [ih]

/-- CR 113.2c / 702.83a: `KeywordAbility.expandAll` on `k` exalted instances produces exactly `k`
independent copies of `exaltedTrigger` and zero non-trigger components. -/
theorem expandAll_exalted_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.exalted) =
      { triggeredAbilities := Array.replicate k KeywordAbility.exaltedTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.exalted)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.exaltedTrigger } by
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
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.exalted) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.exaltedTrigger] } := by
      simp [ExpandedKeyword.merge, expand_exalted]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 113.7a / 702.83a: `EventObject.hasSimpleKeyword .exalted` agrees with
`KeywordAbility.hasExalted eo.keywords`. -/
theorem hasSimpleKeyword_exalted_eq_hasExalted (eo : EventObject) :
    eo.hasSimpleKeyword .exalted = KeywordAbility.hasExalted eo.keywords := rfl

/-- CR 113.7a / 702.83a: `EventObject.hasSimpleKeyword .exalted` holds if and only if
`Keyword.exalted ∈ eo.keywords`. -/
theorem hasSimpleKeyword_exalted_iff (eo : EventObject) :
    eo.hasSimpleKeyword .exalted = true ↔ Keyword.exalted ∈ eo.keywords :=
  KeywordAbility.hasExalted_iff_mem eo.keywords

end EventObject

namespace Game

/-- CR 113.7a / 702.83a: `staticLkiHasKeyword` for the exalted keyword tag checks
`KeywordAbility.hasExalted target.printed.keywords`. -/
theorem staticLkiHasKeyword_exalted (target : GameObject) :
    staticLkiHasKeyword target (.simple .exalted) =
      KeywordAbility.hasExalted target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_exalted_eq_hasExalted]
  cases KeywordAbility.hasExalted target.printed.keywords <;> rfl

end Game

namespace EvalExpr

/-- CR 113.7a / 702.83a: `viewHasKeywordWith` on an LKI `EventObject` checks
`KeywordAbility.hasExalted eo.keywords`. -/
theorem viewHasKeywordWith_lki_exalted (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple .exalted) =
      KeywordAbility.hasExalted eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_exalted_eq_hasExalted]
  cases KeywordAbility.hasExalted eo.keywords <;> rfl

/-- CR 113.7a / 702.83a: `viewHasKeywordWith` on a live LKI-snapshot `GameObject` checks
`KeywordAbility.hasExalted o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_exalted (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple .exalted) =
      KeywordAbility.hasExalted o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_exalted o

end EvalExpr

/-! ### 3. CR 122.1b / 113.2c / 613.1f — Cumulative Exalted Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: Canonical Oracle text name of `CounterKind.exalted`. -/
theorem exalted_oracleName : CounterKind.exalted.oracleName = "exalted" := rfl

/-- CR 122.1b: `CounterKind.exalted` belongs to `CounterKind.all`. -/
theorem exalted_mem_all : CounterKind.exalted ∈ CounterKind.all :=
  CounterKind.mem_all .exalted

/-- CR 122.1b: An exalted counter grants `Keyword.exalted`. -/
theorem grantedKeyword?_exalted :
    CounterKind.exalted.grantedKeyword? = some Keyword.exalted := rfl

/-- CR 122.1b: `CounterKind.exalted` is the unique `CounterKind` whose `grantedKeyword?` is
`some Keyword.exalted`. -/
theorem grantedKeyword?_eq_exalted_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.exalted ↔ k = .exalted :=
  CounterKind.grantedKeyword?_eq_some_iff_of k .exalted Keyword.exalted rfl rfl

/-- CR 122.1b: `(.exalted, Keyword.exalted)` belongs to `CounterKind.keywordCounters`. -/
theorem mem_keywordCounters_exalted :
    (CounterKind.exalted, Keyword.exalted) ∈ CounterKind.keywordCounters :=
  mem_keywordCounters_of_granted .exalted Keyword.exalted rfl

end CounterKind

namespace Game

private theorem exaltedCount_of_ne_array (kw : KeywordAbility) (hne : kw ≠ Keyword.exalted)
    (cnt : Nat) :
    KeywordAbility.exaltedCount (if kw.isCumulative then Array.replicate cnt kw else #[kw]) = 0 := by
  apply (KeywordAbility.exaltedCount_eq_zero_iff _).mpr
  apply Bool.eq_false_iff.mpr
  intro hhas
  rw [KeywordAbility.hasExalted_iff_mem] at hhas
  split at hhas
  · exact hne (Array.eq_of_mem_replicate hhas).symm
  · rw [← Array.mem_toList_iff] at hhas
    simp only [List.mem_singleton] at hhas
    exact hne hhas.symm

private theorem foldl_keywordCounters_exaltedCount (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.exalted ↔ p.1 = .exalted) :
    KeywordAbility.exaltedCount
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) =
      KeywordAbility.exaltedCount acc +
        (entries.filter (fun p => p.1 == .exalted)).length * o.status.counterCount .exalted := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.exalted ↔ q.1 = .exalted :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.exalted ↔ k = .exalted := huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.filter_cons]
    rw [ih _ hrest]
    by_cases hk : k = .exalted
    · subst hk
      have hkw : kw = Keyword.exalted := hp.mpr rfl
      subst hkw
      have hbeq : (CounterKind.exalted == CounterKind.exalted) = true := rfl
      simp only [hbeq, ↓reduceIte, List.length_cons]
      by_cases hcnt : o.status.counterCount .exalted > 0
      · simp only [hcnt, KeywordAbility.exalted_isCumulative, ↓reduceIte,
          KeywordAbility.exaltedCount_merge, KeywordAbility.exaltedCount_replicate]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · have hzero : o.status.counterCount .exalted = 0 := by omega
        simp only [hzero, Nat.mul_zero, Nat.add_zero]
        rfl
    · have hkw : kw ≠ Keyword.exalted := fun h => hk (hp.mp h)
      have hbeq : (k == CounterKind.exalted) = false := by
        cases k with
        | exalted => exact absurd rfl hk
        | _ => rfl
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hcnt : o.status.counterCount k > 0
      · simp only [hcnt, ↓reduceIte, KeywordAbility.exaltedCount_merge,
          exaltedCount_of_ne_array kw hkw (o.status.counterCount k), Nat.add_zero]
      · simp only [hcnt, ↓reduceIte]

/-- CR 122.1b / 113.2c / 702.83a: Keyword counters on `o` contribute exactly
`o.status.counterCount .exalted` cumulative instances of `Keyword.exalted` in
`keywordCounterAbilities o` (one instance per exalted counter). -/
theorem keywordCounterAbilities_exaltedCount (o : GameObject) :
    KeywordAbility.exaltedCount (keywordCounterAbilities o) = o.status.counterCount .exalted := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .exalted = 0 :=
      counterBag_count_eq_zero_of_isEmpty_ex hemp .exalted
    simp [KeywordAbility.exaltedCount, KeywordAbility.countSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList,
        p.2 = Keyword.exalted ↔ p.1 = .exalted := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        exact ⟨fun h => (CounterKind.grantedKeyword?_eq_exalted_iff k).mp (h ▸ hgk), fun h => by
          have := (CounterKind.grantedKeyword?_eq_exalted_iff k).mpr h
          rw [hgk] at this
          exact Option.some.inj this⟩
    rw [foldl_keywordCounters_exaltedCount o CounterKind.keywordCounters.toList #[] huniq]
    have hlen :
        (CounterKind.keywordCounters.toList.filter (fun p => p.1 == .exalted)).length = 1 := rfl
    rw [hlen, Nat.one_mul]
    simp [KeywordAbility.exaltedCount, KeywordAbility.countSimple]

/-- CR 122.1b / 702.83a: `keywordCounterAbilities o` contains exalted if and only if `o` has at
least one exalted counter (`0 < o.status.counterCount .exalted`). -/
theorem keywordCounterAbilities_hasExalted_iff (o : GameObject) :
    KeywordAbility.hasExalted (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .exalted := by
  rw [← KeywordAbility.exaltedCount_pos_iff, keywordCounterAbilities_exaltedCount]

private theorem foldl_selfPending_mem_mono (o : GameObject)
    (entries : List (CounterKind × KeywordAbility))
    (init : Array (L6TsSource × Layer6UnifiedEntry))
    (x : L6TsSource × Layer6UnifiedEntry) (hx : x ∈ init) :
    x ∈ entries.foldl (fun p (k, kw) =>
      let cnt := o.status.counterCount k
      if cnt > 0 then
        let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
        p.push (.counter k, {
          idx := p.size
          scope := .objects #[o.id]
          addKw := kwArr
        })
      else p) init := by
  induction entries generalizing init with
  | nil => exact hx
  | cons e rest ih =>
    rcases e with ⟨k, kw⟩
    simp only [List.foldl_cons]
    apply ih
    split
    · exact Array.mem_push.mpr (Or.inl hx)
    · exact hx

private theorem foldl_selfPending_exalted_mem (o : GameObject)
    (entries : List (CounterKind × KeywordAbility))
    (init : Array (L6TsSource × Layer6UnifiedEntry))
    (hmem : (CounterKind.exalted, Keyword.exalted) ∈ entries)
    (hpos : 0 < o.status.counterCount .exalted) :
    ∃ idx : Nat,
      (.counter .exalted,
        { idx := idx
          scope := .objects #[o.id]
          addKw := Array.replicate (o.status.counterCount .exalted) Keyword.exalted }) ∈
        entries.foldl (fun p (k, kw) =>
          let cnt := o.status.counterCount k
          if cnt > 0 then
            let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
            p.push (.counter k, {
              idx := p.size
              scope := .objects #[o.id]
              addKw := kwArr
            })
          else p) init := by
  induction entries generalizing init with
  | nil => cases hmem
  | cons e rest ih =>
    rcases e with ⟨k, kw⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      simp only [hpos, KeywordAbility.exalted_isCumulative, ↓reduceIte]
      exact ⟨init.size, foldl_selfPending_mem_mono o rest _ _ (Array.mem_push_self)⟩
    · exact ih _ htail

private theorem foldl_selfPending_no_exalted_counter (o : GameObject)
    (entries : List (CounterKind × KeywordAbility))
    (init : Array (L6TsSource × Layer6UnifiedEntry))
    (hzero : o.status.counterCount .exalted = 0)
    (hinit : ∀ e, (.counter .exalted, e) ∉ init) :
    ∀ e, (.counter .exalted, e) ∉
      entries.foldl (fun p (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          p.push (.counter k, {
            idx := p.size
            scope := .objects #[o.id]
            addKw := kwArr
          })
        else p) init := by
  induction entries generalizing init with
  | nil => exact hinit
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    simp only [List.foldl_cons]
    apply ih
    intro e hmem
    split at hmem
    · next hpos =>
      rcases Array.mem_push.mp hmem with hprev | hnew
      · exact hinit e hprev
      · injection hnew with hsrc _
        injection hsrc with hk
        subst hk
        omega
    · exact hinit e hmem

/-- CR 122.1b / 113.2c / 613.1f / 702.83a (with CR 613.7c timestamp source `.counter .exalted`):
Whenever `trackKw = true` and `o` has `cnt > 0` exalted counters, `evalLayer6SelfPending` emits a
Layer-6 entry with timestamp source `.counter .exalted` (CR 613.7c) granting
`Array.replicate cnt Keyword.exalted` (one cumulative instance per exalted counter per
CR 122.1b / 113.2c). -/
theorem evalLayer6SelfPending_exalted_counter_mem (g : Game) (o : GameObject)
    (isFull isKwMode isStackAb isMaskedOrStripped : Bool)
    (pending0 : Array (L6TsSource × Layer6UnifiedEntry))
    (hpos : 0 < o.status.counterCount .exalted) :
    ∃ idx : Nat,
      (.counter .exalted,
        { idx := idx
          scope := .objects #[o.id]
          addKw := Array.replicate (o.status.counterCount .exalted) Keyword.exalted }) ∈
        evalLayer6SelfPending g o isFull isKwMode true isStackAb isMaskedOrStripped pending0 := by
  have hne : o.status.counters.isEmpty = false := by
    cases hemp : o.status.counters.isEmpty with
    | false => rfl
    | true =>
      have hz : o.status.counterCount .exalted = 0 :=
        counterBag_count_eq_zero_of_isEmpty_ex hemp .exalted
      omega
  unfold evalLayer6SelfPending
  dsimp only
  simp only [hne, Bool.not_false, Bool.and_self, ↓reduceIte]
  rw [← Array.foldl_toList]
  have hmemL : (CounterKind.exalted, Keyword.exalted) ∈ CounterKind.keywordCounters.toList :=
    Array.mem_toList_iff.mpr CounterKind.mem_keywordCounters_exalted
  rcases foldl_selfPending_exalted_mem o CounterKind.keywordCounters.toList _ hmemL hpos with
    ⟨idx, hmem⟩
  refine ⟨idx, ?_⟩
  split
  · exact Array.mem_push.mpr (Or.inl hmem)
  · exact hmem

/-- CR 122.1b / 613.1f: When `o` has `0` exalted counters and `pending0` contains no
`.counter .exalted` entry, `evalLayer6SelfPending` emits no `.counter .exalted` Layer-6 entry. -/
theorem evalLayer6SelfPending_exalted_counter_none (g : Game) (o : GameObject)
    (isFull isKwMode trackKw isStackAb isMaskedOrStripped : Bool)
    (pending0 : Array (L6TsSource × Layer6UnifiedEntry))
    (hzero : o.status.counterCount .exalted = 0)
    (hinit : ∀ e, (.counter .exalted, e) ∉ pending0) :
    ∀ e, (.counter .exalted, e) ∉
      evalLayer6SelfPending g o isFull isKwMode trackKw isStackAb isMaskedOrStripped pending0 := by
  have hpush_ne : ∀ (src : L6TsSource) (en : Layer6UnifiedEntry)
      (arr : Array (L6TsSource × Layer6UnifiedEntry)),
      src ≠ .counter .exalted → (∀ e, (.counter .exalted, e) ∉ arr) →
      ∀ e, (.counter .exalted, e) ∉ arr.push (src, en) := by
    intro src en arr hne harr e hm
    rcases Array.mem_push.mp hm with h1 | h2
    · exact harr e h1
    · injection h2 with hs _
      exact hne hs.symm
  unfold evalLayer6SelfPending
  dsimp only
  suffices hbase : ∀ (arr : Array (L6TsSource × Layer6UnifiedEntry)),
      (∀ e, (.counter .exalted, e) ∉ arr) →
      ∀ e, (.counter .exalted, e) ∉
        (let pending :=
          if trackKw && !o.status.counters.isEmpty then
            CounterKind.keywordCounters.foldl (fun p (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                p.push (.counter k, {
                  idx := p.size
                  scope := .objects #[o.id]
                  addKw := kwArr
                })
              else p) arr
          else arr
        if o.isOnBattlefield && o.status.suspected then
          let cantBlockStatic : StaticAbility :=
            .ruleModifying none (.combat (.cantBlock .self none))
          pending.push (.suspected, {
            idx := pending.size
            scope := .objects #[o.id]
            addKw := if trackKw then #[Keyword.menace] else #[]
            addStaticsRaw := if !isKwMode then #[cantBlockStatic] else #[]
          })
        else pending) by
    apply hbase
    have hfdw : ∀ e, (.counter .exalted, e) ∉
        (if o.isOnBattlefield && isFaceDownMasked o && o.status.faceDownWard && trackKw then
          pending0.push (.base, {
            idx := pending0.size
            scope := .objects #[o.id]
            addKw := #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))]
          })
        else pending0) := by
      split
      · exact hpush_ne .base _ pending0 (by simp) hinit
      · exact hinit
    have hblitz : ∀ e, (.counter .exalted, e) ∉
        (let pending0 :=
          if o.isOnBattlefield && isFaceDownMasked o && o.status.faceDownWard && trackKw then
            pending0.push (.base, {
              idx := pending0.size
              scope := .objects #[o.id]
              addKw := #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))]
            })
          else pending0
        if o.isOnBattlefield && !isStackAb && !isMaskedOrStripped && castForBlitzFast g o.id then
          let blitzKw := if trackKw then #[Keyword.haste] else #[]
          let blitzTr := if isFull then #[KeywordAbility.blitzDiesDrawTrigger] else #[]
          if !blitzKw.isEmpty || !blitzTr.isEmpty then
            pending0.push (.base, {
              idx := pending0.size
              scope := .objects #[o.id]
              kwDepCheck? := some fun kws _ _ _ => kws.any fun | .blitz _ => true | _ => false
              addKw := blitzKw
              addTriggers := blitzTr
            })
          else pending0
        else pending0) := by
      dsimp only
      by_cases hcond : (o.isOnBattlefield && !isStackAb && !isMaskedOrStripped && castForBlitzFast g o.id) = true
      · simp only [hcond, ↓reduceIte]
        by_cases hneB :
            (!(if trackKw then #[Keyword.haste] else #[]).isEmpty ||
              !(if isFull then #[KeywordAbility.blitzDiesDrawTrigger] else #[]).isEmpty) = true
        · simp only [hneB, ↓reduceIte]
          exact hpush_ne .base _ _ (by simp) hfdw
        · simp only [hneB]
          exact hfdw
      · simp only [hcond]
        exact hfdw
    split
    · exact hpush_ne .base _ _ (by simp) hblitz
    · exact hblitz
  intro arr harr
  dsimp only
  have hcnt : ∀ e, (.counter .exalted, e) ∉
      (if trackKw && !o.status.counters.isEmpty then
        CounterKind.keywordCounters.foldl (fun p (k, kw) =>
          let cnt := o.status.counterCount k
          if cnt > 0 then
            let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
            p.push (.counter k, {
              idx := p.size
              scope := .objects #[o.id]
              addKw := kwArr
            })
          else p) arr
      else arr) := by
    split
    · rw [← Array.foldl_toList]
      exact foldl_selfPending_no_exalted_counter o CounterKind.keywordCounters.toList arr hzero harr
    · exact harr
  split
  · exact hpush_ne .suspected _ _ (by simp) hcnt
  · exact hcnt

/-- CR 122.1b / 613.7c: `resolveL6Ts` resolves the `.counter .exalted` timestamp source directly to
`g.counterTimestamp o.id .exalted`. -/
theorem resolveL6Ts_counter_exalted (g : Game) (o : GameObject) (oObjTs baseTs : Nat × Nat) :
    resolveL6Ts g o oObjTs baseTs (.counter .exalted) = g.counterTimestamp o.id .exalted := rfl

/-- CR 122.1b / 113.2c / 613.1f / 702.83a: Applying the CR 122.1b exalted-counter Layer-6 entry
(`rem = .none`, `addKw = Array.replicate cnt Keyword.exalted`) with `trackKw = true` adds `cnt`
cumulative instances of `Keyword.exalted` onto `cur.kw`. -/
theorem applyLayer6Entry_exaltedCounter_adds (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (idx cnt : Nat) (oid : ObjectId) :
    let e : Layer6UnifiedEntry :=
      { idx := idx, scope := .objects #[oid], addKw := Array.replicate cnt Keyword.exalted }
    KeywordAbility.exaltedCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.exaltedCount cur.kw + cnt := by
  have hkw : (applyLayer6Entry mode true isOnBf tsOf cur
      { idx := idx, scope := .objects #[oid], addKw := Array.replicate cnt Keyword.exalted }).kw =
      KeywordAbility.merge cur.kw (Array.replicate cnt Keyword.exalted) := by
    cases mode <;> rfl
  dsimp only
  rw [hkw, KeywordAbility.exaltedCount_merge, KeywordAbility.exaltedCount_replicate]

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 122.1b / 305.7 / 613.1a,c,f / 702.83a / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / 702.83a: Exalted functions exclusively on the battlefield (`zk == .battlefield`). -/
theorem keywordFunctionsInZone_exalted (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.exalted = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.83a: `expandedKeywordTriggers` expands a single `Exalted` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_exalted_singleton :
    expandedKeywordTriggers #[Keyword.exalted] =
      (KeywordAbility.expand Keyword.exalted).triggeredAbilities := rfl

/-- CR 113.2c / 702.83a: `expandedKeywordTriggers` preserves multiplicity for multiple `Exalted`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_exalted_pair :
    expandedKeywordTriggers #[Keyword.exalted, Keyword.exalted] =
      (KeywordAbility.expand Keyword.exalted).triggeredAbilities ++
        (KeywordAbility.expand Keyword.exalted).triggeredAbilities := rfl

/-- CR 113.2c / 702.83a: Pushing `Keyword.exalted` onto `ks` appends `exaltedTrigger` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_exalted (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.exalted) =
      (expandedKeywordTriggers ks).push KeywordAbility.exaltedTrigger := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_shared,
    expandedKeywordTriggers_exalted_singleton, KeywordAbility.expand_exalted]
  rfl

/-- CR 113.2c / 702.83a: `expandedKeywordTriggers` on `k` instances of `Keyword.exalted` produces
exactly `k` copies of `exaltedTrigger`. -/
theorem expandedKeywordTriggers_exalted_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.exalted) =
      Array.replicate k KeywordAbility.exaltedTrigger := by
  induction k with
  | zero => exact expandedKeywordTriggers_empty
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_exalted, ih, Array.replicate_succ]

private theorem isExaltedTrigger_imp_wheneverAttacks (tr : TriggeredAbility)
    (h : KeywordAbility.isExaltedTrigger tr = true) : isWheneverAttacksTrigger tr = true := by
  unfold KeywordAbility.isExaltedTrigger at h
  cases hw : tr.word with
  | whenever =>
    cases hp : tr.pattern with
    | attacks => simp [isWheneverAttacksTrigger, hw, hp]
    | _ => rw [hw, hp] at h; exact Bool.noConfusion h
  | _ => rw [hw] at h; exact Bool.noConfusion h

private theorem expandKwTrigStep_filter_nonExalted_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.exalted) :
    (expandKwTrigStep #[] k).filter KeywordAbility.isExaltedTrigger = #[] :=
  expandKwTrigStep_filter_empty_of_wheneverAttacks KeywordAbility.isExaltedTrigger
    isExaltedTrigger_imp_wheneverAttacks k
    (fun hk => absurd hk hnon)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- CR 113.2c / 702.83a: Across ANY keyword array `ks` (containing Exalted alongside arbitrary
other keywords), filtering `expandedKeywordTriggers ks` by `isExaltedTrigger` yields exactly
`Array.replicate (KeywordAbility.exaltedCount ks) KeywordAbility.exaltedTrigger` — proving an exact
multiplicity-preserving bijection with zero spurious exalted triggers from other keywords. -/
theorem expandedKeywordTriggers_filter_isExaltedTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isExaltedTrigger =
      Array.replicate (KeywordAbility.exaltedCount ks) KeywordAbility.exaltedTrigger :=
  expandedKeywordTriggers_filter_of_singleton .exalted
    KeywordAbility.exaltedTrigger KeywordAbility.isExaltedTrigger rfl
    KeywordAbility.isExaltedTrigger_exaltedTrigger expandKwTrigStep_filter_nonExalted_empty ks

/-- CR 702.83a: If `Keyword.exalted ∈ ks`, then
`KeywordAbility.exaltedTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_exalted_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.exalted ∈ ks) :
    KeywordAbility.exaltedTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.exaltedCount ks :=
    (KeywordAbility.exaltedCount_pos_iff ks).mpr ((KeywordAbility.hasExalted_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.exaltedTrigger ∈
      Array.replicate (KeywordAbility.exaltedCount ks) KeywordAbility.exaltedTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isExaltedTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

/-- CR 613.1f / 702.83a: Resolving dynamic protection placeholders neither adds nor removes
exalted. -/
theorem resolveProtectionKeywords_hasExalted (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasExalted (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasExalted ks :=
  resolveProtectionKeywords_hasSimple .exalted src ks isLki

/-- CR 113.2c / 613.1f / 702.83a: Resolving dynamic protection placeholders preserves exact
`exaltedCount`. -/
theorem resolveProtectionKeywords_exaltedCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.exaltedCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.exaltedCount ks :=
  resolveProtectionKeywords_countSimple .exalted src ks isLki

/-- CR 113.7a / 702.83a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
exalted presence. -/
theorem baseKeywordsWithCounters_lki_hasExalted (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasExalted (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasExalted o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .exalted g o hlki

/-- CR 113.2c / 113.7a / 702.83a: `baseKeywordsWithCounters` on an LKI snapshot preserves its exact
`exaltedCount`. -/
theorem baseKeywordsWithCounters_lki_exaltedCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.exaltedCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.exaltedCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_exaltedCount o o.printed.keywords false

/-- CR 708.2a / 122.1b / 113.2c / 702.83a: On a face-down masked non-LKI permanent, printed
exalted is hidden while CR 122.1b exalted counters remain, yielding exact base
`exaltedCount = o.status.counterCount .exalted`. -/
theorem baseKeywordsWithCounters_faceDown_exaltedCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.exaltedCount (g.baseKeywordsWithCounters o) = o.status.counterCount .exalted := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  exact keywordCounterAbilities_exaltedCount o

/-- CR 708.2a / 122.1b / 702.83a: A face-down masked non-LKI permanent has base exalted if and
only if it has at least one exalted counter (`0 < o.status.counterCount .exalted`). -/
theorem baseKeywordsWithCounters_faceDown_hasExalted_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasExalted (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .exalted := by
  rw [← KeywordAbility.exaltedCount_pos_iff,
    baseKeywordsWithCounters_faceDown_exaltedCount g o hlki hfd]

/-- CR 613.1a,c / 122.1b / 113.2c / 702.83a: On a face-up non-LKI object,
`baseKeywordsWithCounters` sums the Layer-1 `baseCard`'s printed `exaltedCount` with
`o.status.counterCount .exalted`. -/
theorem baseKeywordsWithCounters_faceUp_exaltedCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.exaltedCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.exaltedCount (g.baseCard o).keywords + o.status.counterCount .exalted := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.exaltedCount_merge, resolveProtectionKeywords_exaltedCount,
    keywordCounterAbilities_exaltedCount]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.exaltedCount_applyTextChanges]

/-- CR 613.1a,c / 122.1b / 702.83a: On a face-up non-LKI object, `baseKeywordsWithCounters` has
exalted if and only if its Layer-1 `baseCard` has exalted or it has at least one exalted
counter. -/
theorem baseKeywordsWithCounters_faceUp_hasExalted_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasExalted (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasExalted (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .exalted := by
  rw [← KeywordAbility.exaltedCount_pos_iff,
    baseKeywordsWithCounters_faceUp_exaltedCount g o hlki hfd,
    ← KeywordAbility.exaltedCount_pos_iff]
  omega

/-- CR 113.7a / 702.83a: `Game.hasExalted` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasExalted_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasExalted o = KeywordAbility.hasExalted o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .exalted g o hlki

/-- CR 113.2c / 113.7a / 702.83a: `Game.exaltedCount` on an LKI snapshot reads
`o.printed.keywords`. -/
theorem exaltedCount_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.exaltedCount o = KeywordAbility.exaltedCount o.printed.keywords := by
  unfold Game.exaltedCount currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_exaltedCount o o.printed.keywords false

/-- CR 113.7a / 702.83a: `Game.hasExalted` on `lkiEventObjectAsGameObject eo` recovers
`KeywordAbility.hasExalted eo.keywords`. -/
theorem hasExalted_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasExalted (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasExalted eo.keywords := by
  rw [hasExalted_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasExalted (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasExalted kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasExalted
      rw [KeywordAbility.hasSimple_push]
      change (KeywordAbility.hasSimple kws .exalted || false) =
        KeywordAbility.hasSimple kws .exalted
      exact Bool.or_false _
  have hch : KeywordAbility.hasExalted
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords) =
      KeywordAbility.hasExalted eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasExalted_iff]
      have hnc : KeywordAbility.hasExalted #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasExalted
        rw [KeywordAbility.hasSimple_eq_any_list]
        rfl
      simp [hnc]
  change KeywordAbility.hasExalted (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasExalted eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 708.2a / 305.7 / 702.83a: `mkLayer6InitState` masks all base printed exalted when face down
or stripped by a Layer-4 basic-land-type change (before CR 122.1b keyword counters and Layer-6
entries are applied). -/
theorem mkLayer6InitState_masked_hasExalted (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasExalted
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .exalted mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 708.2a / 305.7 / 113.2c / 702.83a: `mkLayer6InitState` yields `exaltedCount = 0` when face
down or stripped by CR 305.7. -/
theorem mkLayer6InitState_masked_exaltedCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.exaltedCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
  (KeywordAbility.exaltedCount_eq_zero_iff _).mpr
    (mkLayer6InitState_masked_hasExalted mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 613.1a,c,f / 702.83a: `mkLayer6InitState` on a face-up unstripped object preserves base
exalted presence whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_hasExalted (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasExalted
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasExalted bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple .exalted mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 113.2c / 702.83a: `mkLayer6InitState` on a face-up unstripped object preserves
the exact printed `exaltedCount` (including multiple printed exalted instances) whenever keywords
are tracked. -/
theorem mkLayer6InitState_faceUp_exaltedCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.exaltedCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.exaltedCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_exaltedCount]
  split
  · rfl
  · exact KeywordAbility.exaltedCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / 702.83a: `"loses all abilities"` (`AbilityRemoval.all`) removes all exalted. -/
theorem applyLayer6Removal_all_hasExalted (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasExalted (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .exalted trackKw isOnBf st

/-- CR 613.1f / 113.2c / 702.83a: `"loses all abilities"` reduces `exaltedCount` to `0`. -/
theorem applyLayer6Removal_all_exaltedCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.exaltedCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 :=
  (KeywordAbility.exaltedCount_eq_zero_iff _).mpr
    (applyLayer6Removal_all_hasExalted trackKw isOnBf st)

/-- CR 613.1f / 702.83a: `"loses indestructible"` leaves exalted presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasExalted (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasExalted (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasExalted st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .exalted (by decide) trackKw isOnBf st

/-- CR 613.1f / 113.2c / 702.83a: `"loses indestructible"` preserves exact `exaltedCount`. -/
theorem applyLayer6Removal_loseIndestructible_exaltedCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.exaltedCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.exaltedCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_exaltedCount_eq]
    rfl
  · rfl

/-- CR 613.1f / 702.83a: `"loses [keywords]"` removes exalted whenever `Keyword.exalted ∈ ks`. -/
theorem applyLayer6Removal_loseExalted_hasExalted (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.exalted ∈ ks) :
    KeywordAbility.hasExalted (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .exalted isOnBf ks st hmem

/-- CR 613.1f / 113.2c / 702.83a: `"loses [keywords]"` zeroes `exaltedCount` (removing every
exalted instance) whenever `Keyword.exalted ∈ ks`. -/
theorem applyLayer6Removal_loseExalted_exaltedCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.exalted ∈ ks) :
    KeywordAbility.exaltedCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 :=
  (KeywordAbility.exaltedCount_eq_zero_iff _).mpr
    (applyLayer6Removal_loseExalted_hasExalted isOnBf ks st hmem)

/-- CR 613.1f / 702.83a: `"loses [keywords]"` leaves exalted presence untouched whenever
`Keyword.exalted ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_exalted (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.exalted ∉ ks) :
    KeywordAbility.hasExalted (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasExalted st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .exalted trackKw isOnBf ks st hnot

/-- CR 613.1f / 113.2c / 702.83a: `"loses [keywords]"` preserves exact `exaltedCount` whenever
`Keyword.exalted ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_exaltedCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.exalted ∉ ks) :
    KeywordAbility.exaltedCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.exaltedCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_exaltedCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [Bool.not_eq_true', ← Array.any_toList] at hfalse
      have hex : ∃ r ∈ ks.toList,
          (match r, Keyword.exalted with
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
        have hsk : sk' = .exalted := (simpleKeyword_beq_iff sk' .exalted).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? => cases q? <;> exact Bool.noConfusion hmatch
      | protection pq => cases pq <;> exact Bool.noConfusion hmatch
      | ward _ | disguise _ | outlast _ | blitz _ | reinforce _ _ | transfigure _ | transmute _ | scavenge _
      | entwine _ | freerunning _ | surge _ | offspring _ | prowl _ | emerge _ _ =>
        exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 113.2c / 702.83a: Layer-6 ability removals never increase `exaltedCount`. -/
theorem applyLayer6Removal_exaltedCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.exaltedCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.exaltedCount st.kw :=
  applyLayer6Removal_countSimple_le .exalted trackKw isOnBf rem st

/-- CR 613.1f / 702.83a: Any Layer-6 entry whose `addKw` contains exalted grants exalted to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasExalted_of_addExalted (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasExalted e.addKw = true) :
    KeywordAbility.hasExalted (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .exalted mode isOnBf tsOf cur e hadd

/-- CR 113.2c / 613.1f / 702.83a: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` adds `e.addKw`'s `exaltedCount` cumulatively onto `cur.kw` (covering both
continuous grants and CR 122.1b exalted-counter entries). -/
theorem applyLayer6Entry_exaltedCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.exaltedCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.exaltedCount cur.kw + KeywordAbility.exaltedCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.exaltedCount_merge cur.kw e.addKw

/-- CR 101.2 / 113.2c / 613.1f / 702.83a: `finalizeLayer6State` (including CR 101.2
`cantHaveKeywords` filtering on the battlefield) never increases `exaltedCount`. -/
theorem finalizeLayer6State_exaltedCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.exaltedCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.exaltedCount st.kw :=
  finalizeLayer6State_countSimple_le .exalted g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 101.2 / 113.2c / 613.1f / 702.83a: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Exalted instance in `fin.kw` as an `exaltedTrigger` in the finalized `triggers` array
(while stripping any exalted forbidden by `cantHaveKeywords`). -/
theorem finalizeLayer6State_full_exalted_triggers (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    Keyword.exalted ∈ fin.kw → KeywordAbility.exaltedTrigger ∈ fin.triggers := by
  intro fin hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.exaltedTrigger ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_exalted_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hkw))))

/-- CR 113.2c / 613.1f / 702.83a: In `.full` mode, the number of `exaltedTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.exaltedCount fin.kw` (one separate
`exaltedTrigger` per finalized Exalted instance). -/
theorem finalizeLayer6State_full_exaltedTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.exaltedCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isExaltedTrigger).size := by
  intro fin
  change KeywordAbility.exaltedCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isExaltedTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isExaltedTrigger).size =
        (u.filter KeywordAbility.isExaltedTrigger).size +
          (v.filter KeywordAbility.isExaltedTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isExaltedTrigger =
        u.filter KeywordAbility.isExaltedTrigger ++
          v.filter KeywordAbility.isExaltedTrigger := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isExaltedTrigger, Array.size_replicate]
  omega

/-- CR 613.1f / 702.83a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasExalted`. -/
theorem evalLayer6Fast_hasExalted_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasExalted (g.evalLayer6Fast o).kw =
      KeywordAbility.hasExalted (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasExalted (g.evalLayer6Fast_kw o)

/-- CR 113.2c / 613.1f / 702.83a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.exaltedCount` over `.kw`. -/
theorem evalLayer6Fast_exaltedCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.exaltedCount (g.evalLayer6Fast o).kw =
      KeywordAbility.exaltedCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.exaltedCount (g.evalLayer6Fast_kw o)

/-- CR 113.2c / 613.1f / 702.83a: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Exalted triggers). -/
theorem triggeredAbilities_eq_evalLayer6_exalted (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.83a: `Game.snapshot g o` records the exact Layer-6 exalted presence of
`o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasExalted_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasExalted (g.snapshot o).keywords =
      KeywordAbility.hasExalted (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.83a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on exalted presence. -/
theorem snapshot_hasExalted_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasExalted (g.snapshot o).keywords =
      KeywordAbility.hasExalted (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasExalted_eq_evalLayer6 g o

/-- CR 113.2c / 113.7a / 613.1f / 702.83a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on keyword-array `exaltedCount`. -/
theorem snapshot_exaltedCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.exaltedCount (g.snapshot o).keywords =
      KeywordAbility.exaltedCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_exaltedCount_eq_evalLayer6 g o

/-- CR 113.2c / 113.7a / 613.1f / 702.83a: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_exalted (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 702.83a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its Layer-6 exalted presence. -/
theorem hasExalted_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.hasExalted (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.hasExalted (g.evalLayer6 o).kw := by
  rw [hasExalted_lkiEventObjectAsGameObject, snapshot_hasExalted_eq_evalLayer6]

end Game
end Mtg.Engine
