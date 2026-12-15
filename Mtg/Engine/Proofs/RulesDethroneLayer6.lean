import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.105 Dethrone AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesDethroneLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.105 (Dethrone)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.105a** (AST, `MechanicKeyword.dethrone` / `SimpleKeyword.mechanic .dethrone` canonical
  Oracle name `"dethrone"` and parsing across lowercase/title/uppercase forms, `KeywordTag`
  matching and `hasTag` equivalence with `KeywordAbility.hasDethrone`, exact
  `KeywordAbility.expand Keyword.dethrone` producing the sole `"Whenever this creature attacks the
  player with the most life or tied for most life, put a +1/+1 counter on this creature."`
  triggered ability `dethroneTrigger` with zero static/activated/special-action/additional-cost/
  alternative-cost/spell-instruction expansions, `usesLookBack = false` per CR 603.10,
  `isAttackTrigger = true` per CR 508.3a / 603.2d, `activeZones = #[.battlefield]` per CR 113.6,
  `interveningIf? = none` per CR 603.4, `effect.targets = .none` per CR 115.10a,
  `grouping = .perOccurrence` per CR 603.2c, `limit = .unlimited`, `isManaAbility = false` per
  CR 605.1b, `isManaSpentCastScry = false`, Layer-3 text-change invariance across
  `Keyword.dethrone`, `hasDethrone`, and `dethroneCount` (plus empty text-change invariance on
  `dethroneTrigger`) per CR 612.2 / 613.1c, and `EventObject` / `staticLkiHasKeyword` /
  `viewHasKeywordWith` LKI consistency)
- **CR 702.105b** (cumulative multiplicity of multiple dethrone instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.dethrone` instance additively
  rather than deduplicating, `KeywordAbility.dethroneCount` exact additivity across `add`, `merge`,
  `mergeAll`, and `Array.replicate`, `KeywordAbility.expandAll` emitting one `dethroneTrigger` per
  `Keyword.dethrone` instance, and exact `expandedKeywordTriggers` bijection with
  `KeywordAbility.dethroneCount` across arbitrary keyword arrays)
- **CR 122.1b** (absence of dethrone keyword counters: `CounterKind.grantedKeyword?_ne_dethrone`,
  `keywordCounterAbilities_hasDethrone_false`, and `keywordCounterAbilities_dethroneCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.105a–b / 702.178b / 708.2a**
  (CR 702.178b battlefield-only zone filter in `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down/stripped masking and
  face-up multiplicity preservation, `applyLayer6Removal` across `.all`, `.loseIndestructible`, and
  selective `.loseKeywords`, `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2
  `cantHaveKeywords` suppression and `.full`-mode trigger preservation, `evalLayer6Fast` vs.
  `evalLayer6` agreement on keywords, dethrone count, and triggered abilities, and
  `Game.snapshot` / `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesDethrone`, which adds CR 702.105a–b trigger-pattern matching
(`BatchEventMask`, `patternCouldMatchMask`, `PlayerPred.mostLife` and `matchTriggerPlayerFilter`
exact characterizations across strict-most-life, ties, signed negative life totals, departed-player
exclusion per CR 800.4a / 104.3a, and Two-Headed Giant shared life per CR 810.9a,
`matchCombatPattern`, `matchAtomicPattern`, `evalTriggerPred` on `.sameAs .this`), Declare
Attackers firing exclusively when attacking a player with the most life or tied for most life
(CR 508.1m / 508.3a) while excluding strictly-behind players, planeswalker and battle attack
targets (CR 310.9b / 508.3a), entering-attacking (`becameAttacking`, CR 508.3a), and
non-`attackersDeclared` combat events (CR 506.4 / 509.1g–h / 509.3c), unconditional firing without
an intervening-if clause (`triggerConditionHolds`, CR 603.4), CR 603.2d trigger doubling
(`extraTriggerCopies`, honoring attack-trigger doublers, event-agnostic permanent doublers, and
active `.extraTrigger` effects while excluding non-attack event doublers), CR 800.4d
departed-controller suppression (`enqueueWaitingTriggers`), Declare Attackers & combat reducers
(`applyCombatEvent`) and phased-out battlefield exclusion (CR 110.1 / 702.26b), trigger-resolution
counter placement (`execPermanent`, `execCounterOpStep`, `addPlusOnePlusOneTo`, `putCountersCore`,
`cantHaveCountersPutOn` CR 101.2 prevention, CR 616.1 counter replacement scaling and interactive
pause, and departed/phased-out source no-op per CR 400.7 / 702.26b), permanent counter reducers
(`applyPermanentCounterEvent`, additive multi-instance accumulation per CR 702.105b, non-target
object invariance, and persistence across CR 514.2 cleanup), Layer 7c `+1/+1` counter P/T
evaluation & Layer 7d P/T-switch ordering (CR 613.4c–d), and CR 704.5q `+1/+1` / `-1 / -1` counter
annihilation SBA semantics.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- The CR 702.105a player filter `"the player with the most life or tied for most life"`. -/
def dethronePlayerFilter : PlayerFilter :=
  { relation := .anyPlayer, pred := .mostLife }

/-- The CR 702.105a trigger pattern `"Whenever this creature attacks the player with the most life
or tied for most life"`. -/
def dethronePattern : TriggerPattern :=
  .attacks (.sameAs .this) (.player dethronePlayerFilter)

/-- The CR 702.105a resolution body `"put a +1/+1 counter on this creature"`. -/
def dethroneBody : Instruction :=
  .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this)

/-- The CR 702.105a triggered ability expanded from `Dethrone`:
`"Whenever this creature attacks the player with the most life or tied for most life, put a +1/+1 counter on this creature."` -/
def dethroneTrigger : TriggeredAbility :=
  { word := .whenever
    pattern := dethronePattern
    effect := { body := dethroneBody } }

/-- Number of `Dethrone` instances in `ks` (CR 702.105b cumulative multiplicity). -/
def dethroneCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countSimple ks (.mechanic .dethrone)

/-- Recognizer matching exclusively `KeywordAbility.dethroneTrigger` (used to establish an exact
bijection between `Keyword.dethrone` instances and expanded dethrone triggers across arbitrary
keyword arrays). -/
def isDethroneTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever,
    .attacks (.sameAs .this) (.player { relation := .anyPlayer, pred := .mostLife }) false 1 none false none,
    .perOccurrence, none, [.battlefield], .unlimited, [], [],
    .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) => true
  | _, _, _, _, _, _, _, _, _ => false

theorem isDethroneTrigger_dethroneTrigger :
    isDethroneTrigger dethroneTrigger = true := rfl

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Dethrone` keyword ability in Layer 6 (CR 702.105a). -/
def hasDethrone (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .dethrone)

/-- Number of `Dethrone` instances currently on `o` in Layer 6 keywords (CR 702.105b). -/
def dethroneCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.dethroneCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.dethrone` -/

private theorem list_countSimple_dethrone_filter_eq (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) (init : Nat) :
    (xs.filter p).foldl (fun n k => if k == Keyword.dethrone then n + 1 else n) init =
      if p Keyword.dethrone then
        xs.foldl (fun n k => if k == Keyword.dethrone then n + 1 else n) init
      else init := by
  induction xs generalizing init with
  | nil =>
    cases p Keyword.dethrone <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | true =>
      by_cases hk : k = Keyword.dethrone
      · subst hk
        have hbeq : (Keyword.dethrone == Keyword.dethrone) = true :=
          (keyword_beq_simple_iff Keyword.dethrone (.mechanic .dethrone)).mpr rfl
        simp only [List.foldl_cons, hp, hbeq, ↓reduceIte]
        have h := ih (init + 1)
        simpa [hp] using h
      · have hbeq : (k == Keyword.dethrone) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .dethrone)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | false =>
      by_cases hk : k = Keyword.dethrone
      · subst hk
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h := ih init
        simpa [hp] using h
      · have hbeq : (k == Keyword.dethrone) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .dethrone)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init

private theorem array_filter_dethroneCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.dethroneCount (ks.filter p) =
      if p Keyword.dethrone then KeywordAbility.dethroneCount ks else 0 := by
  unfold KeywordAbility.dethroneCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_filter, ← Array.foldl_toList]
  exact list_countSimple_dethrone_filter_eq p ks.toList 0

private theorem foldl_dethroneCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.dethrone then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.dethrone then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.dethrone) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

private theorem dethroneCount_append (a b : Array KeywordAbility) :
    KeywordAbility.dethroneCount (a ++ b) =
      KeywordAbility.dethroneCount a + KeywordAbility.dethroneCount b := by
  unfold KeywordAbility.dethroneCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append, ← Array.foldl_toList,
    ← Array.foldl_toList]
  exact foldl_dethroneCount_add_init b.toList _

/-! ### 1. CR 702.105a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer-3 Invariance -/

namespace MechanicKeyword

/-- CR 702.105a: Canonical Oracle text name of `MechanicKeyword.dethrone`. -/
theorem dethrone_oracleName : MechanicKeyword.dethrone.oracleName = "dethrone" := rfl

/-- CR 702.105a: `MechanicKeyword.dethrone` belongs to `MechanicKeyword.all`. -/
theorem dethrone_mem_all : MechanicKeyword.dethrone ∈ MechanicKeyword.all := by
  simp [MechanicKeyword.all]

/-- CR 702.105a: `MechanicKeyword.ofName?` parses `"dethrone"` to `some .dethrone`. -/
theorem dethrone_ofName? : MechanicKeyword.ofName? "dethrone" = some .dethrone := rfl

/-- CR 702.105b: Multiple instances of dethrone on the same creature trigger separately
(`MechanicKeyword.isCumulative = true`). -/
theorem dethrone_isCumulative : MechanicKeyword.dethrone.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.105a: Canonical Oracle text name of `SimpleKeyword.mechanic .dethrone`. -/
theorem dethrone_oracleName :
    (SimpleKeyword.mechanic .dethrone).oracleName = "dethrone" := rfl

/-- CR 702.105a: `SimpleKeyword.mechanic .dethrone` belongs to `SimpleKeyword.all`. -/
theorem dethrone_mem_all : SimpleKeyword.mechanic .dethrone ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all, MechanicKeyword.all]

/-- CR 702.105a: `SimpleKeyword.ofName?` parses `"dethrone"` to `some (.mechanic .dethrone)`. -/
theorem dethrone_ofName? :
    SimpleKeyword.ofName? "dethrone" = some (.mechanic .dethrone) := by
  unfold SimpleKeyword.ofName?
  have htr : "dethrone".trimAscii.copy = "dethrone" :=
    trimAscii_copy_eq_self_of_no_ws "dethrone" (by decide)
  have hlow : "dethrone".map Char.toLower = "dethrone" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.105a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Dethrone"` to
`some (.mechanic .dethrone)`. -/
theorem dethrone_ofName?_title :
    SimpleKeyword.ofName? "Dethrone" = some (.mechanic .dethrone) := by
  unfold SimpleKeyword.ofName?
  have htr : "Dethrone".trimAscii.copy = "Dethrone" :=
    trimAscii_copy_eq_self_of_no_ws "Dethrone" (by decide)
  have hlow : "Dethrone".map Char.toLower = "dethrone" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.105b: Multiple instances of dethrone on the same creature trigger separately
(`SimpleKeyword.isCumulative = true`). -/
theorem dethrone_isCumulative : (SimpleKeyword.mechanic .dethrone).isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.105a: Layer-3 text-changing effects leave `Keyword.dethrone`
unchanged. -/
theorem applyTextChanges_dethrone (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.dethrone = Keyword.dethrone :=
  applyTextChanges_simple (.mechanic .dethrone) tcs

/-- CR 612.2 / 613.1c / 702.105a: Empty Layer-3 text-change list leaves `dethroneTrigger`
unchanged. -/
theorem applyTextChanges_empty_dethroneTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.dethroneTrigger =
      KeywordAbility.dethroneTrigger := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.105b: `Keyword.dethrone` is cumulative (`isCumulative = true`). -/
theorem dethrone_isCumulative : Keyword.dethrone.isCumulative = true := rfl

/-- CR 702.105a: `KeywordAbility.ofSimpleName?` parses lowercase `"dethrone"` to
`some Keyword.dethrone`. -/
theorem ofSimpleName?_dethrone :
    KeywordAbility.ofSimpleName? "dethrone" = some Keyword.dethrone := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "dethrone".trimAscii.copy = "dethrone" :=
    trimAscii_copy_eq_self_of_no_ws "dethrone" (by decide)
  have hlow : "dethrone".map Char.toLower = "dethrone" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.dethrone_ofName?]
  rfl

/-- CR 702.105a: `KeywordAbility.ofSimpleName?` parses title-case `"Dethrone"` to
`some Keyword.dethrone`. -/
theorem ofSimpleName?_dethrone_title :
    KeywordAbility.ofSimpleName? "Dethrone" = some Keyword.dethrone := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Dethrone".trimAscii.copy = "Dethrone" :=
    trimAscii_copy_eq_self_of_no_ws "Dethrone" (by decide)
  have hlow : "Dethrone".map Char.toLower = "dethrone" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.dethrone_ofName?]
  rfl

/-- CR 702.105a: `KeywordAbility.ofSimpleName?` parses uppercase `"DETHRONE"` to
`some Keyword.dethrone`. -/
theorem ofSimpleName?_dethrone_upper :
    KeywordAbility.ofSimpleName? "DETHRONE" = some Keyword.dethrone := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "DETHRONE".trimAscii.copy = "DETHRONE" :=
    trimAscii_copy_eq_self_of_no_ws "DETHRONE" (by decide)
  have hlow : "DETHRONE".map Char.toLower = "dethrone" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.dethrone_ofName?]
  rfl

/-- CR 702.105a: `Keyword.dethrone` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .dethrone`. -/
theorem matchesTag_dethrone_simple_iff (sk : SimpleKeyword) :
    Keyword.dethrone.matchesTag (.simple sk) = true ↔ sk = .mechanic .dethrone :=
  matchesTag_simple_simple_iff (.mechanic .dethrone) sk

/-- CR 702.105a: `Keyword.dethrone` never matches any parameterized keyword tag. -/
theorem matchesTag_dethrone_param (pt : ParamKeywordTag) :
    Keyword.dethrone.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .dethrone) (by decide) pt

/-- CR 702.105a: A `KeywordAbility` matches `KeywordTag.simple (.mechanic .dethrone)` if and only if
it is `Keyword.dethrone`. -/
theorem matchesTag_eq_simple_dethrone_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .dethrone)) = true ↔ kw = Keyword.dethrone := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .dethrone) = true ↔
      KeywordAbility.simple sk = Keyword.dethrone
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.105a: `KeywordAbility.hasTag ks (.simple (.mechanic .dethrone))` agrees identically with
`KeywordAbility.hasDethrone ks`. -/
theorem hasTag_dethrone_eq_hasDethrone (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .dethrone)) =
      KeywordAbility.hasDethrone ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag KeywordAbility.hasDethrone
  rw [← Array.any_toList, List.any_eq_true, hasSimple_iff_mem]
  constructor
  · rintro ⟨k, hk, hm⟩
    rw [(matchesTag_eq_simple_dethrone_iff k).mp hm] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨Keyword.dethrone, Array.mem_toList_iff.mpr hmem,
      (matchesTag_eq_simple_dethrone_iff Keyword.dethrone).mpr rfl⟩

/-- CR 702.105a: `KeywordAbility.expand Keyword.dethrone` expands purely to the sole
`"Whenever this creature attacks the player with the most life or tied for most life, put a +1/+1 counter on this creature."`
triggered ability `dethroneTrigger`, with zero static, activated, special-action, additional-cost,
alternative-cost, or spell-instruction components. -/
theorem expand_dethrone :
    KeywordAbility.expand Keyword.dethrone =
      { triggeredAbilities := #[KeywordAbility.dethroneTrigger] } := rfl

/-- CR 702.105a: Component projection of `KeywordAbility.expand Keyword.dethrone`. -/
theorem expand_dethrone_components :
    (KeywordAbility.expand Keyword.dethrone).triggeredAbilities = #[KeywordAbility.dethroneTrigger] ∧
    (KeywordAbility.expand Keyword.dethrone).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.dethrone).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.dethrone).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.dethrone).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.dethrone).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.dethrone).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.105a / 113.6 / 115.10a / 508.3a / 603.2c–d / 603.4 / 603.10 / 605.1b: Exact structural
fields of `KeywordAbility.dethroneTrigger` — `.whenever`,
`.attacks (.sameAs .this) (.player { relation := .anyPlayer, pred := .mostLife })`,
non-look-back, attack trigger (`isAttackTrigger = true`), `.perOccurrence` grouping, no
intervening-if, battlefield-only `activeZones`, `.unlimited` per-turn limit, not a mana ability,
not a mana-spent-cast scry trigger, untargeted (`TargetSpec.none`), and putting a `+1/+1` counter
on `.this`. -/
theorem dethroneTrigger_fields :
    dethroneTrigger.word = .whenever ∧
    dethroneTrigger.pattern = dethronePattern ∧
    dethroneTrigger.pattern.usesLookBack = false ∧
    dethroneTrigger.pattern.isAttackTrigger = true ∧
    dethroneTrigger.grouping = .perOccurrence ∧
    dethroneTrigger.interveningIf? = none ∧
    dethroneTrigger.activeZones = #[.battlefield] ∧
    dethroneTrigger.limit = .unlimited ∧
    dethroneTrigger.isManaAbility = false ∧
    dethroneTrigger.isManaSpentCastScry = false ∧
    dethroneTrigger.effect.targets = .none ∧
    dethroneTrigger.effect.body = dethroneBody := by
  have hmana : dethroneTrigger.isManaAbility = false := by
    simp [dethroneTrigger, dethronePattern, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.105a: Layer-3 text-changing effects neither add nor remove dethrone
from any keyword array. -/
theorem hasDethrone_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasDethrone (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasDethrone ks :=
  hasSimple_applyTextChanges (.mechanic .dethrone) tcs ks

/-- CR 612.2 / 613.1c / 702.105a–b: Layer-3 text-changing effects preserve the exact number of
dethrone instances in any keyword array. -/
theorem dethroneCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.dethroneCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.dethroneCount ks :=
  countSimple_applyTextChanges (.mechanic .dethrone) tcs ks

/-! ### 2. CR 702.105b — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.dethroneCount ks` is definitionally
`KeywordAbility.countSimple ks (.mechanic .dethrone)`. -/
theorem dethroneCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.dethroneCount ks = KeywordAbility.countSimple ks (.mechanic .dethrone) := rfl

/-- `KeywordAbility.hasDethrone ks = true` if and only if `Keyword.dethrone ∈ ks`. -/
theorem hasDethrone_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasDethrone ks = true ↔ Keyword.dethrone ∈ ks :=
  hasSimple_iff_mem (.mechanic .dethrone) ks

/-- `0 < KeywordAbility.dethroneCount ks` if and only if `KeywordAbility.hasDethrone ks = true`. -/
theorem dethroneCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.dethroneCount ks ↔ KeywordAbility.hasDethrone ks = true :=
  countSimple_pos_iff (.mechanic .dethrone) ks

/-- `KeywordAbility.dethroneCount ks = 0` if and only if `KeywordAbility.hasDethrone ks = false`. -/
theorem dethroneCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.dethroneCount ks = 0 ↔ KeywordAbility.hasDethrone ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasDethrone ks with
    | false => rfl
    | true =>
      have hpos := (dethroneCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple (.mechanic .dethrone)

/-- CR 702.105b: Adding `Keyword.dethrone` always appends a new instance (never deduplicating). -/
theorem add_dethrone (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.dethrone = ks.push Keyword.dethrone := rfl

/-- CR 702.105b: Adding `Keyword.dethrone` increments `dethroneCount` by exactly `1`, even when
`ks` already contains one or more dethrone instances. -/
theorem dethroneCount_add_dethrone (ks : Array KeywordAbility) :
    KeywordAbility.dethroneCount (KeywordAbility.add ks Keyword.dethrone) =
      KeywordAbility.dethroneCount ks + 1 := by
  rw [add_dethrone, dethroneCount_eq_countSimple, countSimple_push]
  rfl

/-- CR 702.105b: `KeywordAbility.add ks k` increases `dethroneCount` by `1` when
`k = Keyword.dethrone` and leaves `dethroneCount` unchanged for every other keyword `k`. -/
theorem dethroneCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.dethroneCount (KeywordAbility.add ks k) =
      KeywordAbility.dethroneCount ks + (if k == Keyword.dethrone then 1 else 0) := by
  by_cases hk : k = Keyword.dethrone
  · subst hk
    rw [dethroneCount_add_dethrone]
    rfl
  · have hbeq : (k == KeywordAbility.simple (.mechanic .dethrone)) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .dethrone)).mp h)
    have hbeq' : (k == Keyword.dethrone) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · rw [dethroneCount_eq_countSimple, countSimple_push, hbeq]
      rfl
    · rfl

/-- CR 702.105b: Merging two dethrone arrays retains both instances rather than deduplicating. -/
theorem merge_dethrone_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.dethrone] #[Keyword.dethrone] =
      #[Keyword.dethrone, Keyword.dethrone] := rfl

/-- CR 702.105b: `KeywordAbility.merge` sums `dethroneCount` additively across both arrays. -/
theorem dethroneCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.dethroneCount (KeywordAbility.merge a b) =
      KeywordAbility.dethroneCount a + KeywordAbility.dethroneCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.dethroneCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.dethroneCount acc +
          xs.foldl (fun n k => if k == Keyword.dethrone then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), dethroneCount_add]
      rw [foldl_dethroneCount_add_init rest (if k == Keyword.dethrone then 1 else 0)]
      cases (k == Keyword.dethrone) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.dethroneCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.105a: `KeywordAbility.merge a b` has dethrone if and only if `a` or `b` has dethrone. -/
theorem merge_hasDethrone_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasDethrone (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasDethrone a = true ∨ KeywordAbility.hasDethrone b = true :=
  merge_hasSimple_iff (.mechanic .dethrone) a b

/-- CR 702.105b: `KeywordAbility.mergeAll` sums `dethroneCount` additively across all arrays. -/
theorem dethroneCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.dethroneCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.dethroneCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.dethroneCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.dethroneCount ks)
          (KeywordAbility.dethroneCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), dethroneCount_merge]
  exact h kss.toList #[]

/-- CR 702.105a: `KeywordAbility.mergeAll kss` has dethrone if and only if at least one member
array has dethrone. -/
theorem mergeAll_hasDethrone_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasDethrone (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasDethrone ks = true :=
  mergeAll_hasSimple_iff (.mechanic .dethrone) kss

/-- CR 702.105b: `Array.replicate k Keyword.dethrone` has exact `dethroneCount = k`. -/
theorem dethroneCount_replicate (k : Nat) :
    KeywordAbility.dethroneCount (Array.replicate k Keyword.dethrone) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.dethrone =
        (Array.replicate n Keyword.dethrone).push Keyword.dethrone := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, dethroneCount_eq_countSimple, countSimple_push]
    change KeywordAbility.dethroneCount (Array.replicate n Keyword.dethrone) + 1 = n + 1
    rw [ih]

/-- CR 702.105a–b: `KeywordAbility.expandAll` on `k` dethrone instances produces exactly `k`
independent copies of `dethroneTrigger` and zero non-trigger components. -/
theorem expandAll_dethrone_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.dethrone) =
      { triggeredAbilities := Array.replicate k KeywordAbility.dethroneTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.dethrone)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.dethroneTrigger } by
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
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.dethrone) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.dethroneTrigger] } := by
      simp [ExpandedKeyword.merge, expand_dethrone]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 113.7a / 702.105a: `EventObject.hasSimpleKeyword (.mechanic .dethrone)` agrees with
`KeywordAbility.hasDethrone eo.keywords`. -/
theorem hasSimpleKeyword_dethrone_eq_hasDethrone (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .dethrone) = KeywordAbility.hasDethrone eo.keywords := rfl

/-- CR 113.7a / 702.105a: `EventObject.hasSimpleKeyword (.mechanic .dethrone)` holds if and only if
`Keyword.dethrone ∈ eo.keywords`. -/
theorem hasSimpleKeyword_dethrone_iff (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .dethrone) = true ↔ Keyword.dethrone ∈ eo.keywords :=
  KeywordAbility.hasDethrone_iff_mem eo.keywords

end EventObject

namespace Game

/-- CR 113.7a / 702.105a: `staticLkiHasKeyword` for the dethrone keyword tag checks
`KeywordAbility.hasDethrone target.printed.keywords`. -/
theorem staticLkiHasKeyword_dethrone (target : GameObject) :
    staticLkiHasKeyword target (.simple (.mechanic .dethrone)) =
      KeywordAbility.hasDethrone target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_dethrone_eq_hasDethrone]
  cases KeywordAbility.hasDethrone target.printed.keywords <;> rfl

end Game

namespace EvalExpr

/-- CR 113.7a / 702.105a: `viewHasKeywordWith` on an LKI `EventObject` checks
`KeywordAbility.hasDethrone eo.keywords`. -/
theorem viewHasKeywordWith_lki_dethrone (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple (.mechanic .dethrone)) =
      KeywordAbility.hasDethrone eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_dethrone_eq_hasDethrone]
  cases KeywordAbility.hasDethrone eo.keywords <;> rfl

/-- CR 113.7a / 702.105a: `viewHasKeywordWith` on a live LKI-snapshot `GameObject` checks
`KeywordAbility.hasDethrone o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_dethrone (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple (.mechanic .dethrone)) =
      KeywordAbility.hasDethrone o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_dethrone o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of Dethrone Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants dethrone (dethrone is not in the CR 122.1b list of
keyword counters). -/
theorem grantedKeyword?_ne_dethrone (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.dethrone := by
  cases k <;> simp [CounterKind.grantedKeyword?, Keyword.dethrone]

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant dethrone. -/
theorem keywordCounterAbilities_hasDethrone_false (o : GameObject) :
    KeywordAbility.hasDethrone (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .dethrone)
    CounterKind.grantedKeyword?_ne_dethrone o

/-- CR 122.1b: Keyword counters contribute `0` dethrone instances. -/
theorem keywordCounterAbilities_dethroneCount_zero (o : GameObject) :
    KeywordAbility.dethroneCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .dethrone)
    CounterKind.grantedKeyword?_ne_dethrone o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.105a–b / 702.178b / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / 702.105a / 702.178b: Dethrone functions exclusively on the battlefield (so
off-battlefield `Max speed —` or non-battlefield zone filters never activate dethrone outside
the battlefield). -/
theorem keywordFunctionsInZone_dethrone (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.dethrone = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.105a: `expandedKeywordTriggers` expands a single `Dethrone` instance into its
`KeywordAbility.expand` declare-attackers triggered ability. -/
theorem expandedKeywordTriggers_dethrone_singleton :
    expandedKeywordTriggers #[Keyword.dethrone] =
      (KeywordAbility.expand Keyword.dethrone).triggeredAbilities := rfl

/-- CR 702.105b: `expandedKeywordTriggers` preserves multiplicity for multiple `Dethrone`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_dethrone_pair :
    expandedKeywordTriggers #[Keyword.dethrone, Keyword.dethrone] =
      (KeywordAbility.expand Keyword.dethrone).triggeredAbilities ++
        (KeywordAbility.expand Keyword.dethrone).triggeredAbilities := rfl

private def expandKwTrigStepDt (acc : Array TriggeredAbility) (k : KeywordAbility) :
    Array TriggeredAbility :=
  match k with
  | .simple .exalted | .simple .decayed | .simple .myriad | .simple .undying
  | .simple (.mechanic .persist)
  | .simple (.mechanic .battleCry) | .simple (.mechanic .melee)
  | .simple (.mechanic .storm) | .simple (.mechanic .increment)
  | .simple (.mechanic .gravestorm) | .simple (.mechanic .evolve)
  | .simple (.mechanic .ingest) | .simple (.mechanic .mentor)
  | .simple (.mechanic .jobSelect) | .simple (.mechanic .forMirrodin)
  | .simple (.mechanic .dethrone) | .simple (.mechanic .flanking)
  | .simple (.mechanic .provoke)
  | .simple (.mechanic .training) | .simple (.mechanic .ravenous)
  | .simple (.mechanic .soulbond) | .simple (.mechanic .exploit)
  | .demonstrate | .livingWeapon
  | .squad _ | .suspend _ _ | .replicate _ | .cumulativeUpkeep _
  | .evoke _ | .champion _ | .echo _ | .partnerWith _
  | .counted .hideaway _ | .counted .vanishing _ | .counted .firebending _
  | .firebendingX _
  | .counted .annihilator _ | .counted .graft _ | .counted .modular _
  | .counted .afterlife _ | .counted .bushido _ | .counted .poisonous _
  | .counted .frenzy _ | .counted .afflict _ | .counted .rampage _
  | .counted .soulshift _ | .counted .fading _ | .counted .fabricate _
  | .counted .renown _ | .counted .mobilize _ | .mobilizeX _ | .gift _ =>
    acc ++ (KeywordAbility.expand k).triggeredAbilities
  | _ => acc

private theorem expandedKeywordTriggers_eq_foldl_dt (ks : Array KeywordAbility) :
    expandedKeywordTriggers ks = ks.foldl expandKwTrigStepDt #[] := rfl

private theorem expandKwTrigStepDt_append (a b : Array TriggeredAbility) (k : KeywordAbility) :
    expandKwTrigStepDt (a ++ b) k = a ++ expandKwTrigStepDt b k := by
  unfold expandKwTrigStepDt
  split <;> simp [Array.append_assoc]

private theorem expandedKeywordTriggers_foldl_shift_dt (xs : List KeywordAbility)
    (acc : Array TriggeredAbility) :
    xs.foldl expandKwTrigStepDt acc = acc ++ xs.foldl expandKwTrigStepDt #[] := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (expandKwTrigStepDt #[] k)]
    have hstep : expandKwTrigStepDt acc k = acc ++ expandKwTrigStepDt #[] k := by
      simpa using expandKwTrigStepDt_append acc #[] k
    rw [hstep, Array.append_assoc]

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_dt (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b := by
  rw [expandedKeywordTriggers_eq_foldl_dt, expandedKeywordTriggers_eq_foldl_dt,
    expandedKeywordTriggers_eq_foldl_dt, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  exact expandedKeywordTriggers_foldl_shift_dt b.toList _

/-- CR 702.105a–b: Pushing `Keyword.dethrone` onto `ks` appends `dethroneTrigger` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_dethrone (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.dethrone) =
      (expandedKeywordTriggers ks).push KeywordAbility.dethroneTrigger := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_dt,
    expandedKeywordTriggers_dethrone_singleton, KeywordAbility.expand_dethrone]
  rfl

/-- CR 702.105b: `expandedKeywordTriggers` on `k` instances of `Keyword.dethrone` produces exactly
`k` copies of `dethroneTrigger`. -/
theorem expandedKeywordTriggers_dethrone_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.dethrone) =
      Array.replicate k KeywordAbility.dethroneTrigger := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_dethrone, ih, Array.replicate_succ]

private theorem expand_nonDethrone_isDethroneTrigger_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.dethrone) :
    (KeywordAbility.expand k).triggeredAbilities.filter KeywordAbility.isDethroneTrigger = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk with
      | dethrone => exact absurd rfl hnon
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

private theorem expandKwTrigStepDt_filter_nonDethrone_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.dethrone) :
    (expandKwTrigStepDt #[] k).filter KeywordAbility.isDethroneTrigger = #[] := by
  have h : expandKwTrigStepDt #[] k = #[] ∨
      expandKwTrigStepDt #[] k = (KeywordAbility.expand k).triggeredAbilities := by
    unfold expandKwTrigStepDt
    split <;> first | exact Or.inl rfl | exact Or.inr Array.empty_append
  rcases h with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; exact expand_nonDethrone_isDethroneTrigger_empty k hnon

/-- CR 702.105a–b: Across ANY keyword array `ks` (containing Dethrone alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `isDethroneTrigger` yields exactly
`Array.replicate (KeywordAbility.dethroneCount ks) KeywordAbility.dethroneTrigger` — proving an
exact multiplicity-preserving bijection with zero spurious dethrone triggers from other
keywords. -/
theorem expandedKeywordTriggers_filter_isDethroneTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isDethroneTrigger =
      Array.replicate (KeywordAbility.dethroneCount ks) KeywordAbility.dethroneTrigger := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filter KeywordAbility.isDethroneTrigger =
        Array.replicate (KeywordAbility.dethroneCount xs.toArray) KeywordAbility.dethroneTrigger by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_dt, dethroneCount_append]
    have hfApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filter KeywordAbility.isDethroneTrigger =
          u.filter KeywordAbility.isDethroneTrigger ++
            v.filter KeywordAbility.isDethroneTrigger := fun u v => by
      apply Array.ext'
      simp
    rw [hfApp, ih]
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStepDt #[] k := by
      rw [expandedKeywordTriggers_eq_foldl_dt]
      rfl
    rw [hsingle]
    by_cases hdt : k = Keyword.dethrone
    · subst hdt
      have h1 : expandKwTrigStepDt #[] Keyword.dethrone = #[KeywordAbility.dethroneTrigger] := rfl
      have hc1 : KeywordAbility.dethroneCount #[Keyword.dethrone] = 1 := rfl
      rw [h1, hc1]
      apply Array.ext'
      rw [Array.toList_append, Array.toList_filter, Array.toList_replicate, Array.toList_replicate,
        Nat.add_comm 1, List.replicate_succ]
      change List.filter KeywordAbility.isDethroneTrigger [KeywordAbility.dethroneTrigger] ++ _ = _
      rw [List.filter_cons, KeywordAbility.isDethroneTrigger_dethroneTrigger]
      rfl
    · have h0 := expandKwTrigStepDt_filter_nonDethrone_empty k hdt
      have hc0 : KeywordAbility.dethroneCount #[k] = 0 := by
        apply (KeywordAbility.dethroneCount_eq_zero_iff _).mpr
        apply Bool.eq_false_iff.mpr
        intro hhas
        have hmem := (KeywordAbility.hasDethrone_iff_mem #[k]).mp hhas
        simp at hmem
        exact hdt hmem.symm
      rw [h0, hc0, Nat.zero_add, Array.empty_append]

/-- CR 702.105a: If `Keyword.dethrone ∈ ks`, then
`KeywordAbility.dethroneTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_dethrone_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.dethrone ∈ ks) :
    KeywordAbility.dethroneTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.dethroneCount ks :=
    (KeywordAbility.dethroneCount_pos_iff ks).mpr ((KeywordAbility.hasDethrone_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.dethroneTrigger ∈
      Array.replicate (KeywordAbility.dethroneCount ks) KeywordAbility.dethroneTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isDethroneTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

/-- CR 613.1f / 702.105a: Resolving dynamic protection placeholders neither adds nor removes
dethrone. -/
theorem resolveProtectionKeywords_hasDethrone (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasDethrone (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasDethrone ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .dethrone) src ks isLki

/-- CR 613.1f / 702.105b: Resolving dynamic protection placeholders preserves exact
`dethroneCount`. -/
theorem resolveProtectionKeywords_dethroneCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.dethroneCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.dethroneCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .dethrone) src ks isLki

/-- CR 113.7a / 702.105a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
dethrone presence. -/
theorem baseKeywordsWithCounters_lki_hasDethrone (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasDethrone (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDethrone o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .dethrone) g o hlki

/-- CR 113.7a / 702.105b: `baseKeywordsWithCounters` on an LKI snapshot preserves its exact
`dethroneCount`. -/
theorem baseKeywordsWithCounters_lki_dethroneCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.dethroneCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.dethroneCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_dethroneCount o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.105a: A face-down masked non-LKI permanent has no base dethrone
(printed dethrone is hidden face down, and no keyword counter grants dethrone). -/
theorem baseKeywordsWithCounters_faceDown_hasDethrone_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasDethrone (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .dethrone)
    CounterKind.grantedKeyword?_ne_dethrone g o hlki hfd

/-- CR 708.2a / 122.1b / 702.105b: A face-down masked non-LKI permanent has base
`dethroneCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_dethroneCount_zero (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.dethroneCount (g.baseKeywordsWithCounters o) = 0 :=
  (KeywordAbility.dethroneCount_eq_zero_iff _).mpr
    (baseKeywordsWithCounters_faceDown_hasDethrone_false g o hlki hfd)

/-- CR 613.1a,c / 122.1b / 702.105a: On a face-up non-LKI object, `baseKeywordsWithCounters` has
dethrone if and only if its Layer-1 `baseCard` has dethrone. -/
theorem baseKeywordsWithCounters_faceUp_hasDethrone (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasDethrone (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDethrone (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .dethrone)
    CounterKind.grantedKeyword?_ne_dethrone g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.105b: On a face-up non-LKI object, `baseKeywordsWithCounters` has
the exact `dethroneCount` of its Layer-1 `baseCard`. -/
theorem baseKeywordsWithCounters_faceUp_dethroneCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.dethroneCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.dethroneCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.dethroneCount_merge, resolveProtectionKeywords_dethroneCount,
    keywordCounterAbilities_dethroneCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.dethroneCount_applyTextChanges]

/-- CR 113.7a / 702.105a: `Game.hasDethrone` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasDethrone_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasDethrone o = KeywordAbility.hasDethrone o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .dethrone) g o hlki

/-- CR 113.7a / 702.105a: `Game.hasDethrone` on `lkiEventObjectAsGameObject eo` recovers
`KeywordAbility.hasDethrone eo.keywords`. -/
theorem hasDethrone_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasDethrone (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasDethrone eo.keywords := by
  rw [hasDethrone_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasDethrone (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasDethrone kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasDethrone
      rw [KeywordAbility.hasSimple_push]
      change (KeywordAbility.hasSimple kws (.mechanic .dethrone) || false) =
        KeywordAbility.hasSimple kws (.mechanic .dethrone)
      exact Bool.or_false _
  have hch : KeywordAbility.hasDethrone
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords) =
      KeywordAbility.hasDethrone eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasDethrone_iff]
      have hnc : KeywordAbility.hasDethrone #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasDethrone
        rw [KeywordAbility.hasSimple_eq_any_list]
        rfl
      simp [hnc]
  change KeywordAbility.hasDethrone (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasDethrone eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 708.2a / 305.7 / 702.105a: `mkLayer6InitState` masks all base dethrone when face down or
stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_hasDethrone (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDethrone
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .dethrone) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 708.2a / 305.7 / 702.105b: `mkLayer6InitState` yields `dethroneCount = 0` when face down
or stripped by CR 305.7. -/
theorem mkLayer6InitState_masked_dethroneCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.dethroneCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
  (KeywordAbility.dethroneCount_eq_zero_iff _).mpr
    (mkLayer6InitState_masked_hasDethrone mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 613.1a,c,f / 702.105a: `mkLayer6InitState` on a face-up unstripped object preserves base
dethrone presence whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_hasDethrone (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDethrone
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasDethrone bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .dethrone) mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.105b: `mkLayer6InitState` on a face-up unstripped object preserves the
exact printed `dethroneCount` (including multiple printed dethrone instances) whenever keywords
are tracked. -/
theorem mkLayer6InitState_faceUp_dethroneCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.dethroneCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.dethroneCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_dethroneCount]
  split
  · rfl
  · exact KeywordAbility.dethroneCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / 702.105a: `"loses all abilities"` (`AbilityRemoval.all`) removes all dethrone. -/
theorem applyLayer6Removal_all_hasDethrone (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasDethrone (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .dethrone) trackKw isOnBf st

/-- CR 613.1f / 702.105b: `"loses all abilities"` reduces `dethroneCount` to `0`. -/
theorem applyLayer6Removal_all_dethroneCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.dethroneCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 :=
  (KeywordAbility.dethroneCount_eq_zero_iff _).mpr
    (applyLayer6Removal_all_hasDethrone trackKw isOnBf st)

/-- CR 613.1f / 702.105a: `"loses indestructible"` leaves dethrone presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasDethrone (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasDethrone (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasDethrone st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .dethrone) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.105b: `"loses indestructible"` preserves exact `dethroneCount`. -/
theorem applyLayer6Removal_loseIndestructible_dethroneCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.dethroneCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.dethroneCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_dethroneCount_eq]
    rfl
  · rfl

/-- CR 613.1f / 702.105a: `"loses [keywords]"` removes dethrone whenever `Keyword.dethrone ∈ ks`. -/
theorem applyLayer6Removal_loseDethrone_hasDethrone (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.dethrone ∈ ks) :
    KeywordAbility.hasDethrone (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .dethrone) isOnBf ks st hmem

/-- CR 613.1f / 702.105b: `"loses [keywords]"` zeroes `dethroneCount` (removing every dethrone
instance) whenever `Keyword.dethrone ∈ ks`. -/
theorem applyLayer6Removal_loseDethrone_dethroneCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.dethrone ∈ ks) :
    KeywordAbility.dethroneCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 :=
  (KeywordAbility.dethroneCount_eq_zero_iff _).mpr
    (applyLayer6Removal_loseDethrone_hasDethrone isOnBf ks st hmem)

/-- CR 613.1f / 702.105a: `"loses [keywords]"` leaves dethrone presence untouched whenever
`Keyword.dethrone ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_dethrone (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.dethrone ∉ ks) :
    KeywordAbility.hasDethrone (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasDethrone st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .dethrone) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.105b: `"loses [keywords]"` preserves exact `dethroneCount` whenever
`Keyword.dethrone ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_dethroneCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.dethrone ∉ ks) :
    KeywordAbility.dethroneCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.dethroneCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_dethroneCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [Bool.not_eq_true', ← Array.any_toList] at hfalse
      have hex : ∃ r ∈ ks.toList,
          (match r, Keyword.dethrone with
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
        have hsk : sk' = .mechanic .dethrone :=
          (simpleKeyword_beq_iff sk' (.mechanic .dethrone)).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? => cases q? <;> exact Bool.noConfusion hmatch
      | ward _ | outlast _ | blitz _ | reinforce _ _ | transfigure _ | transmute _ | scavenge _
      | entwine _ | freerunning _ =>
        exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.105b: Layer-6 ability removals never increase `dethroneCount`. -/
theorem applyLayer6Removal_dethroneCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.dethroneCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.dethroneCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .dethrone) trackKw isOnBf rem st

/-- CR 613.1f / 702.105a: Any Layer-6 entry whose `addKw` contains dethrone grants dethrone to
the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasDethrone_of_addDethrone (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasDethrone e.addKw = true) :
    KeywordAbility.hasDethrone (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .dethrone) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.105b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` adds `e.addKw`'s `dethroneCount` cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_dethroneCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.dethroneCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.dethroneCount cur.kw + KeywordAbility.dethroneCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.dethroneCount_merge cur.kw e.addKw

/-- CR 101.2 / 613.1f / 702.105b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases `dethroneCount`. -/
theorem finalizeLayer6State_dethroneCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.dethroneCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.dethroneCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .dethrone) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 101.2 / 613.1f / 702.105a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Dethrone instance in `fin.kw` as a `dethroneTrigger` in the finalized `triggers`
array (while stripping any dethrone forbidden by `cantHaveKeywords`). -/
theorem finalizeLayer6State_full_dethrone_triggers (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    Keyword.dethrone ∈ fin.kw → KeywordAbility.dethroneTrigger ∈ fin.triggers := by
  intro fin hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.dethroneTrigger ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_dethrone_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl hkw)))

/-- CR 702.105a–b / 613.1f: In `.full` mode, the number of `dethroneTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.dethroneCount fin.kw` (one separate
`dethroneTrigger` per finalized Dethrone instance). -/
theorem finalizeLayer6State_full_dethroneTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.dethroneCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isDethroneTrigger).size := by
  intro fin
  change KeywordAbility.dethroneCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isDethroneTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isDethroneTrigger).size =
        (u.filter KeywordAbility.isDethroneTrigger).size +
          (v.filter KeywordAbility.isDethroneTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isDethroneTrigger =
        u.filter KeywordAbility.isDethroneTrigger ++
          v.filter KeywordAbility.isDethroneTrigger := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isDethroneTrigger, Array.size_replicate]
  omega

/-- CR 613.1f / 702.105a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasDethrone`. -/
theorem evalLayer6Fast_hasDethrone_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasDethrone (g.evalLayer6Fast o).kw =
      KeywordAbility.hasDethrone (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasDethrone (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.105b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.dethroneCount` over `.kw`. -/
theorem evalLayer6Fast_dethroneCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.dethroneCount (g.evalLayer6Fast o).kw =
      KeywordAbility.dethroneCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.dethroneCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.105a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Dethrone triggers). -/
theorem triggeredAbilities_eq_evalLayer6_dethrone (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.105a: `Game.snapshot g o` records the exact Layer-6 dethrone presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasDethrone_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasDethrone (g.snapshot o).keywords =
      KeywordAbility.hasDethrone (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.105a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on dethrone presence. -/
theorem snapshot_hasDethrone_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasDethrone (g.snapshot o).keywords =
      KeywordAbility.hasDethrone (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasDethrone_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.105b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on keyword-array `dethroneCount`. -/
theorem snapshot_dethroneCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.dethroneCount (g.snapshot o).keywords =
      KeywordAbility.dethroneCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_dethroneCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.105a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_dethrone (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 702.105a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its Layer-6 dethrone presence. -/
theorem hasDethrone_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.hasDethrone (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.hasDethrone (g.evalLayer6 o).kw := by
  rw [hasDethrone_lkiEventObjectAsGameObject, snapshot_hasDethrone_eq_evalLayer6]

end Game
end Mtg.Engine
