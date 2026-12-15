import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.25 Flanking AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesFlankingLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.25 (Flanking)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.25a** (AST, `MechanicKeyword.flanking` / `SimpleKeyword.mechanic .flanking` canonical
  Oracle name and parsing across lowercase/title/uppercase forms, `KeywordTag` matching and
  `hasTag` equivalence with `KeywordAbility.hasFlanking`, exact `KeywordAbility.expand Keyword.flanking`
  producing the sole `"Whenever this creature becomes blocked by a creature without flanking, the
  blocking creature gets -1 / -1 until end of turn"` triggered ability `flankingTrigger` with zero
  static/activated/special-action/additional-cost/alternative-cost/spell-instruction expansions,
  `usesLookBack = false` and `isAttackTrigger = false` per CR 508.3a / 509.3d / 603.10,
  `activeZones = #[.battlefield]` per CR 113.6, `interveningIf? = none` per CR 603.4,
  `effect.targets = .none` per CR 115.10a, `grouping = .perOccurrence` per CR 603.2c,
  `limit = .unlimited`, `isManaAbility = false`, `isManaSpentCastScry = false`, Layer-3
  text-change invariance across `Keyword.flanking`, `hasFlanking`, and `flankingCount` (plus empty
  text-change invariance on `flankingTrigger`) per CR 612.1 / 612.2 / 613.1c, and `EventObject` /
  `staticLkiHasKeyword` / `viewHasKeywordWith` LKI consistency)
- **CR 702.25b** (cumulative multiplicity of multiple flanking instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.flanking` instance additively
  rather than deduplicating, `KeywordAbility.flankingCount` exact additivity across `add`, `merge`,
  `mergeAll`, and `Array.replicate`, `KeywordAbility.expandAll` emitting one `flankingTrigger` per
  `Keyword.flanking` instance, and exact `expandedKeywordTriggers` bijection with
  `KeywordAbility.flankingCount` across arbitrary keyword arrays)
- **CR 122.1b** (absence of flanking keyword counters: `CounterKind.grantedKeyword?_ne_flanking`,
  `keywordCounterAbilities_hasFlanking_false`, and `keywordCounterAbilities_flankingCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.25a–b / 702.26b / 702.178b / 708.2a**
  (CR 702.178b battlefield-only zone filter in `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down/stripped masking and
  face-up multiplicity preservation, `applyLayer6Removal` across `.all`, `.loseIndestructible`, and
  selective `.loseKeywords`, `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2
  `cantHaveKeywords` suppression and `.full`-mode trigger preservation, `evalLayer6Fast` vs.
  `evalLayer6` agreement on keywords, flanking count, and triggered abilities, and `Game.snapshot` /
  `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesFlanking`, which adds CR 702.25a–b trigger-pattern matching
(`BatchEventMask`, `patternCouldMatchMask`, `matchCombatPattern`, `matchAtomicPattern`,
`evalTriggerPred` on `.sameAs .this` and `.all #[.hasType .creature, .not (.hasKeyword (.simple (.mechanic .flanking)))]`),
per-blocker firing & `seenBlockers` deduplication (excluding blockers that already have flanking per
CR 702.25a / 509.3f, noncreature blockers per CR 702.25a, empty `blockerIds = #[]` effect-only
blocks per CR 509.3d, unblocked attackers, blocking flanking creatures, and non-`becameBlocked`
events per CR 506.4 / 508.1m / 508.4 / 509.1h / 509.3d / 509.3f),
unconditional firing (`triggerConditionHolds`, CR 603.4), CR 603.2d trigger doubling
(`extraTriggerCopies`), CR 800.4d departed-controller suppression (`enqueueWaitingTriggers`),
Declare Blockers combat reducers & phased-out battlefield exclusion (CR 506.4 / 509.1g–h / 702.26b),
trigger-resolution effect installation (`execInstallEffect`, `pumpPermanent`, CR 113.7a / 400.7 /
506.4 / 603.4 / 611.2a,c / 700.7 / 702.26b), Layer 7c additive `-1 / -1` P/T evaluation, Layer 7d
P/T-switch ordering, and Layer 7c non-positive toughness inequality (`pumpOf`, `snapshotPT`,
`toughness_le_zero_of_flanking_multi`, CR 613.4c–d / 702.25a–b), and CR 514.2 cleanup expiry.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- The CR 702.25a triggered ability expanded from `Flanking`:
`"Whenever this creature becomes blocked by a creature without flanking, the blocking creature gets
-1 / -1 until end of turn."` -/
def flankingTrigger : TriggeredAbility :=
  { word := .whenever
    pattern := .becomesBlockedBy (.sameAs .this)
      (.all #[.hasType .creature, .not (.hasKeyword (.simple (.mechanic .flanking)))])
    effect := {
      body := Instruction.pumpFixed .triggerSubject (-1) (-1) } }

/-- Number of `Flanking` instances in `ks` (CR 702.25b cumulative multiplicity). -/
def flankingCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countSimple ks (.mechanic .flanking)

/-- Recognizer matching exclusively `KeywordAbility.flankingTrigger` (used to establish an exact
bijection between `Keyword.flanking` instances and expanded flanking triggers across arbitrary
keyword arrays). -/
def isFlankingTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever,
    .becomesBlockedBy (.sameAs .this)
      (.all #[.hasType .creature, .not (.hasKeyword (.simple (.mechanic .flanking)))]),
    .perOccurrence, none, [.battlefield], .unlimited, [], [],
    .installEffect (.applyContinuous .untilEndOfTurn .triggerSubject
      (.modifyPT (.const (-1)) (.const (-1)))) => true
  | _, _, _, _, _, _, _, _, _ => false

theorem isFlankingTrigger_flankingTrigger :
    isFlankingTrigger flankingTrigger = true := rfl

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Flanking` keyword ability in Layer 6 (CR 702.25a). -/
def hasFlanking (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .flanking)

/-- Number of `Flanking` instances currently on `o` in Layer 6 keywords (CR 702.25b). -/
def flankingCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.flankingCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.flanking` -/

private theorem list_countSimple_flanking_filter_eq (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) (init : Nat) :
    (xs.filter p).foldl (fun n k => if k == Keyword.flanking then n + 1 else n) init =
      if p Keyword.flanking then
        xs.foldl (fun n k => if k == Keyword.flanking then n + 1 else n) init
      else init := by
  induction xs generalizing init with
  | nil =>
    cases p Keyword.flanking <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | true =>
      by_cases hk : k = Keyword.flanking
      · subst hk
        have hbeq : (Keyword.flanking == Keyword.flanking) = true :=
          (keyword_beq_simple_iff Keyword.flanking (.mechanic .flanking)).mpr rfl
        simp only [List.foldl_cons, hp, hbeq, ↓reduceIte]
        have h := ih (init + 1)
        simpa [hp] using h
      · have hbeq : (k == Keyword.flanking) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .flanking)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | false =>
      by_cases hk : k = Keyword.flanking
      · subst hk
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h := ih init
        simpa [hp] using h
      · have hbeq : (k == Keyword.flanking) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .flanking)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init

private theorem array_filter_flankingCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.flankingCount (ks.filter p) =
      if p Keyword.flanking then KeywordAbility.flankingCount ks else 0 := by
  unfold KeywordAbility.flankingCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_filter, ← Array.foldl_toList]
  exact list_countSimple_flanking_filter_eq p ks.toList 0

private theorem foldl_flankingCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.flanking then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.flanking then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.flanking) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

private theorem flankingCount_append (a b : Array KeywordAbility) :
    KeywordAbility.flankingCount (a ++ b) =
      KeywordAbility.flankingCount a + KeywordAbility.flankingCount b := by
  unfold KeywordAbility.flankingCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append, ← Array.foldl_toList,
    ← Array.foldl_toList]
  exact foldl_flankingCount_add_init b.toList _

/-! ### 1. CR 702.25a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer-3 Invariance -/

namespace MechanicKeyword

/-- CR 702.25a: Canonical Oracle text name of `MechanicKeyword.flanking`. -/
theorem flanking_oracleName : MechanicKeyword.flanking.oracleName = "flanking" := rfl

/-- CR 702.25a: `MechanicKeyword.flanking` belongs to `MechanicKeyword.all`. -/
theorem flanking_mem_all : MechanicKeyword.flanking ∈ MechanicKeyword.all := by
  simp [MechanicKeyword.all]

/-- CR 702.25a: `MechanicKeyword.ofName?` parses `"flanking"` to `some .flanking`. -/
theorem flanking_ofName? : MechanicKeyword.ofName? "flanking" = some .flanking := rfl

/-- CR 702.25b: Multiple instances of flanking on the same creature trigger separately
(`MechanicKeyword.isCumulative = true`). -/
theorem flanking_isCumulative : MechanicKeyword.flanking.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.25a: Canonical Oracle text name of `SimpleKeyword.mechanic .flanking`. -/
theorem flanking_oracleName : (SimpleKeyword.mechanic .flanking).oracleName = "flanking" := rfl

/-- CR 702.25a: `SimpleKeyword.mechanic .flanking` belongs to `SimpleKeyword.all`. -/
theorem flanking_mem_all : SimpleKeyword.mechanic .flanking ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all, MechanicKeyword.all]

/-- CR 702.25a: `SimpleKeyword.ofName?` parses `"flanking"` to `some (.mechanic .flanking)`. -/
theorem flanking_ofName? : SimpleKeyword.ofName? "flanking" = some (.mechanic .flanking) := by
  unfold SimpleKeyword.ofName?
  have htr : "flanking".trimAscii.copy = "flanking" :=
    trimAscii_copy_eq_self_of_no_ws "flanking" (by decide)
  have hlow : "flanking".map Char.toLower = "flanking" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.25a: `SimpleKeyword.ofName?` parses title-case `"Flanking"` to
`some (.mechanic .flanking)`. -/
theorem flanking_ofName?_title :
    SimpleKeyword.ofName? "Flanking" = some (.mechanic .flanking) := by
  unfold SimpleKeyword.ofName?
  have htr : "Flanking".trimAscii.copy = "Flanking" :=
    trimAscii_copy_eq_self_of_no_ws "Flanking" (by decide)
  have hlow : "Flanking".map Char.toLower = "flanking" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.25b: Multiple instances of flanking on the same creature trigger separately
(`SimpleKeyword.isCumulative = true`). -/
theorem flanking_isCumulative : (SimpleKeyword.mechanic .flanking).isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.1 / 612.2 / 613.1c / 702.25a: Layer-3 text-changing effects leave `Keyword.flanking`
unchanged. -/
theorem applyTextChanges_flanking (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.flanking = Keyword.flanking :=
  applyTextChanges_simple (.mechanic .flanking) tcs

/-- CR 612.2 / 613.1c / 702.25a: Empty Layer-3 text-change list leaves `flankingTrigger`
unchanged. -/
theorem applyTextChanges_empty_flankingTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.flankingTrigger =
      KeywordAbility.flankingTrigger := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.25b: `Keyword.flanking` is cumulative (`isCumulative = true`). -/
theorem flanking_isCumulative : Keyword.flanking.isCumulative = true := rfl

/-- CR 702.25a: `KeywordAbility.ofSimpleName?` parses lowercase `"flanking"` to
`some Keyword.flanking`. -/
theorem ofSimpleName?_flanking :
    KeywordAbility.ofSimpleName? "flanking" = some Keyword.flanking := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "flanking".trimAscii.copy = "flanking" :=
    trimAscii_copy_eq_self_of_no_ws "flanking" (by decide)
  have hlow : "flanking".map Char.toLower = "flanking" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.flanking_ofName?]
  rfl

/-- CR 702.25a: `KeywordAbility.ofSimpleName?` parses title-case `"Flanking"` to
`some Keyword.flanking`. -/
theorem ofSimpleName?_flanking_title :
    KeywordAbility.ofSimpleName? "Flanking" = some Keyword.flanking := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Flanking".trimAscii.copy = "Flanking" :=
    trimAscii_copy_eq_self_of_no_ws "Flanking" (by decide)
  have hlow : "Flanking".map Char.toLower = "flanking" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.flanking_ofName?]
  rfl

/-- CR 702.25a: `KeywordAbility.ofSimpleName?` parses uppercase `"FLANKING"` to
`some Keyword.flanking`. -/
theorem ofSimpleName?_flanking_upper :
    KeywordAbility.ofSimpleName? "FLANKING" = some Keyword.flanking := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "FLANKING".trimAscii.copy = "FLANKING" :=
    trimAscii_copy_eq_self_of_no_ws "FLANKING" (by decide)
  have hlow : "FLANKING".map Char.toLower = "flanking" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.flanking_ofName?]
  rfl

/-- CR 702.25a: `Keyword.flanking` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .flanking`. -/
theorem matchesTag_flanking_simple_iff (sk : SimpleKeyword) :
    Keyword.flanking.matchesTag (.simple sk) = true ↔ sk = .mechanic .flanking :=
  matchesTag_simple_simple_iff (.mechanic .flanking) sk

/-- CR 702.25a: `Keyword.flanking` never matches any parameterized keyword tag. -/
theorem matchesTag_flanking_param (pt : ParamKeywordTag) :
    Keyword.flanking.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .flanking) (by decide) pt

/-- CR 702.25a: A `KeywordAbility` matches `KeywordTag.simple (.mechanic .flanking)` if and only if
it is `Keyword.flanking`. -/
theorem matchesTag_eq_simple_flanking_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .flanking)) = true ↔ kw = Keyword.flanking := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .flanking) = true ↔
      KeywordAbility.simple sk = Keyword.flanking
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.25a: `KeywordAbility.hasTag ks (.simple (.mechanic .flanking))` agrees identically with
`KeywordAbility.hasFlanking ks`. -/
theorem hasTag_flanking_eq_hasFlanking (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .flanking)) = KeywordAbility.hasFlanking ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag KeywordAbility.hasFlanking
  rw [← Array.any_toList, List.any_eq_true, hasSimple_iff_mem]
  constructor
  · rintro ⟨k, hk, hm⟩
    rw [(matchesTag_eq_simple_flanking_iff k).mp hm] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨Keyword.flanking, Array.mem_toList_iff.mpr hmem,
      (matchesTag_eq_simple_flanking_iff Keyword.flanking).mpr rfl⟩

/-- CR 702.25a: `KeywordAbility.expand Keyword.flanking` expands purely to the sole
`"Whenever this creature becomes blocked by a creature without flanking, the blocking creature gets
-1 / -1 until end of turn"` triggered ability `flankingTrigger`, with zero static, activated,
special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_flanking :
    KeywordAbility.expand Keyword.flanking =
      { triggeredAbilities := #[KeywordAbility.flankingTrigger] } := rfl

/-- CR 702.25a: Component projection of `KeywordAbility.expand Keyword.flanking`. -/
theorem expand_flanking_components :
    (KeywordAbility.expand Keyword.flanking).triggeredAbilities = #[KeywordAbility.flankingTrigger] ∧
    (KeywordAbility.expand Keyword.flanking).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.flanking).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.flanking).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.flanking).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.flanking).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.flanking).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.25a / 113.6 / 115.10a / 508.3a / 509.3d / 603.2c / 603.4 / 603.10 / 605.1b: Exact
structural fields of `KeywordAbility.flankingTrigger` — `.whenever`,
`.becomesBlockedBy (.sameAs .this) (.all #[.hasType .creature, .not (.hasKeyword (.simple (.mechanic .flanking)))])`,
non-look-back, non-attack trigger, `.perOccurrence` grouping, no intervening-if, battlefield-only
`activeZones`, `.unlimited` per-turn limit, not a mana ability, not a mana-spent-cast scry trigger,
untargeted (`TargetSpec.none`), and `-1 / -1` until end of turn on `.triggerSubject`. -/
theorem flankingTrigger_fields :
    flankingTrigger.word = .whenever ∧
    flankingTrigger.pattern =
      .becomesBlockedBy (.sameAs .this)
        (.all #[.hasType .creature, .not (.hasKeyword (.simple (.mechanic .flanking)))]) ∧
    flankingTrigger.pattern.usesLookBack = false ∧
    flankingTrigger.pattern.isAttackTrigger = false ∧
    flankingTrigger.grouping = .perOccurrence ∧
    flankingTrigger.interveningIf? = none ∧
    flankingTrigger.activeZones = #[.battlefield] ∧
    flankingTrigger.limit = .unlimited ∧
    flankingTrigger.isManaAbility = false ∧
    flankingTrigger.isManaSpentCastScry = false ∧
    flankingTrigger.effect.targets = .none ∧
    flankingTrigger.effect.body = Instruction.pumpFixed .triggerSubject (-1) (-1) := by
  have hmana : flankingTrigger.isManaAbility = false := by
    simp [flankingTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.25a: Layer-3 text-changing effects neither add nor remove flanking
from any keyword array. -/
theorem hasFlanking_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasFlanking (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasFlanking ks :=
  hasSimple_applyTextChanges (.mechanic .flanking) tcs ks

/-- CR 612.2 / 613.1c / 702.25a–b: Layer-3 text-changing effects preserve the exact number of
flanking instances in any keyword array. -/
theorem flankingCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.flankingCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.flankingCount ks :=
  countSimple_applyTextChanges (.mechanic .flanking) tcs ks

/-! ### 2. CR 702.25b — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.flankingCount ks` is definitionally
`KeywordAbility.countSimple ks (.mechanic .flanking)`. -/
theorem flankingCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.flankingCount ks = KeywordAbility.countSimple ks (.mechanic .flanking) := rfl

/-- `KeywordAbility.hasFlanking ks = true` if and only if `Keyword.flanking ∈ ks`. -/
theorem hasFlanking_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasFlanking ks = true ↔ Keyword.flanking ∈ ks :=
  hasSimple_iff_mem (.mechanic .flanking) ks

/-- `0 < KeywordAbility.flankingCount ks` if and only if `KeywordAbility.hasFlanking ks = true`. -/
theorem flankingCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.flankingCount ks ↔ KeywordAbility.hasFlanking ks = true :=
  countSimple_pos_iff (.mechanic .flanking) ks

/-- `KeywordAbility.flankingCount ks = 0` if and only if `KeywordAbility.hasFlanking ks = false`. -/
theorem flankingCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.flankingCount ks = 0 ↔ KeywordAbility.hasFlanking ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasFlanking ks with
    | false => rfl
    | true =>
      have hpos := (flankingCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple (.mechanic .flanking)

/-- CR 702.25b: Adding `Keyword.flanking` always appends a new instance (never deduplicating). -/
theorem add_flanking (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.flanking = ks.push Keyword.flanking := rfl

/-- CR 702.25b: Adding `Keyword.flanking` increments `flankingCount` by exactly `1`, even when
`ks` already contains one or more flanking instances. -/
theorem flankingCount_add_flanking (ks : Array KeywordAbility) :
    KeywordAbility.flankingCount (KeywordAbility.add ks Keyword.flanking) =
      KeywordAbility.flankingCount ks + 1 := by
  rw [add_flanking, flankingCount_eq_countSimple, countSimple_push]
  rfl

/-- CR 702.25b: `KeywordAbility.add ks k` increases `flankingCount` by `1` when
`k = Keyword.flanking` and leaves `flankingCount` unchanged for every other keyword `k`. -/
theorem flankingCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.flankingCount (KeywordAbility.add ks k) =
      KeywordAbility.flankingCount ks + (if k == Keyword.flanking then 1 else 0) := by
  by_cases hk : k = Keyword.flanking
  · subst hk
    rw [flankingCount_add_flanking]
    rfl
  · have hbeq : (k == KeywordAbility.simple (.mechanic .flanking)) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .flanking)).mp h)
    have hbeq' : (k == Keyword.flanking) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · rw [flankingCount_eq_countSimple, countSimple_push, hbeq]
      rfl
    · rfl

/-- CR 702.25b: Merging two flanking arrays retains both instances rather than deduplicating. -/
theorem merge_flanking_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.flanking] #[Keyword.flanking] =
      #[Keyword.flanking, Keyword.flanking] := rfl

/-- CR 702.25b: `KeywordAbility.merge` sums `flankingCount` additively across both arrays. -/
theorem flankingCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.flankingCount (KeywordAbility.merge a b) =
      KeywordAbility.flankingCount a + KeywordAbility.flankingCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.flankingCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.flankingCount acc +
          xs.foldl (fun n k => if k == Keyword.flanking then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), flankingCount_add]
      rw [foldl_flankingCount_add_init rest (if k == Keyword.flanking then 1 else 0)]
      cases (k == Keyword.flanking) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.flankingCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.25a: `KeywordAbility.merge a b` has flanking if and only if `a` or `b` has flanking. -/
theorem merge_hasFlanking_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasFlanking (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasFlanking a = true ∨ KeywordAbility.hasFlanking b = true :=
  merge_hasSimple_iff (.mechanic .flanking) a b

/-- CR 702.25b: `KeywordAbility.mergeAll` sums `flankingCount` additively across all arrays. -/
theorem flankingCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.flankingCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.flankingCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.flankingCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.flankingCount ks)
          (KeywordAbility.flankingCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), flankingCount_merge]
  exact h kss.toList #[]

/-- CR 702.25a: `KeywordAbility.mergeAll kss` has flanking if and only if at least one member
array has flanking. -/
theorem mergeAll_hasFlanking_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasFlanking (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasFlanking ks = true :=
  mergeAll_hasSimple_iff (.mechanic .flanking) kss

/-- CR 702.25b: `Array.replicate k Keyword.flanking` has exact `flankingCount = k`. -/
theorem flankingCount_replicate (k : Nat) :
    KeywordAbility.flankingCount (Array.replicate k Keyword.flanking) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.flanking =
        (Array.replicate n Keyword.flanking).push Keyword.flanking := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, flankingCount_eq_countSimple, countSimple_push]
    change KeywordAbility.flankingCount (Array.replicate n Keyword.flanking) + 1 = n + 1
    rw [ih]

/-- CR 702.25a–b: `KeywordAbility.expandAll` on `k` flanking instances produces exactly `k`
independent copies of `flankingTrigger` and zero non-trigger components. -/
theorem expandAll_flanking_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.flanking) =
      { triggeredAbilities := Array.replicate k KeywordAbility.flankingTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.flanking)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.flankingTrigger } by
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
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.flanking) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.flankingTrigger] } := by
      simp [ExpandedKeyword.merge, expand_flanking]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 113.7a / 702.25a: `EventObject.hasSimpleKeyword (.mechanic .flanking)` agrees with
`KeywordAbility.hasFlanking eo.keywords`. -/
theorem hasSimpleKeyword_flanking_eq_hasFlanking (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .flanking) = KeywordAbility.hasFlanking eo.keywords := rfl

/-- CR 113.7a / 702.25a: `EventObject.hasSimpleKeyword (.mechanic .flanking)` holds if and only if
`Keyword.flanking ∈ eo.keywords`. -/
theorem hasSimpleKeyword_flanking_iff (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .flanking) = true ↔ Keyword.flanking ∈ eo.keywords :=
  KeywordAbility.hasFlanking_iff_mem eo.keywords

end EventObject

namespace Game

/-- CR 113.7a / 702.25a: `staticLkiHasKeyword` for the flanking keyword tag checks
`KeywordAbility.hasFlanking target.printed.keywords`. -/
theorem staticLkiHasKeyword_flanking (target : GameObject) :
    staticLkiHasKeyword target (.simple (.mechanic .flanking)) =
      KeywordAbility.hasFlanking target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_flanking_eq_hasFlanking]
  cases KeywordAbility.hasFlanking target.printed.keywords <;> rfl

end Game

namespace EvalExpr

/-- CR 113.7a / 702.25a: `viewHasKeywordWith` on an LKI `EventObject` checks
`KeywordAbility.hasFlanking eo.keywords`. -/
theorem viewHasKeywordWith_lki_flanking (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple (.mechanic .flanking)) =
      KeywordAbility.hasFlanking eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_flanking_eq_hasFlanking]
  cases KeywordAbility.hasFlanking eo.keywords <;> rfl

/-- CR 113.7a / 702.25a: `viewHasKeywordWith` on a live LKI-snapshot `GameObject` checks
`KeywordAbility.hasFlanking o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_flanking (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple (.mechanic .flanking)) =
      KeywordAbility.hasFlanking o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_flanking o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of Flanking Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants flanking (flanking is not in the CR 122.1b list of
keyword counters). -/
theorem grantedKeyword?_ne_flanking (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.flanking :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.flanking rfl

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant flanking. -/
theorem keywordCounterAbilities_hasFlanking_false (o : GameObject) :
    KeywordAbility.hasFlanking (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .flanking)
    CounterKind.grantedKeyword?_ne_flanking o

/-- CR 122.1b: Keyword counters contribute `0` flanking instances. -/
theorem keywordCounterAbilities_flankingCount_zero (o : GameObject) :
    KeywordAbility.flankingCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .flanking)
    CounterKind.grantedKeyword?_ne_flanking o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.25a–b / 702.26b / 702.178b / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / 702.25a / 702.178b: Flanking functions exclusively on the battlefield (so
off-battlefield `Max speed —` or non-battlefield zone filters never activate flanking outside the
battlefield). -/
theorem keywordFunctionsInZone_flanking (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.flanking = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.25a: `expandedKeywordTriggers` expands a single `Flanking` instance into its
`KeywordAbility.expand` declare-blockers triggered ability. -/
theorem expandedKeywordTriggers_flanking_singleton :
    expandedKeywordTriggers #[Keyword.flanking] =
      (KeywordAbility.expand Keyword.flanking).triggeredAbilities := rfl

/-- CR 702.25b: `expandedKeywordTriggers` preserves multiplicity for multiple `Flanking`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_flanking_pair :
    expandedKeywordTriggers #[Keyword.flanking, Keyword.flanking] =
      (KeywordAbility.expand Keyword.flanking).triggeredAbilities ++
        (KeywordAbility.expand Keyword.flanking).triggeredAbilities := rfl

private def expandKwTrigStepFl (acc : Array TriggeredAbility) (k : KeywordAbility) :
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

private theorem expandedKeywordTriggers_eq_foldl_fl (ks : Array KeywordAbility) :
    expandedKeywordTriggers ks = ks.foldl expandKwTrigStepFl #[] := rfl

private theorem expandKwTrigStepFl_append (a b : Array TriggeredAbility) (k : KeywordAbility) :
    expandKwTrigStepFl (a ++ b) k = a ++ expandKwTrigStepFl b k := by
  unfold expandKwTrigStepFl
  split <;> simp [Array.append_assoc]

private theorem expandedKeywordTriggers_foldl_shift_fl (xs : List KeywordAbility)
    (acc : Array TriggeredAbility) :
    xs.foldl expandKwTrigStepFl acc = acc ++ xs.foldl expandKwTrigStepFl #[] := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (expandKwTrigStepFl #[] k)]
    have hstep : expandKwTrigStepFl acc k = acc ++ expandKwTrigStepFl #[] k := by
      simpa using expandKwTrigStepFl_append acc #[] k
    rw [hstep, Array.append_assoc]

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_fl (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b := by
  rw [expandedKeywordTriggers_eq_foldl_fl, expandedKeywordTriggers_eq_foldl_fl,
    expandedKeywordTriggers_eq_foldl_fl, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  exact expandedKeywordTriggers_foldl_shift_fl b.toList _

/-- CR 702.25a–b: Pushing `Keyword.flanking` onto `ks` appends `flankingTrigger` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_flanking (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.flanking) =
      (expandedKeywordTriggers ks).push KeywordAbility.flankingTrigger := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_fl,
    expandedKeywordTriggers_flanking_singleton, KeywordAbility.expand_flanking]
  rfl

/-- CR 702.25b: `expandedKeywordTriggers` on `k` instances of `Keyword.flanking` produces exactly
`k` copies of `flankingTrigger`. -/
theorem expandedKeywordTriggers_flanking_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.flanking) =
      Array.replicate k KeywordAbility.flankingTrigger := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_flanking, ih, Array.replicate_succ]

private theorem expand_nonFlanking_isFlankingTrigger_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.flanking) :
    (KeywordAbility.expand k).triggeredAbilities.filter KeywordAbility.isFlankingTrigger = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk with
      | flanking => exact absurd rfl hnon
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

private theorem expandKwTrigStepFl_filter_nonFlanking_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.flanking) :
    (expandKwTrigStepFl #[] k).filter KeywordAbility.isFlankingTrigger = #[] := by
  have h : expandKwTrigStepFl #[] k = #[] ∨
      expandKwTrigStepFl #[] k = (KeywordAbility.expand k).triggeredAbilities := by
    unfold expandKwTrigStepFl
    split <;> first | exact Or.inl rfl | exact Or.inr Array.empty_append
  rcases h with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; exact expand_nonFlanking_isFlankingTrigger_empty k hnon

/-- CR 702.25a–b: Across ANY keyword array `ks` (containing Flanking alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `isFlankingTrigger` yields exactly
`Array.replicate (KeywordAbility.flankingCount ks) KeywordAbility.flankingTrigger` — proving an
exact multiplicity-preserving bijection with zero spurious flanking triggers from other keywords. -/
theorem expandedKeywordTriggers_filter_isFlankingTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isFlankingTrigger =
      Array.replicate (KeywordAbility.flankingCount ks) KeywordAbility.flankingTrigger := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filter KeywordAbility.isFlankingTrigger =
        Array.replicate (KeywordAbility.flankingCount xs.toArray) KeywordAbility.flankingTrigger by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_fl, flankingCount_append]
    have hfApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filter KeywordAbility.isFlankingTrigger =
          u.filter KeywordAbility.isFlankingTrigger ++
            v.filter KeywordAbility.isFlankingTrigger := fun u v => by
      apply Array.ext'
      simp
    rw [hfApp, ih]
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStepFl #[] k := by
      rw [expandedKeywordTriggers_eq_foldl_fl]
      rfl
    rw [hsingle]
    by_cases hfl : k = Keyword.flanking
    · subst hfl
      have h1 : expandKwTrigStepFl #[] Keyword.flanking = #[KeywordAbility.flankingTrigger] := rfl
      have hc1 : KeywordAbility.flankingCount #[Keyword.flanking] = 1 := rfl
      rw [h1, hc1]
      apply Array.ext'
      rw [Array.toList_append, Array.toList_filter, Array.toList_replicate, Array.toList_replicate,
        Nat.add_comm 1, List.replicate_succ]
      change List.filter KeywordAbility.isFlankingTrigger [KeywordAbility.flankingTrigger] ++ _ = _
      rw [List.filter_cons, KeywordAbility.isFlankingTrigger_flankingTrigger]
      rfl
    · have h0 := expandKwTrigStepFl_filter_nonFlanking_empty k hfl
      have hc0 : KeywordAbility.flankingCount #[k] = 0 := by
        apply (KeywordAbility.flankingCount_eq_zero_iff _).mpr
        apply Bool.eq_false_iff.mpr
        intro hhas
        have hmem := (KeywordAbility.hasFlanking_iff_mem #[k]).mp hhas
        simp at hmem
        exact hfl hmem.symm
      rw [h0, hc0, Nat.zero_add, Array.empty_append]

/-- CR 702.25a: If `Keyword.flanking ∈ ks`, then
`KeywordAbility.flankingTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_flanking_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.flanking ∈ ks) :
    KeywordAbility.flankingTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.flankingCount ks :=
    (KeywordAbility.flankingCount_pos_iff ks).mpr ((KeywordAbility.hasFlanking_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.flankingTrigger ∈
      Array.replicate (KeywordAbility.flankingCount ks) KeywordAbility.flankingTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isFlankingTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

/-- CR 613.1f / 702.25a: Resolving dynamic protection placeholders neither adds nor removes
flanking. -/
theorem resolveProtectionKeywords_hasFlanking (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasFlanking (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasFlanking ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .flanking) src ks isLki

/-- CR 613.1f / 702.25b: Resolving dynamic protection placeholders preserves exact
`flankingCount`. -/
theorem resolveProtectionKeywords_flankingCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.flankingCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.flankingCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .flanking) src ks isLki

/-- CR 113.7a / 702.25a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
flanking presence. -/
theorem baseKeywordsWithCounters_lki_hasFlanking (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasFlanking (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFlanking o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .flanking) g o hlki

/-- CR 113.7a / 702.25b: `baseKeywordsWithCounters` on an LKI snapshot preserves its exact
`flankingCount`. -/
theorem baseKeywordsWithCounters_lki_flankingCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.flankingCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.flankingCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_flankingCount o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.25a: A face-down masked non-LKI permanent has no base flanking
(printed flanking is hidden face down, and no keyword counter grants flanking). -/
theorem baseKeywordsWithCounters_faceDown_hasFlanking_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasFlanking (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .flanking)
    CounterKind.grantedKeyword?_ne_flanking g o hlki hfd

/-- CR 708.2a / 122.1b / 702.25b: A face-down masked non-LKI permanent has base
`flankingCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_flankingCount_zero (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.flankingCount (g.baseKeywordsWithCounters o) = 0 :=
  (KeywordAbility.flankingCount_eq_zero_iff _).mpr
    (baseKeywordsWithCounters_faceDown_hasFlanking_false g o hlki hfd)

/-- CR 613.1a,c / 122.1b / 702.25a: On a face-up non-LKI object, `baseKeywordsWithCounters` has
flanking if and only if its Layer-1 `baseCard` has flanking. -/
theorem baseKeywordsWithCounters_faceUp_hasFlanking (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasFlanking (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFlanking (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .flanking)
    CounterKind.grantedKeyword?_ne_flanking g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.25b: On a face-up non-LKI object, `baseKeywordsWithCounters` has
the exact `flankingCount` of its Layer-1 `baseCard`. -/
theorem baseKeywordsWithCounters_faceUp_flankingCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.flankingCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.flankingCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.flankingCount_merge, resolveProtectionKeywords_flankingCount,
    keywordCounterAbilities_flankingCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.flankingCount_applyTextChanges]

/-- CR 113.7a / 702.25a: `Game.hasFlanking` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasFlanking_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasFlanking o = KeywordAbility.hasFlanking o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .flanking) g o hlki

/-- CR 113.7a / 702.25a: `Game.hasFlanking` on `lkiEventObjectAsGameObject eo` recovers
`KeywordAbility.hasFlanking eo.keywords`. -/
theorem hasFlanking_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasFlanking (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasFlanking eo.keywords := by
  rw [hasFlanking_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasFlanking (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasFlanking kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasFlanking
      rw [KeywordAbility.hasSimple_push]
      change (KeywordAbility.hasSimple kws (.mechanic .flanking) || false) =
        KeywordAbility.hasSimple kws (.mechanic .flanking)
      exact Bool.or_false _
  have hch : KeywordAbility.hasFlanking
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords) =
      KeywordAbility.hasFlanking eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasFlanking_iff]
      have hnc : KeywordAbility.hasFlanking #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasFlanking
        rw [KeywordAbility.hasSimple_eq_any_list]
        rfl
      simp [hnc]
  change KeywordAbility.hasFlanking (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasFlanking eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 708.2a / 305.7 / 702.25a: `mkLayer6InitState` masks all base flanking when face down or
stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_hasFlanking (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasFlanking
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .flanking) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 708.2a / 305.7 / 702.25b: `mkLayer6InitState` yields `flankingCount = 0` when face down or
stripped by CR 305.7. -/
theorem mkLayer6InitState_masked_flankingCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.flankingCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
  (KeywordAbility.flankingCount_eq_zero_iff _).mpr
    (mkLayer6InitState_masked_hasFlanking mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 613.1a,c,f / 702.25a: `mkLayer6InitState` on a face-up unstripped object preserves base
flanking presence whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_hasFlanking (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasFlanking
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasFlanking bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .flanking) mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.25b: `mkLayer6InitState` on a face-up unstripped object preserves the
exact printed `flankingCount` (including multiple printed flanking instances) whenever keywords are
tracked. -/
theorem mkLayer6InitState_faceUp_flankingCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.flankingCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.flankingCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_flankingCount]
  split
  · rfl
  · exact KeywordAbility.flankingCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / 702.25a: `"loses all abilities"` (`AbilityRemoval.all`) removes all flanking. -/
theorem applyLayer6Removal_all_hasFlanking (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasFlanking (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .flanking) trackKw isOnBf st

/-- CR 613.1f / 702.25b: `"loses all abilities"` reduces `flankingCount` to `0`. -/
theorem applyLayer6Removal_all_flankingCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.flankingCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 :=
  (KeywordAbility.flankingCount_eq_zero_iff _).mpr
    (applyLayer6Removal_all_hasFlanking trackKw isOnBf st)

/-- CR 613.1f / 702.25a: `"loses indestructible"` leaves flanking presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasFlanking (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasFlanking (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasFlanking st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .flanking) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.25b: `"loses indestructible"` preserves exact `flankingCount`. -/
theorem applyLayer6Removal_loseIndestructible_flankingCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.flankingCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.flankingCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_flankingCount_eq]
    rfl
  · rfl

/-- CR 613.1f / 702.25a: `"loses [keywords]"` removes flanking whenever `Keyword.flanking ∈ ks`. -/
theorem applyLayer6Removal_loseFlanking_hasFlanking (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.flanking ∈ ks) :
    KeywordAbility.hasFlanking (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .flanking) isOnBf ks st hmem

/-- CR 613.1f / 702.25b: `"loses [keywords]"` zeroes `flankingCount` (removing every flanking
instance) whenever `Keyword.flanking ∈ ks`. -/
theorem applyLayer6Removal_loseFlanking_flankingCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.flanking ∈ ks) :
    KeywordAbility.flankingCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 :=
  (KeywordAbility.flankingCount_eq_zero_iff _).mpr
    (applyLayer6Removal_loseFlanking_hasFlanking isOnBf ks st hmem)

/-- CR 613.1f / 702.25a: `"loses [keywords]"` leaves flanking presence untouched whenever
`Keyword.flanking ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_flanking (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.flanking ∉ ks) :
    KeywordAbility.hasFlanking (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasFlanking st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .flanking) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.25b: `"loses [keywords]"` preserves exact `flankingCount` whenever
`Keyword.flanking ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_flankingCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.flanking ∉ ks) :
    KeywordAbility.flankingCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.flankingCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_flankingCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [Bool.not_eq_true', ← Array.any_toList] at hfalse
      have hex : ∃ r ∈ ks.toList,
          (match r, Keyword.flanking with
           | .hexproof none, .hexproof _ => true
           | .ward c1, .ward c2 => c1.items.isEmpty || c1 == c2
           | .outlast c1, .outlast c2 => c1.items.isEmpty || c1 == c2
           | .blitz c1, .blitz c2 => c1.items.isEmpty || c1 == c2
           | .reinforce n1? c1, .reinforce n2? c2 =>
             (n1?.isNone && c1.items.isEmpty) || (n1? == n2? && (c1.items.isEmpty || c1 == c2))
           | .transfigure c1, .transfigure c2 => c1.items.isEmpty || c1 == c2
           | .transmute c1, .transmute c2 => c1.items.isEmpty || c1 == c2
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
        have hsk : sk' = .mechanic .flanking :=
          (simpleKeyword_beq_iff sk' (.mechanic .flanking)).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? => cases q? <;> exact Bool.noConfusion hmatch
      | ward _ | outlast _ | blitz _ | reinforce _ _ | transfigure _ | transmute _ | entwine _
      | freerunning _ =>
        exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.25b: Layer-6 ability removals never increase `flankingCount`. -/
theorem applyLayer6Removal_flankingCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.flankingCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.flankingCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .flanking) trackKw isOnBf rem st

/-- CR 613.1f / 702.25a: Any Layer-6 entry whose `addKw` contains flanking grants flanking to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasFlanking_of_addFlanking (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasFlanking e.addKw = true) :
    KeywordAbility.hasFlanking (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .flanking) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.25b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` adds `e.addKw`'s `flankingCount` cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_flankingCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.flankingCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.flankingCount cur.kw + KeywordAbility.flankingCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.flankingCount_merge cur.kw e.addKw

/-- CR 101.2 / 613.1f / 702.25b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases `flankingCount`. -/
theorem finalizeLayer6State_flankingCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.flankingCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.flankingCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .flanking) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 101.2 / 613.1f / 702.25a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Flanking instance in `fin.kw` as a `flankingTrigger` in the finalized `triggers` array
(while stripping any flanking forbidden by `cantHaveKeywords`). -/
theorem finalizeLayer6State_full_flanking_triggers (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    Keyword.flanking ∈ fin.kw → KeywordAbility.flankingTrigger ∈ fin.triggers := by
  intro fin hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.flankingTrigger ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_flanking_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl hkw)))

/-- CR 702.25a–b / 613.1f: In `.full` mode, the number of `flankingTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.flankingCount fin.kw` (one separate
`flankingTrigger` per finalized Flanking instance). -/
theorem finalizeLayer6State_full_flankingTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.flankingCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isFlankingTrigger).size := by
  intro fin
  change KeywordAbility.flankingCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isFlankingTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isFlankingTrigger).size =
        (u.filter KeywordAbility.isFlankingTrigger).size +
          (v.filter KeywordAbility.isFlankingTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isFlankingTrigger =
        u.filter KeywordAbility.isFlankingTrigger ++
          v.filter KeywordAbility.isFlankingTrigger := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isFlankingTrigger, Array.size_replicate]
  omega

/-- CR 613.1f / 702.25a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasFlanking`. -/
theorem evalLayer6Fast_hasFlanking_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFlanking (g.evalLayer6Fast o).kw =
      KeywordAbility.hasFlanking (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasFlanking (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.25b: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.flankingCount`
over `.kw`. -/
theorem evalLayer6Fast_flankingCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.flankingCount (g.evalLayer6Fast o).kw =
      KeywordAbility.flankingCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.flankingCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.25a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Flanking triggers). -/
theorem triggeredAbilities_eq_evalLayer6_flanking (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.25a: `Game.snapshot g o` records the exact Layer-6 flanking presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasFlanking_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasFlanking (g.snapshot o).keywords =
      KeywordAbility.hasFlanking (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.25a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on flanking presence. -/
theorem snapshot_hasFlanking_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFlanking (g.snapshot o).keywords =
      KeywordAbility.hasFlanking (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasFlanking_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.25b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on keyword-array `flankingCount`. -/
theorem snapshot_flankingCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.flankingCount (g.snapshot o).keywords =
      KeywordAbility.flankingCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_flankingCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.25a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_flanking (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 702.25a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its Layer-6 flanking presence. -/
theorem hasFlanking_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.hasFlanking (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.hasFlanking (g.evalLayer6 o).kw := by
  rw [hasFlanking_lkiEventObjectAsGameObject, snapshot_hasFlanking_eq_evalLayer6]

end Game
end Mtg.Engine
