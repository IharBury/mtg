import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.91 Battle Cry AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesBattleCryLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.91 (Battle cry)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.91a** (AST, `MechanicKeyword.battleCry` / `SimpleKeyword.mechanic .battleCry` canonical
  Oracle name `"battle cry"` and parsing across lowercase/title/uppercase forms, `KeywordTag`
  matching and `hasTag` equivalence with `KeywordAbility.hasBattleCry`, exact
  `KeywordAbility.expand Keyword.battleCry` producing the sole `"Whenever this creature attacks,
  each other attacking creature gets +1/+0 until end of turn."` triggered ability
  `battleCryTrigger` with zero static/activated/special-action/additional-cost/alternative-cost/
  spell-instruction expansions, `usesLookBack = false` per CR 603.10, `isAttackTrigger = true` per
  CR 508.3a / 603.2d, `activeZones = #[.battlefield]` per CR 113.6, `interveningIf? = none` per
  CR 603.4, `effect.targets = .none` per CR 115.10a, `grouping = .perOccurrence` per CR 603.2c,
  `limit = .unlimited`, `isManaAbility = false` per CR 605.1b, `isManaSpentCastScry = false`,
  Layer-3 text-change invariance across `Keyword.battleCry`, `hasBattleCry`, and `battleCryCount`
  (plus empty text-change invariance on `battleCryTrigger`) per CR 612.2 / 613.1c, and
  `EventObject` / `staticLkiHasKeyword` / `viewHasKeywordWith` LKI consistency)
- **CR 702.91b** (cumulative multiplicity of multiple battle cry instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.battleCry` instance additively
  rather than deduplicating, `KeywordAbility.battleCryCount` exact additivity across `add`, `merge`,
  `mergeAll`, and `Array.replicate`, `KeywordAbility.expandAll` emitting one `battleCryTrigger` per
  `Keyword.battleCry` instance, and exact `expandedKeywordTriggers` bijection with
  `KeywordAbility.battleCryCount` across arbitrary keyword arrays)
- **CR 122.1b** (absence of battle cry keyword counters: `CounterKind.grantedKeyword?_ne_battleCry`,
  `keywordCounterAbilities_hasBattleCry_false`, and `keywordCounterAbilities_battleCryCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.91a–b / 702.178b / 708.2a**
  (CR 702.178b battlefield-only zone filter in `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down/stripped masking and
  face-up multiplicity preservation, `applyLayer6Removal` across `.all`, `.loseIndestructible`, and
  selective `.loseKeywords`, `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2
  `cantHaveKeywords` suppression and `.full`-mode trigger preservation, `evalLayer6Fast` vs.
  `evalLayer6` agreement on keywords, battle cry count, and triggered abilities, and
  `Game.snapshot` / `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesBattleCry`, which adds CR 702.91a–b trigger-pattern matching
(`BatchEventMask`, `patternCouldMatchMask`, `matchCombatPattern`, `matchAtomicPattern`,
`evalTriggerPred` on `.sameAs .this`), Declare Attackers firing across player, planeswalker, and
battle attack targets (CR 508.1m / 508.3a / 506.3 / 310.9b) while excluding entering-attacking
(`becameAttacking`, CR 508.3a) and non-`attackersDeclared` combat events (CR 506.4 / 509.1g–h / 509.3c),
unconditional firing (`triggerConditionHolds`, CR 603.4), CR 603.2d trigger doubling
(`extraTriggerCopies`, honoring attack-trigger doublers, event-agnostic permanent doublers, and
active `.extraTrigger` effects while excluding non-attack event doublers), CR 800.4d
departed-controller suppression (`enqueueWaitingTriggers`), Declare Attackers & combat reducers
(`applyCombatEvent`) and phased-out battlefield exclusion (CR 110.1 / 702.26b), resolution-time
affected-creature evaluation (`EvalExpr.evalObjects`, `resolveLiveObjects`, excluding `this` while
including every other phased-in attacking creature on the battlefield—including creatures that
entered attacking before resolution per CR 508.4 / 611.2c—even if the Battle cry source has left
the battlefield or phased out per CR 113.7a / 400.7 / 700.7 / 702.26b), trigger-resolution effect installation
(`execInstallEffect`, `pumpPermanent`), CR 611.2c post-resolution lock-in invariance, Layer 7c
additive `+1/+0` power-only P/T evaluation & multi-instance accumulation (CR 702.91b), Layer 7d
P/T-switch ordering (CR 613.4c–d), and CR 514.2 cleanup expiry.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- The CR 702.91a affected-creature expression `"each other attacking creature"` on the
battlefield. -/
def battleCryAffectedExpr : ObjectExpr :=
  .inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking])

/-- The CR 702.91a triggered ability expanded from `Battle cry`:
`"Whenever this creature attacks, each other attacking creature gets +1/+0 until end of turn."` -/
def battleCryTrigger : TriggeredAbility :=
  { word := .whenever
    pattern := .attacks (.sameAs .this)
    effect := {
      body := Instruction.pumpFixed battleCryAffectedExpr 1 0 } }

/-- True when `ks` contains any `Battle cry` keyword ability (CR 702.91a). -/
def hasBattleCry (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasSimple ks (.mechanic .battleCry)

/-- Number of `Battle cry` instances in `ks` (CR 702.91b cumulative multiplicity). -/
def battleCryCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countSimple ks (.mechanic .battleCry)

/-- Recognizer matching exclusively `KeywordAbility.battleCryTrigger` (used to establish an exact
bijection between `Keyword.battleCry` instances and expanded battle cry triggers across arbitrary
keyword arrays). -/
def isBattleCryTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever,
    .attacks (.sameAs .this) .any false 1 none false none,
    .perOccurrence, none, [.battlefield], .unlimited, [], [],
    .installEffect (.applyContinuous .untilEndOfTurn
      (.inZones { zones := #[.battlefield], owner := .any }
        (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]))
      (.modifyPT (.const 1) (.const 0))) => true
  | _, _, _, _, _, _, _, _, _ => false

theorem isBattleCryTrigger_battleCryTrigger :
    isBattleCryTrigger battleCryTrigger = true := rfl

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Battle cry` keyword ability in Layer 6 (CR 702.91a). -/
def hasBattleCry (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .battleCry)

/-- Number of `Battle cry` instances currently on `o` in Layer 6 keywords (CR 702.91b). -/
def battleCryCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.battleCryCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.battleCry` -/

private theorem list_countSimple_battleCry_filter_eq (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) (init : Nat) :
    (xs.filter p).foldl (fun n k => if k == Keyword.battleCry then n + 1 else n) init =
      if p Keyword.battleCry then
        xs.foldl (fun n k => if k == Keyword.battleCry then n + 1 else n) init
      else init := by
  induction xs generalizing init with
  | nil =>
    cases p Keyword.battleCry <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | true =>
      by_cases hk : k = Keyword.battleCry
      · subst hk
        have hbeq : (Keyword.battleCry == Keyword.battleCry) = true :=
          (keyword_beq_simple_iff Keyword.battleCry (.mechanic .battleCry)).mpr rfl
        simp only [List.foldl_cons, hp, hbeq, ↓reduceIte]
        have h := ih (init + 1)
        simpa [hp] using h
      · have hbeq : (k == Keyword.battleCry) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .battleCry)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | false =>
      by_cases hk : k = Keyword.battleCry
      · subst hk
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h := ih init
        simpa [hp] using h
      · have hbeq : (k == Keyword.battleCry) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .battleCry)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init

private theorem array_filter_battleCryCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.battleCryCount (ks.filter p) =
      if p Keyword.battleCry then KeywordAbility.battleCryCount ks else 0 := by
  unfold KeywordAbility.battleCryCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_filter, ← Array.foldl_toList]
  exact list_countSimple_battleCry_filter_eq p ks.toList 0

private theorem foldl_battleCryCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.battleCry then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.battleCry then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.battleCry) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

private theorem battleCryCount_append (a b : Array KeywordAbility) :
    KeywordAbility.battleCryCount (a ++ b) =
      KeywordAbility.battleCryCount a + KeywordAbility.battleCryCount b := by
  unfold KeywordAbility.battleCryCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append, ← Array.foldl_toList,
    ← Array.foldl_toList]
  exact foldl_battleCryCount_add_init b.toList _

/-! ### 1. CR 702.91a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer-3 Invariance -/

namespace MechanicKeyword

/-- CR 702.91a: Canonical Oracle text name of `MechanicKeyword.battleCry`. -/
theorem battleCry_oracleName : MechanicKeyword.battleCry.oracleName = "battle cry" := rfl

/-- CR 702.91a: `MechanicKeyword.battleCry` belongs to `MechanicKeyword.all`. -/
theorem battleCry_mem_all : MechanicKeyword.battleCry ∈ MechanicKeyword.all := by
  simp [MechanicKeyword.all]

/-- CR 702.91a: `MechanicKeyword.ofName?` parses `"battle cry"` to `some .battleCry`. -/
theorem battleCry_ofName? : MechanicKeyword.ofName? "battle cry" = some .battleCry := rfl

/-- CR 702.91b: Multiple instances of battle cry on the same creature trigger separately
(`MechanicKeyword.isCumulative = true`). -/
theorem battleCry_isCumulative : MechanicKeyword.battleCry.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.91a: Canonical Oracle text name of `SimpleKeyword.mechanic .battleCry`. -/
theorem battleCry_oracleName :
    (SimpleKeyword.mechanic .battleCry).oracleName = "battle cry" := rfl

/-- CR 702.91a: `SimpleKeyword.mechanic .battleCry` belongs to `SimpleKeyword.all`. -/
theorem battleCry_mem_all : SimpleKeyword.mechanic .battleCry ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all, MechanicKeyword.all]

/-- CR 702.91a: `SimpleKeyword.ofName?` parses `"battle cry"` to `some (.mechanic .battleCry)`. -/
theorem battleCry_ofName? :
    SimpleKeyword.ofName? "battle cry" = some (.mechanic .battleCry) := by
  unfold SimpleKeyword.ofName?
  have htr : "battle cry".trimAscii.copy = "battle cry" :=
    trimAscii_copy_eq_self_of_ends_non_ws "battle cry" (by decide) (by decide)
  have hlow : "battle cry".map Char.toLower = "battle cry" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.91a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Battle cry"` to
`some (.mechanic .battleCry)`. -/
theorem battleCry_ofName?_title :
    SimpleKeyword.ofName? "Battle cry" = some (.mechanic .battleCry) := by
  unfold SimpleKeyword.ofName?
  have htr : "Battle cry".trimAscii.copy = "Battle cry" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Battle cry" (by decide) (by decide)
  have hlow : "Battle cry".map Char.toLower = "battle cry" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.91b: Multiple instances of battle cry on the same creature trigger separately
(`SimpleKeyword.isCumulative = true`). -/
theorem battleCry_isCumulative : (SimpleKeyword.mechanic .battleCry).isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.91a: Layer-3 text-changing effects leave `Keyword.battleCry`
unchanged. -/
theorem applyTextChanges_battleCry (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.battleCry = Keyword.battleCry :=
  applyTextChanges_simple (.mechanic .battleCry) tcs

/-- CR 612.2 / 613.1c / 702.91a: Empty Layer-3 text-change list leaves `battleCryTrigger`
unchanged. -/
theorem applyTextChanges_empty_battleCryTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.battleCryTrigger =
      KeywordAbility.battleCryTrigger := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.91b: `Keyword.battleCry` is cumulative (`isCumulative = true`). -/
theorem battleCry_isCumulative : Keyword.battleCry.isCumulative = true := rfl

/-- CR 702.91a: `KeywordAbility.ofSimpleName?` parses lowercase `"battle cry"` to
`some Keyword.battleCry`. -/
theorem ofSimpleName?_battleCry :
    KeywordAbility.ofSimpleName? "battle cry" = some Keyword.battleCry := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "battle cry".trimAscii.copy = "battle cry" :=
    trimAscii_copy_eq_self_of_ends_non_ws "battle cry" (by decide) (by decide)
  have hlow : "battle cry".map Char.toLower = "battle cry" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.battleCry_ofName?]
  rfl

/-- CR 702.91a: `KeywordAbility.ofSimpleName?` parses title-case `"Battle cry"` to
`some Keyword.battleCry`. -/
theorem ofSimpleName?_battleCry_title :
    KeywordAbility.ofSimpleName? "Battle cry" = some Keyword.battleCry := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Battle cry".trimAscii.copy = "Battle cry" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Battle cry" (by decide) (by decide)
  have hlow : "Battle cry".map Char.toLower = "battle cry" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.battleCry_ofName?]
  rfl

/-- CR 702.91a: `KeywordAbility.ofSimpleName?` parses uppercase `"BATTLE CRY"` to
`some Keyword.battleCry`. -/
theorem ofSimpleName?_battleCry_upper :
    KeywordAbility.ofSimpleName? "BATTLE CRY" = some Keyword.battleCry := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "BATTLE CRY".trimAscii.copy = "BATTLE CRY" :=
    trimAscii_copy_eq_self_of_ends_non_ws "BATTLE CRY" (by decide) (by decide)
  have hlow : "BATTLE CRY".map Char.toLower = "battle cry" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.battleCry_ofName?]
  rfl

/-- CR 702.91a: `Keyword.battleCry` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .battleCry`. -/
theorem matchesTag_battleCry_simple_iff (sk : SimpleKeyword) :
    Keyword.battleCry.matchesTag (.simple sk) = true ↔ sk = .mechanic .battleCry :=
  matchesTag_simple_simple_iff (.mechanic .battleCry) sk

/-- CR 702.91a: `Keyword.battleCry` never matches any parameterized keyword tag. -/
theorem matchesTag_battleCry_param (pt : ParamKeywordTag) :
    Keyword.battleCry.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .battleCry) (by decide) pt

/-- CR 702.91a: A `KeywordAbility` matches `KeywordTag.simple (.mechanic .battleCry)` if and only if
it is `Keyword.battleCry`. -/
theorem matchesTag_eq_simple_battleCry_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .battleCry)) = true ↔ kw = Keyword.battleCry := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .battleCry) = true ↔
      KeywordAbility.simple sk = Keyword.battleCry
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.91a: `KeywordAbility.hasTag ks (.simple (.mechanic .battleCry))` agrees identically with
`KeywordAbility.hasBattleCry ks`. -/
theorem hasTag_battleCry_eq_hasBattleCry (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .battleCry)) =
      KeywordAbility.hasBattleCry ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag KeywordAbility.hasBattleCry
  rw [← Array.any_toList, List.any_eq_true, hasSimple_iff_mem]
  constructor
  · rintro ⟨k, hk, hm⟩
    rw [(matchesTag_eq_simple_battleCry_iff k).mp hm] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨Keyword.battleCry, Array.mem_toList_iff.mpr hmem,
      (matchesTag_eq_simple_battleCry_iff Keyword.battleCry).mpr rfl⟩

/-- CR 702.91a: `KeywordAbility.expand Keyword.battleCry` expands purely to the sole
`"Whenever this creature attacks, each other attacking creature gets +1/+0 until end of turn."`
triggered ability `battleCryTrigger`, with zero static, activated, special-action, additional-cost,
alternative-cost, or spell-instruction components. -/
theorem expand_battleCry :
    KeywordAbility.expand Keyword.battleCry =
      { triggeredAbilities := #[KeywordAbility.battleCryTrigger] } := rfl

/-- CR 702.91a: Component projection of `KeywordAbility.expand Keyword.battleCry`. -/
theorem expand_battleCry_components :
    (KeywordAbility.expand Keyword.battleCry).triggeredAbilities = #[KeywordAbility.battleCryTrigger] ∧
    (KeywordAbility.expand Keyword.battleCry).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.battleCry).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.battleCry).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.battleCry).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.battleCry).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.battleCry).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.91a / 113.6 / 115.10a / 508.3a / 603.2c–d / 603.4 / 603.10 / 605.1b: Exact structural
fields of `KeywordAbility.battleCryTrigger` — `.whenever`, `.attacks (.sameAs .this)`,
non-look-back, attack trigger (`isAttackTrigger = true`), `.perOccurrence` grouping, no
intervening-if, battlefield-only `activeZones`, `.unlimited` per-turn limit, not a mana ability,
not a mana-spent-cast scry trigger, untargeted (`TargetSpec.none`), and `+1/+0` until end of turn
on `battleCryAffectedExpr` (each other attacking creature on the battlefield). -/
theorem battleCryTrigger_fields :
    battleCryTrigger.word = .whenever ∧
    battleCryTrigger.pattern = .attacks (.sameAs .this) ∧
    battleCryTrigger.pattern.usesLookBack = false ∧
    battleCryTrigger.pattern.isAttackTrigger = true ∧
    battleCryTrigger.grouping = .perOccurrence ∧
    battleCryTrigger.interveningIf? = none ∧
    battleCryTrigger.activeZones = #[.battlefield] ∧
    battleCryTrigger.limit = .unlimited ∧
    battleCryTrigger.isManaAbility = false ∧
    battleCryTrigger.isManaSpentCastScry = false ∧
    battleCryTrigger.effect.targets = .none ∧
    battleCryTrigger.effect.body = Instruction.pumpFixed battleCryAffectedExpr 1 0 := by
  have hmana : battleCryTrigger.isManaAbility = false := by
    simp [battleCryTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.91a: Layer-3 text-changing effects neither add nor remove battle cry
from any keyword array. -/
theorem hasBattleCry_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasBattleCry (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasBattleCry ks :=
  hasSimple_applyTextChanges (.mechanic .battleCry) tcs ks

/-- CR 612.2 / 613.1c / 702.91a–b: Layer-3 text-changing effects preserve the exact number of
battle cry instances in any keyword array. -/
theorem battleCryCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.battleCryCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.battleCryCount ks :=
  countSimple_applyTextChanges (.mechanic .battleCry) tcs ks

/-! ### 2. CR 702.91b — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.battleCryCount ks` is definitionally
`KeywordAbility.countSimple ks (.mechanic .battleCry)`. -/
theorem battleCryCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.battleCryCount ks = KeywordAbility.countSimple ks (.mechanic .battleCry) := rfl

/-- `KeywordAbility.hasBattleCry ks = true` if and only if `Keyword.battleCry ∈ ks`. -/
theorem hasBattleCry_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasBattleCry ks = true ↔ Keyword.battleCry ∈ ks :=
  hasSimple_iff_mem (.mechanic .battleCry) ks

/-- `0 < KeywordAbility.battleCryCount ks` if and only if `KeywordAbility.hasBattleCry ks = true`. -/
theorem battleCryCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.battleCryCount ks ↔ KeywordAbility.hasBattleCry ks = true :=
  countSimple_pos_iff (.mechanic .battleCry) ks

/-- `KeywordAbility.battleCryCount ks = 0` if and only if `KeywordAbility.hasBattleCry ks = false`. -/
theorem battleCryCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.battleCryCount ks = 0 ↔ KeywordAbility.hasBattleCry ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasBattleCry ks with
    | false => rfl
    | true =>
      have hpos := (battleCryCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple (.mechanic .battleCry)

/-- CR 702.91b: Adding `Keyword.battleCry` always appends a new instance (never deduplicating). -/
theorem add_battleCry (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.battleCry = ks.push Keyword.battleCry := rfl

/-- CR 702.91b: Adding `Keyword.battleCry` increments `battleCryCount` by exactly `1`, even when
`ks` already contains one or more battle cry instances. -/
theorem battleCryCount_add_battleCry (ks : Array KeywordAbility) :
    KeywordAbility.battleCryCount (KeywordAbility.add ks Keyword.battleCry) =
      KeywordAbility.battleCryCount ks + 1 := by
  rw [add_battleCry, battleCryCount_eq_countSimple, countSimple_push]
  rfl

/-- CR 702.91b: `KeywordAbility.add ks k` increases `battleCryCount` by `1` when
`k = Keyword.battleCry` and leaves `battleCryCount` unchanged for every other keyword `k`. -/
theorem battleCryCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.battleCryCount (KeywordAbility.add ks k) =
      KeywordAbility.battleCryCount ks + (if k == Keyword.battleCry then 1 else 0) := by
  by_cases hk : k = Keyword.battleCry
  · subst hk
    rw [battleCryCount_add_battleCry]
    rfl
  · have hbeq : (k == KeywordAbility.simple (.mechanic .battleCry)) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .battleCry)).mp h)
    have hbeq' : (k == Keyword.battleCry) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · rw [battleCryCount_eq_countSimple, countSimple_push, hbeq]
      rfl
    · rfl

/-- CR 702.91b: Merging two battle cry arrays retains both instances rather than deduplicating. -/
theorem merge_battleCry_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.battleCry] #[Keyword.battleCry] =
      #[Keyword.battleCry, Keyword.battleCry] := rfl

/-- CR 702.91b: `KeywordAbility.merge` sums `battleCryCount` additively across both arrays. -/
theorem battleCryCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.battleCryCount (KeywordAbility.merge a b) =
      KeywordAbility.battleCryCount a + KeywordAbility.battleCryCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.battleCryCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.battleCryCount acc +
          xs.foldl (fun n k => if k == Keyword.battleCry then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), battleCryCount_add]
      rw [foldl_battleCryCount_add_init rest (if k == Keyword.battleCry then 1 else 0)]
      cases (k == Keyword.battleCry) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.battleCryCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.91a: `KeywordAbility.merge a b` has battle cry if and only if `a` or `b` has battle cry. -/
theorem merge_hasBattleCry_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasBattleCry (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasBattleCry a = true ∨ KeywordAbility.hasBattleCry b = true :=
  merge_hasSimple_iff (.mechanic .battleCry) a b

/-- CR 702.91b: `KeywordAbility.mergeAll` sums `battleCryCount` additively across all arrays. -/
theorem battleCryCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.battleCryCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.battleCryCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.battleCryCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.battleCryCount ks)
          (KeywordAbility.battleCryCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), battleCryCount_merge]
  exact h kss.toList #[]

/-- CR 702.91a: `KeywordAbility.mergeAll kss` has battle cry if and only if at least one member
array has battle cry. -/
theorem mergeAll_hasBattleCry_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasBattleCry (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasBattleCry ks = true :=
  mergeAll_hasSimple_iff (.mechanic .battleCry) kss

/-- CR 702.91b: `Array.replicate k Keyword.battleCry` has exact `battleCryCount = k`. -/
theorem battleCryCount_replicate (k : Nat) :
    KeywordAbility.battleCryCount (Array.replicate k Keyword.battleCry) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.battleCry =
        (Array.replicate n Keyword.battleCry).push Keyword.battleCry := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, battleCryCount_eq_countSimple, countSimple_push]
    change KeywordAbility.battleCryCount (Array.replicate n Keyword.battleCry) + 1 = n + 1
    rw [ih]

/-- CR 702.91a–b: `KeywordAbility.expandAll` on `k` battle cry instances produces exactly `k`
independent copies of `battleCryTrigger` and zero non-trigger components. -/
theorem expandAll_battleCry_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.battleCry) =
      { triggeredAbilities := Array.replicate k KeywordAbility.battleCryTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.battleCry)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.battleCryTrigger } by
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
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.battleCry) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.battleCryTrigger] } := by
      simp [ExpandedKeyword.merge, expand_battleCry]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 113.7a / 702.91a: `EventObject.hasSimpleKeyword (.mechanic .battleCry)` agrees with
`KeywordAbility.hasBattleCry eo.keywords`. -/
theorem hasSimpleKeyword_battleCry_eq_hasBattleCry (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .battleCry) = KeywordAbility.hasBattleCry eo.keywords := rfl

/-- CR 113.7a / 702.91a: `EventObject.hasSimpleKeyword (.mechanic .battleCry)` holds if and only if
`Keyword.battleCry ∈ eo.keywords`. -/
theorem hasSimpleKeyword_battleCry_iff (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .battleCry) = true ↔ Keyword.battleCry ∈ eo.keywords :=
  KeywordAbility.hasBattleCry_iff_mem eo.keywords

end EventObject

namespace Game

/-- CR 113.7a / 702.91a: `staticLkiHasKeyword` for the battle cry keyword tag checks
`KeywordAbility.hasBattleCry target.printed.keywords`. -/
theorem staticLkiHasKeyword_battleCry (target : GameObject) :
    staticLkiHasKeyword target (.simple (.mechanic .battleCry)) =
      KeywordAbility.hasBattleCry target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_battleCry_eq_hasBattleCry]
  cases KeywordAbility.hasBattleCry target.printed.keywords <;> rfl

end Game

namespace EvalExpr

/-- CR 113.7a / 702.91a: `viewHasKeywordWith` on an LKI `EventObject` checks
`KeywordAbility.hasBattleCry eo.keywords`. -/
theorem viewHasKeywordWith_lki_battleCry (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple (.mechanic .battleCry)) =
      KeywordAbility.hasBattleCry eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_battleCry_eq_hasBattleCry]
  cases KeywordAbility.hasBattleCry eo.keywords <;> rfl

/-- CR 113.7a / 702.91a: `viewHasKeywordWith` on a live LKI-snapshot `GameObject` checks
`KeywordAbility.hasBattleCry o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_battleCry (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple (.mechanic .battleCry)) =
      KeywordAbility.hasBattleCry o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_battleCry o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of Battle Cry Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants battle cry (battle cry is not in the CR 122.1b list of
keyword counters). -/
theorem grantedKeyword?_ne_battleCry (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.battleCry := by
  cases k <;> simp [CounterKind.grantedKeyword?, Keyword.battleCry]

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant battle cry. -/
theorem keywordCounterAbilities_hasBattleCry_false (o : GameObject) :
    KeywordAbility.hasBattleCry (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .battleCry)
    CounterKind.grantedKeyword?_ne_battleCry o

/-- CR 122.1b: Keyword counters contribute `0` battle cry instances. -/
theorem keywordCounterAbilities_battleCryCount_zero (o : GameObject) :
    KeywordAbility.battleCryCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .battleCry)
    CounterKind.grantedKeyword?_ne_battleCry o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.91a–b / 702.178b / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / 702.91a / 702.178b: Battle cry functions exclusively on the battlefield (so
off-battlefield `Max speed —` or non-battlefield zone filters never activate battle cry outside
the battlefield). -/
theorem keywordFunctionsInZone_battleCry (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.battleCry = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.91a: `expandedKeywordTriggers` expands a single `Battle cry` instance into its
`KeywordAbility.expand` declare-attackers triggered ability. -/
theorem expandedKeywordTriggers_battleCry_singleton :
    expandedKeywordTriggers #[Keyword.battleCry] =
      (KeywordAbility.expand Keyword.battleCry).triggeredAbilities := rfl

/-- CR 702.91b: `expandedKeywordTriggers` preserves multiplicity for multiple `Battle cry`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_battleCry_pair :
    expandedKeywordTriggers #[Keyword.battleCry, Keyword.battleCry] =
      (KeywordAbility.expand Keyword.battleCry).triggeredAbilities ++
        (KeywordAbility.expand Keyword.battleCry).triggeredAbilities := rfl

private def expandKwTrigStepBc (acc : Array TriggeredAbility) (k : KeywordAbility) :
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

private theorem expandedKeywordTriggers_eq_foldl_bc (ks : Array KeywordAbility) :
    expandedKeywordTriggers ks = ks.foldl expandKwTrigStepBc #[] := rfl

private theorem expandKwTrigStepBc_append (a b : Array TriggeredAbility) (k : KeywordAbility) :
    expandKwTrigStepBc (a ++ b) k = a ++ expandKwTrigStepBc b k := by
  unfold expandKwTrigStepBc
  split <;> simp [Array.append_assoc]

private theorem expandedKeywordTriggers_foldl_shift_bc (xs : List KeywordAbility)
    (acc : Array TriggeredAbility) :
    xs.foldl expandKwTrigStepBc acc = acc ++ xs.foldl expandKwTrigStepBc #[] := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (expandKwTrigStepBc #[] k)]
    have hstep : expandKwTrigStepBc acc k = acc ++ expandKwTrigStepBc #[] k := by
      simpa using expandKwTrigStepBc_append acc #[] k
    rw [hstep, Array.append_assoc]

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_bc (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b := by
  rw [expandedKeywordTriggers_eq_foldl_bc, expandedKeywordTriggers_eq_foldl_bc,
    expandedKeywordTriggers_eq_foldl_bc, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  exact expandedKeywordTriggers_foldl_shift_bc b.toList _

/-- CR 702.91a–b: Pushing `Keyword.battleCry` onto `ks` appends `battleCryTrigger` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_battleCry (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.battleCry) =
      (expandedKeywordTriggers ks).push KeywordAbility.battleCryTrigger := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_bc,
    expandedKeywordTriggers_battleCry_singleton, KeywordAbility.expand_battleCry]
  rfl

/-- CR 702.91b: `expandedKeywordTriggers` on `k` instances of `Keyword.battleCry` produces exactly
`k` copies of `battleCryTrigger`. -/
theorem expandedKeywordTriggers_battleCry_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.battleCry) =
      Array.replicate k KeywordAbility.battleCryTrigger := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_battleCry, ih, Array.replicate_succ]

private theorem expand_nonBattleCry_isBattleCryTrigger_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.battleCry) :
    (KeywordAbility.expand k).triggeredAbilities.filter KeywordAbility.isBattleCryTrigger = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk with
      | battleCry => exact absurd rfl hnon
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

private theorem expandKwTrigStepBc_filter_nonBattleCry_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.battleCry) :
    (expandKwTrigStepBc #[] k).filter KeywordAbility.isBattleCryTrigger = #[] := by
  have h : expandKwTrigStepBc #[] k = #[] ∨
      expandKwTrigStepBc #[] k = (KeywordAbility.expand k).triggeredAbilities := by
    unfold expandKwTrigStepBc
    split <;> first | exact Or.inl rfl | exact Or.inr Array.empty_append
  rcases h with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; exact expand_nonBattleCry_isBattleCryTrigger_empty k hnon

/-- CR 702.91a–b: Across ANY keyword array `ks` (containing Battle cry alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `isBattleCryTrigger` yields exactly
`Array.replicate (KeywordAbility.battleCryCount ks) KeywordAbility.battleCryTrigger` — proving an
exact multiplicity-preserving bijection with zero spurious battle cry triggers from other
keywords. -/
theorem expandedKeywordTriggers_filter_isBattleCryTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isBattleCryTrigger =
      Array.replicate (KeywordAbility.battleCryCount ks) KeywordAbility.battleCryTrigger := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filter KeywordAbility.isBattleCryTrigger =
        Array.replicate (KeywordAbility.battleCryCount xs.toArray) KeywordAbility.battleCryTrigger by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_bc, battleCryCount_append]
    have hfApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filter KeywordAbility.isBattleCryTrigger =
          u.filter KeywordAbility.isBattleCryTrigger ++
            v.filter KeywordAbility.isBattleCryTrigger := fun u v => by
      apply Array.ext'
      simp
    rw [hfApp, ih]
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStepBc #[] k := by
      rw [expandedKeywordTriggers_eq_foldl_bc]
      rfl
    rw [hsingle]
    by_cases hbc : k = Keyword.battleCry
    · subst hbc
      have h1 : expandKwTrigStepBc #[] Keyword.battleCry = #[KeywordAbility.battleCryTrigger] := rfl
      have hc1 : KeywordAbility.battleCryCount #[Keyword.battleCry] = 1 := rfl
      rw [h1, hc1]
      apply Array.ext'
      rw [Array.toList_append, Array.toList_filter, Array.toList_replicate, Array.toList_replicate,
        Nat.add_comm 1, List.replicate_succ]
      change List.filter KeywordAbility.isBattleCryTrigger [KeywordAbility.battleCryTrigger] ++ _ = _
      rw [List.filter_cons, KeywordAbility.isBattleCryTrigger_battleCryTrigger]
      rfl
    · have h0 := expandKwTrigStepBc_filter_nonBattleCry_empty k hbc
      have hc0 : KeywordAbility.battleCryCount #[k] = 0 := by
        apply (KeywordAbility.battleCryCount_eq_zero_iff _).mpr
        apply Bool.eq_false_iff.mpr
        intro hhas
        have hmem := (KeywordAbility.hasBattleCry_iff_mem #[k]).mp hhas
        simp at hmem
        exact hbc hmem.symm
      rw [h0, hc0, Nat.zero_add, Array.empty_append]

/-- CR 702.91a: If `Keyword.battleCry ∈ ks`, then
`KeywordAbility.battleCryTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_battleCry_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.battleCry ∈ ks) :
    KeywordAbility.battleCryTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.battleCryCount ks :=
    (KeywordAbility.battleCryCount_pos_iff ks).mpr ((KeywordAbility.hasBattleCry_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.battleCryTrigger ∈
      Array.replicate (KeywordAbility.battleCryCount ks) KeywordAbility.battleCryTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isBattleCryTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

/-- CR 613.1f / 702.91a: Resolving dynamic protection placeholders neither adds nor removes
battle cry. -/
theorem resolveProtectionKeywords_hasBattleCry (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasBattleCry (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasBattleCry ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .battleCry) src ks isLki

/-- CR 613.1f / 702.91b: Resolving dynamic protection placeholders preserves exact
`battleCryCount`. -/
theorem resolveProtectionKeywords_battleCryCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.battleCryCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.battleCryCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .battleCry) src ks isLki

/-- CR 113.7a / 702.91a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
battle cry presence. -/
theorem baseKeywordsWithCounters_lki_hasBattleCry (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasBattleCry (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasBattleCry o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .battleCry) g o hlki

/-- CR 113.7a / 702.91b: `baseKeywordsWithCounters` on an LKI snapshot preserves its exact
`battleCryCount`. -/
theorem baseKeywordsWithCounters_lki_battleCryCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.battleCryCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.battleCryCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_battleCryCount o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.91a: A face-down masked non-LKI permanent has no base battle cry
(printed battle cry is hidden face down, and no keyword counter grants battle cry). -/
theorem baseKeywordsWithCounters_faceDown_hasBattleCry_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasBattleCry (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .battleCry)
    CounterKind.grantedKeyword?_ne_battleCry g o hlki hfd

/-- CR 708.2a / 122.1b / 702.91b: A face-down masked non-LKI permanent has base
`battleCryCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_battleCryCount_zero (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.battleCryCount (g.baseKeywordsWithCounters o) = 0 :=
  (KeywordAbility.battleCryCount_eq_zero_iff _).mpr
    (baseKeywordsWithCounters_faceDown_hasBattleCry_false g o hlki hfd)

/-- CR 613.1a,c / 122.1b / 702.91a: On a face-up non-LKI object, `baseKeywordsWithCounters` has
battle cry if and only if its Layer-1 `baseCard` has battle cry. -/
theorem baseKeywordsWithCounters_faceUp_hasBattleCry (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasBattleCry (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasBattleCry (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .battleCry)
    CounterKind.grantedKeyword?_ne_battleCry g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.91b: On a face-up non-LKI object, `baseKeywordsWithCounters` has
the exact `battleCryCount` of its Layer-1 `baseCard`. -/
theorem baseKeywordsWithCounters_faceUp_battleCryCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.battleCryCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.battleCryCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.battleCryCount_merge, resolveProtectionKeywords_battleCryCount,
    keywordCounterAbilities_battleCryCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.battleCryCount_applyTextChanges]

/-- CR 113.7a / 702.91a: `Game.hasBattleCry` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasBattleCry_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasBattleCry o = KeywordAbility.hasBattleCry o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .battleCry) g o hlki

/-- CR 113.7a / 702.91a: `Game.hasBattleCry` on `lkiEventObjectAsGameObject eo` recovers
`KeywordAbility.hasBattleCry eo.keywords`. -/
theorem hasBattleCry_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasBattleCry (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasBattleCry eo.keywords := by
  rw [hasBattleCry_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasBattleCry (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasBattleCry kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasBattleCry
      rw [KeywordAbility.hasSimple_push]
      change (KeywordAbility.hasSimple kws (.mechanic .battleCry) || false) =
        KeywordAbility.hasSimple kws (.mechanic .battleCry)
      exact Bool.or_false _
  have hch : KeywordAbility.hasBattleCry
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords) =
      KeywordAbility.hasBattleCry eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasBattleCry_iff]
      have hnc : KeywordAbility.hasBattleCry #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasBattleCry
        rw [KeywordAbility.hasSimple_eq_any_list]
        rfl
      simp [hnc]
  change KeywordAbility.hasBattleCry (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasBattleCry eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 708.2a / 305.7 / 702.91a: `mkLayer6InitState` masks all base battle cry when face down or
stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_hasBattleCry (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasBattleCry
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .battleCry) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 708.2a / 305.7 / 702.91b: `mkLayer6InitState` yields `battleCryCount = 0` when face down
or stripped by CR 305.7. -/
theorem mkLayer6InitState_masked_battleCryCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.battleCryCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
  (KeywordAbility.battleCryCount_eq_zero_iff _).mpr
    (mkLayer6InitState_masked_hasBattleCry mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 613.1a,c,f / 702.91a: `mkLayer6InitState` on a face-up unstripped object preserves base
battle cry presence whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_hasBattleCry (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasBattleCry
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasBattleCry bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .battleCry) mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.91b: `mkLayer6InitState` on a face-up unstripped object preserves the
exact printed `battleCryCount` (including multiple printed battle cry instances) whenever keywords
are tracked. -/
theorem mkLayer6InitState_faceUp_battleCryCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.battleCryCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.battleCryCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_battleCryCount]
  split
  · rfl
  · exact KeywordAbility.battleCryCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / 702.91a: `"loses all abilities"` (`AbilityRemoval.all`) removes all battle cry. -/
theorem applyLayer6Removal_all_hasBattleCry (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasBattleCry (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .battleCry) trackKw isOnBf st

/-- CR 613.1f / 702.91b: `"loses all abilities"` reduces `battleCryCount` to `0`. -/
theorem applyLayer6Removal_all_battleCryCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.battleCryCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 :=
  (KeywordAbility.battleCryCount_eq_zero_iff _).mpr
    (applyLayer6Removal_all_hasBattleCry trackKw isOnBf st)

/-- CR 613.1f / 702.91a: `"loses indestructible"` leaves battle cry presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasBattleCry (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasBattleCry (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasBattleCry st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .battleCry) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.91b: `"loses indestructible"` preserves exact `battleCryCount`. -/
theorem applyLayer6Removal_loseIndestructible_battleCryCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.battleCryCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.battleCryCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_battleCryCount_eq]
    rfl
  · rfl

/-- CR 613.1f / 702.91a: `"loses [keywords]"` removes battle cry whenever `Keyword.battleCry ∈ ks`. -/
theorem applyLayer6Removal_loseBattleCry_hasBattleCry (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.battleCry ∈ ks) :
    KeywordAbility.hasBattleCry (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .battleCry) isOnBf ks st hmem

/-- CR 613.1f / 702.91b: `"loses [keywords]"` zeroes `battleCryCount` (removing every battle cry
instance) whenever `Keyword.battleCry ∈ ks`. -/
theorem applyLayer6Removal_loseBattleCry_battleCryCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.battleCry ∈ ks) :
    KeywordAbility.battleCryCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 :=
  (KeywordAbility.battleCryCount_eq_zero_iff _).mpr
    (applyLayer6Removal_loseBattleCry_hasBattleCry isOnBf ks st hmem)

/-- CR 613.1f / 702.91a: `"loses [keywords]"` leaves battle cry presence untouched whenever
`Keyword.battleCry ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_battleCry (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.battleCry ∉ ks) :
    KeywordAbility.hasBattleCry (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasBattleCry st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .battleCry) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.91b: `"loses [keywords]"` preserves exact `battleCryCount` whenever
`Keyword.battleCry ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_battleCryCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.battleCry ∉ ks) :
    KeywordAbility.battleCryCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.battleCryCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_battleCryCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [Bool.not_eq_true', ← Array.any_toList] at hfalse
      have hex : ∃ r ∈ ks.toList,
          (match r, Keyword.battleCry with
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
        have hsk : sk' = .mechanic .battleCry :=
          (simpleKeyword_beq_iff sk' (.mechanic .battleCry)).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? => cases q? <;> exact Bool.noConfusion hmatch
      | ward _ | outlast _ | blitz _ | reinforce _ _ | transfigure _ | transmute _ | scavenge _ | entwine _
      | freerunning _ =>
        exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.91b: Layer-6 ability removals never increase `battleCryCount`. -/
theorem applyLayer6Removal_battleCryCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.battleCryCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.battleCryCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .battleCry) trackKw isOnBf rem st

/-- CR 613.1f / 702.91a: Any Layer-6 entry whose `addKw` contains battle cry grants battle cry to
the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasBattleCry_of_addBattleCry (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasBattleCry e.addKw = true) :
    KeywordAbility.hasBattleCry (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .battleCry) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.91b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` adds `e.addKw`'s `battleCryCount` cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_battleCryCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.battleCryCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.battleCryCount cur.kw + KeywordAbility.battleCryCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.battleCryCount_merge cur.kw e.addKw

/-- CR 101.2 / 613.1f / 702.91b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases `battleCryCount`. -/
theorem finalizeLayer6State_battleCryCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.battleCryCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.battleCryCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .battleCry) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 101.2 / 613.1f / 702.91a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Battle cry instance in `fin.kw` as a `battleCryTrigger` in the finalized `triggers`
array (while stripping any battle cry forbidden by `cantHaveKeywords`). -/
theorem finalizeLayer6State_full_battleCry_triggers (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    Keyword.battleCry ∈ fin.kw → KeywordAbility.battleCryTrigger ∈ fin.triggers := by
  intro fin hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.battleCryTrigger ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_battleCry_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl hkw)))

/-- CR 702.91a–b / 613.1f: In `.full` mode, the number of `battleCryTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.battleCryCount fin.kw` (one separate
`battleCryTrigger` per finalized Battle cry instance). -/
theorem finalizeLayer6State_full_battleCryTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.battleCryCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isBattleCryTrigger).size := by
  intro fin
  change KeywordAbility.battleCryCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isBattleCryTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isBattleCryTrigger).size =
        (u.filter KeywordAbility.isBattleCryTrigger).size +
          (v.filter KeywordAbility.isBattleCryTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isBattleCryTrigger =
        u.filter KeywordAbility.isBattleCryTrigger ++
          v.filter KeywordAbility.isBattleCryTrigger := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isBattleCryTrigger, Array.size_replicate]
  omega

/-- CR 613.1f / 702.91a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasBattleCry`. -/
theorem evalLayer6Fast_hasBattleCry_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasBattleCry (g.evalLayer6Fast o).kw =
      KeywordAbility.hasBattleCry (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasBattleCry (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.91b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.battleCryCount` over `.kw`. -/
theorem evalLayer6Fast_battleCryCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.battleCryCount (g.evalLayer6Fast o).kw =
      KeywordAbility.battleCryCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.battleCryCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.91a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Battle cry triggers). -/
theorem triggeredAbilities_eq_evalLayer6_battleCry (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.91a: `Game.snapshot g o` records the exact Layer-6 battle cry presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasBattleCry_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasBattleCry (g.snapshot o).keywords =
      KeywordAbility.hasBattleCry (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.91a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on battle cry presence. -/
theorem snapshot_hasBattleCry_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasBattleCry (g.snapshot o).keywords =
      KeywordAbility.hasBattleCry (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasBattleCry_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.91b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on keyword-array `battleCryCount`. -/
theorem snapshot_battleCryCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.battleCryCount (g.snapshot o).keywords =
      KeywordAbility.battleCryCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_battleCryCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.91a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_battleCry (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 702.91a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its Layer-6 battle cry presence. -/
theorem hasBattleCry_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.hasBattleCry (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.hasBattleCry (g.evalLayer6 o).kw := by
  rw [hasBattleCry_lkiEventObjectAsGameObject, snapshot_hasBattleCry_eq_evalLayer6]

end Game
end Mtg.Engine
