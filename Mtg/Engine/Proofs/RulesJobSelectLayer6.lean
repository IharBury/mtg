import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.182 Job Select AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesJobSelectLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.182 (Job select)** (sole subrule **CR 702.182a**; `Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.182a** (AST, `MechanicKeyword.jobSelect` / `SimpleKeyword.mechanic .jobSelect` canonical
  Oracle name `"job select"` and parsing across lowercase/title/uppercase forms, `KeywordTag`
  matching and `hasTag` equivalence with `KeywordAbility.hasJobSelect`, exact
  `KeywordAbility.expand Keyword.jobSelect` producing the sole `"When this Equipment enters, create
  a 1/1 colorless Hero creature token, then attach this Equipment to it."` triggered ability
  `jobSelectTrigger` with zero static/activated/special-action/additional-cost/alternative-cost/
  spell-instruction expansions, `usesLookBack = false` per CR 603.10, `isAttackTrigger = false`,
  `activeZones = #[.battlefield]` per CR 113.6, `interveningIf? = none` per CR 603.4,
  `effect.targets = .none` per CR 115.10a, `grouping = .perOccurrence` per CR 603.2c,
  `limit = .unlimited`, `isManaAbility = false` per CR 605.1b, `isManaSpentCastScry = false`,
  exact `TokenSpec.jobSelectHero` 1/1 colorless Hero creature token specification per CR 105.2c /
  111.3, Layer-3 text-change invariance across `Keyword.jobSelect`, `hasJobSelect`, and
  `jobSelectCount` (plus empty text-change invariance on `jobSelectTrigger`) per CR 612.2 / 613.1c,
  and `EventObject` / `staticLkiHasKeyword` / `viewHasKeywordWith` LKI consistency per CR 113.7a)
- **CR 113.2c** (cumulative multiplicity of multiple job select instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.jobSelect` instance additively
  rather than deduplicating, `KeywordAbility.jobSelectCount` exact additivity across `add`,
  `merge`, `mergeAll`, and `Array.replicate`, `KeywordAbility.expandAll` emitting one
  `jobSelectTrigger` per `Keyword.jobSelect` instance, and exact `expandedKeywordTriggers`
  bijection with `KeywordAbility.jobSelectCount` across arbitrary keyword arrays)
- **CR 122.1b** (absence of job select keyword counters: `CounterKind.grantedKeyword?_ne_jobSelect`,
  `keywordCounterAbilities_hasJobSelect_false`, and `keywordCounterAbilities_jobSelectCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.182a / 708.2a**
  (CR 113.6 battlefield-only zone filter in `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down/stripped masking and
  face-up multiplicity preservation, `applyLayer6Removal` across `.all`, `.loseIndestructible`, and
  selective `.loseKeywords`, `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2
  `cantHaveKeywords` suppression and `.full`-mode trigger preservation, `evalLayer6Fast` vs.
  `evalLayer6` agreement on keywords, job select count, and triggered abilities, and
  `Game.snapshot` / `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesJobSelect`, which adds CR 702.182a ETB trigger-pattern
matching (`BatchEventMask` for `hasZoneEnter`, `patternCouldMatchMask`, `zoneEndpointMatches`,
`evalTriggerPred`, `matchZoneAndResourcePattern`, and `matchAtomicPattern` covering non-battlefield
`.moved` and battlefield `.created` entries while excluding phased-out entries, `eventSuppressedByKarn`
suppression, non-battlefield moves, battlefield-leaving moves, other permanents, `.ceasedToExist`,
and `.phasedIn`/`.phasedOut` per CR 603.2c / 603.6a / 603.10 / 702.26b,d), unconditional firing
(`triggerConditionHolds`, CR 603.4), CR 603.2d trigger doubling (ETB doublers, event-agnostic
permanent doublers, and `.extraTrigger` effects, while excluding attack-only and dies-only
doublers), CR 800.4d departed-controller suppression (`enqueueWaitingTriggers`), CR 105.2c /
111.1–111.3, 111.5 / 202.1b / 202.2b / 202.3a printed Hero token realization
(`jobSelectHeroPrinted`), `.bind` / `execCreate` / `createKindTokens` / `createToken` /
`expandTokenBatches` / `applyZoneCreatedEvent` / `applyZoneCeasedEvent` token-creation & CR 616.1
replacement semantics, and CR 301.5c / 400.7 / 609.3 / 613.7e / 700.7 / 701.3a–b / 702.16d /
702.151 `execPermanent` / `canAttachSourceTo` / `attachSourceTo` / `stepInterpCont` /
`applyPermanentAttachEvent` Equipment attachment semantics.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- The CR 702.182a Step 1 token-creation instruction creating one 1/1 colorless Hero creature token
for the trigger's controller (`TokenSpec.jobSelectHero` with empty `EnterMods`). -/
def jobSelectCreateInstr : Instruction :=
  .create (.tokens .you (.const 1) TokenSpec.jobSelectHero {})

/-- The CR 702.182a Step 2 attachment instruction attaching this Equipment to the created token
pool bound in `⟨0⟩` (`chooseFromPool = true`). -/
def jobSelectAttachInstr : Instruction :=
  .permanent (.attach .this (.stepObjects ⟨0⟩) true)

/-- The CR 702.182a resolution body: create a 1/1 colorless Hero creature token, then attach this
Equipment to it. -/
def jobSelectBody : Instruction :=
  .bind ⟨0⟩ jobSelectCreateInstr jobSelectAttachInstr

/-- The CR 702.182a triggered ability expanded from `Job select`:
`"When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this Equipment to it."` -/
def jobSelectTrigger : TriggeredAbility :=
  { word := .when
    pattern := TriggerPattern.thisEnters
    effect := { body := jobSelectBody } }

/-- Number of `Job select` instances in `ks` (CR 113.2c cumulative multiplicity). -/
def jobSelectCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countSimple ks (.mechanic .jobSelect)

/-- Structural matcher checking whether `spec` is literally `TokenSpec.jobSelectHero`. -/
private def isJobSelectHeroSpec : TokenSpec → Bool
  | .custom s =>
    match s.name?, s.supertypes.toList, s.types.toList, s.subtypes.toList, s.colors,
        s.power?, s.toughness?, s.loyalty?, s.keywords.toList, s.abilities.toList with
    | none, [], [.creature], [sub],
      { white := false, blue := false, black := false, red := false, green := false },
      some (.const 1), some (.const 1), none, [], [] =>
      decide (sub = .hero)
    | _, _, _, _, _, _, _, _, _, _ => false
  | _ => false

/-- Structural matcher checking whether `mods` is literally the default empty `EnterMods` (`{}`). -/
private def isEmptyEnterModsJs (mods : EnterMods) : Bool :=
  match mods.tapped, mods.attacking, mods.attackingPlayer?, mods.attackingPlayerOnly, mods.mustAttackPlayer?,
      mods.attacksThisCombatIfAble, mods.linkObjects?, mods.goaded, mods.goadIndefinitely,
      mods.attachTo?, mods.attachToPlayer?, mods.counters.toList,
      mods.grantKeywordsUntilEot.toList, mods.grantKeywordsIndefinite.toList,
      mods.delayedAction?, mods.chooseOneCopySource, mods.isEmbalmed, mods.blocking?,
      mods.chooseName with
  | false, false, none, false, none, false, none, false, false, none, none, [], [], [],
    none, false, false, none, false => true
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false

/-- Recognizer matching exclusively `KeywordAbility.jobSelectTrigger` (used to establish an exact
bijection between `Keyword.jobSelect` instances and expanded job select triggers across arbitrary
keyword arrays, distinguishing it from `For Mirrodin!`, `Living weapon`, and every other keyword). -/
def isJobSelectTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .when,
    .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones tz) none none none,
    .perOccurrence, none, [.battlefield], .unlimited, [], [],
    .bind ⟨0⟩ (.create (.tokens .you (.const 1) spec mods))
      (.permanent (.attach .this (.stepObjects ⟨0⟩) true)) =>
    match tz.zones.toList, tz.owner with
    | [.battlefield], .any => isJobSelectHeroSpec spec && isEmptyEnterModsJs mods
    | _, _ => false
  | _, _, _, _, _, _, _, _, _ => false

theorem isJobSelectTrigger_jobSelectTrigger :
    isJobSelectTrigger jobSelectTrigger = true := by
  simp [isJobSelectTrigger, jobSelectTrigger, TriggerPattern.thisEnters,
    TriggerPattern.permanentEnters, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone,
    TargetSpec.none, jobSelectBody, jobSelectCreateInstr, jobSelectAttachInstr,
    isJobSelectHeroSpec, TokenSpec.jobSelectHero, TokenSpec.creature, ColorSet.empty,
    isEmptyEnterModsJs]

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Job select` keyword ability in Layer 6 (CR 702.182a). -/
def hasJobSelect (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .jobSelect)

/-- Number of `Job select` instances currently on `o` in Layer 6 keywords (CR 113.2c / 702.182a). -/
def jobSelectCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.jobSelectCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.jobSelect` -/

private theorem list_countSimple_jobSelect_filter_eq (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) (init : Nat) :
    (xs.filter p).foldl (fun n k => if k == Keyword.jobSelect then n + 1 else n) init =
      if p Keyword.jobSelect then
        xs.foldl (fun n k => if k == Keyword.jobSelect then n + 1 else n) init
      else init := by
  induction xs generalizing init with
  | nil =>
    cases p Keyword.jobSelect <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | true =>
      by_cases hk : k = Keyword.jobSelect
      · subst hk
        have hbeq : (Keyword.jobSelect == Keyword.jobSelect) = true :=
          (keyword_beq_simple_iff Keyword.jobSelect (.mechanic .jobSelect)).mpr rfl
        simp only [List.foldl_cons, hp, hbeq, ↓reduceIte]
        have h := ih (init + 1)
        simpa [hp] using h
      · have hbeq : (k == Keyword.jobSelect) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .jobSelect)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | false =>
      by_cases hk : k = Keyword.jobSelect
      · subst hk
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h := ih init
        simpa [hp] using h
      · have hbeq : (k == Keyword.jobSelect) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .jobSelect)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init

private theorem array_filter_jobSelectCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.jobSelectCount (ks.filter p) =
      if p Keyword.jobSelect then KeywordAbility.jobSelectCount ks else 0 := by
  unfold KeywordAbility.jobSelectCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_filter, ← Array.foldl_toList]
  exact list_countSimple_jobSelect_filter_eq p ks.toList 0

private theorem foldl_jobSelectCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.jobSelect then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.jobSelect then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.jobSelect) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

/-! ### 1. CR 702.182a — AST, Canonical Name, Parsing, Tag Matching, Expansion, Hero Token Spec & Layer-3 Invariance -/

namespace MechanicKeyword

/-- CR 702.182a: Canonical Oracle text name of `MechanicKeyword.jobSelect`. -/
theorem jobSelect_oracleName : MechanicKeyword.jobSelect.oracleName = "job select" := rfl

/-- CR 702.182a: `MechanicKeyword.jobSelect` belongs to `MechanicKeyword.all`. -/
theorem jobSelect_mem_all : MechanicKeyword.jobSelect ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .jobSelect

/-- CR 702.182a: `MechanicKeyword.ofName?` parses `"job select"` to `some .jobSelect`. -/
theorem jobSelect_ofName? : MechanicKeyword.ofName? "job select" = some .jobSelect := rfl

/-- CR 113.2c / CR 702.182a: Multiple instances of job select on the same Equipment trigger
separately (`MechanicKeyword.isCumulative = true`). -/
theorem jobSelect_isCumulative : MechanicKeyword.jobSelect.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.182a: Canonical Oracle text name of `SimpleKeyword.mechanic .jobSelect`. -/
theorem jobSelect_oracleName :
    (SimpleKeyword.mechanic .jobSelect).oracleName = "job select" := rfl

/-- CR 702.182a: `SimpleKeyword.mechanic .jobSelect` belongs to `SimpleKeyword.all`. -/
theorem jobSelect_mem_all : SimpleKeyword.mechanic .jobSelect ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .jobSelect)

/-- CR 702.182a: `SimpleKeyword.ofName?` parses `"job select"` to `some (.mechanic .jobSelect)`. -/
theorem jobSelect_ofName? :
    SimpleKeyword.ofName? "job select" = some (.mechanic .jobSelect) := by
  unfold SimpleKeyword.ofName?
  have htr : "job select".trimAscii.copy = "job select" :=
    trimAscii_copy_eq_self_of_ends_non_ws "job select" (by decide) (by decide)
  have hlow : "job select".map Char.toLower = "job select" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.182a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Job select"` to
`some (.mechanic .jobSelect)`. -/
theorem jobSelect_ofName?_title :
    SimpleKeyword.ofName? "Job select" = some (.mechanic .jobSelect) := by
  have heq : SimpleKeyword.ofName? "Job select" = SimpleKeyword.ofName? "job select" := by
    unfold SimpleKeyword.ofName?
    have htr1 : "Job select".trimAscii.copy = "Job select" :=
      trimAscii_copy_eq_self_of_ends_non_ws "Job select" (by decide) (by decide)
    have htr2 : "job select".trimAscii.copy = "job select" :=
      trimAscii_copy_eq_self_of_ends_non_ws "job select" (by decide) (by decide)
    have hlow1 : "Job select".map Char.toLower = "job select" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    have hlow2 : "job select".map Char.toLower = "job select" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr1, htr2, hlow1, hlow2]
  exact heq.trans jobSelect_ofName?

/-- CR 702.182a: `SimpleKeyword.ofName?` parses title-case `"Job Select"` to
`some (.mechanic .jobSelect)`. -/
theorem jobSelect_ofName?_titleBoth :
    SimpleKeyword.ofName? "Job Select" = some (.mechanic .jobSelect) := by
  have heq : SimpleKeyword.ofName? "Job Select" = SimpleKeyword.ofName? "job select" := by
    unfold SimpleKeyword.ofName?
    have htr1 : "Job Select".trimAscii.copy = "Job Select" :=
      trimAscii_copy_eq_self_of_ends_non_ws "Job Select" (by decide) (by decide)
    have htr2 : "job select".trimAscii.copy = "job select" :=
      trimAscii_copy_eq_self_of_ends_non_ws "job select" (by decide) (by decide)
    have hlow1 : "Job Select".map Char.toLower = "job select" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    have hlow2 : "job select".map Char.toLower = "job select" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr1, htr2, hlow1, hlow2]
  exact heq.trans jobSelect_ofName?

/-- CR 113.2c / CR 702.182a: Multiple instances of job select on the same Equipment trigger
separately (`SimpleKeyword.isCumulative = true`). -/
theorem jobSelect_isCumulative : (SimpleKeyword.mechanic .jobSelect).isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / CR 613.1c / CR 702.182a: Layer-3 text-changing effects leave `Keyword.jobSelect`
unchanged. -/
theorem applyTextChanges_jobSelect (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.jobSelect = Keyword.jobSelect :=
  applyTextChanges_simple (.mechanic .jobSelect) tcs

/-- Empty Layer-3 text-change list leaves `jobSelectTrigger` unchanged. -/
theorem applyTextChanges_empty_jobSelectTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.jobSelectTrigger =
      KeywordAbility.jobSelectTrigger := rfl

end HasTextChange

namespace TokenSpec

/-- CR 702.182a / CR 105.2c / CR 111.3: `TokenSpec.jobSelectHero` defines the exact custom token
specification for a 1/1 colorless Hero creature token (`name? := none` leaves the token unnamed in
the spec; `buildCustomTokenPrinted` currently realizes this as the subtype-only default `"Hero"`,
outside CR 111.4's `"Hero Token"` naming rule). -/
theorem jobSelectHero_spec :
    TokenSpec.jobSelectHero = .custom {
      name? := none
      supertypes := #[]
      types := #[.creature]
      subtypes := #[.hero]
      colors := ColorSet.empty
      power? := some (.const 1)
      toughness? := some (.const 1)
      loyalty? := none
      keywords := #[]
      abilities := #[]
    } := rfl

/-- CR 105.2c / CR 702.182a: The Job select Hero token's color set is colorless (all five colors
false, `count = 0`, `isColorless = true`). -/
theorem jobSelectHero_colors :
    ColorSet.empty.contains .white = false ∧
    ColorSet.empty.contains .blue = false ∧
    ColorSet.empty.contains .black = false ∧
    ColorSet.empty.contains .red = false ∧
    ColorSet.empty.contains .green = false ∧
    ColorSet.empty.count = 0 ∧
    ColorSet.empty.isColorless = true := by
  decide

end TokenSpec

namespace KeywordAbility

/-- CR 113.2c / CR 702.182a: `Keyword.jobSelect` is cumulative (`isCumulative = true`). -/
theorem jobSelect_isCumulative : Keyword.jobSelect.isCumulative = true := rfl

/-- CR 702.182a: `KeywordAbility.ofSimpleName?` parses lowercase `"job select"` to
`some Keyword.jobSelect`. -/
theorem ofSimpleName?_jobSelect :
    KeywordAbility.ofSimpleName? "job select" = some Keyword.jobSelect := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "job select".trimAscii.copy = "job select" :=
    trimAscii_copy_eq_self_of_ends_non_ws "job select" (by decide) (by decide)
  have hlow : "job select".map Char.toLower = "job select" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.jobSelect_ofName?]
  rfl

/-- CR 702.182a: `KeywordAbility.ofSimpleName?` parses sentence-case `"Job select"` to
`some Keyword.jobSelect`. -/
theorem ofSimpleName?_jobSelect_title :
    KeywordAbility.ofSimpleName? "Job select" = some Keyword.jobSelect := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Job select".trimAscii.copy = "Job select" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Job select" (by decide) (by decide)
  have hlow : "Job select".map Char.toLower = "job select" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.jobSelect_ofName?]
  rfl

/-- CR 702.182a: `KeywordAbility.ofSimpleName?` parses title-case `"Job Select"` to
`some Keyword.jobSelect`. -/
theorem ofSimpleName?_jobSelect_titleBoth :
    KeywordAbility.ofSimpleName? "Job Select" = some Keyword.jobSelect := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Job Select".trimAscii.copy = "Job Select" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Job Select" (by decide) (by decide)
  have hlow : "Job Select".map Char.toLower = "job select" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.jobSelect_ofName?]
  rfl

/-- CR 702.182a: `KeywordAbility.ofSimpleName?` parses uppercase `"JOB SELECT"` to
`some Keyword.jobSelect`. -/
theorem ofSimpleName?_jobSelect_upper :
    KeywordAbility.ofSimpleName? "JOB SELECT" = some Keyword.jobSelect := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "JOB SELECT".trimAscii.copy = "JOB SELECT" :=
    trimAscii_copy_eq_self_of_ends_non_ws "JOB SELECT" (by decide) (by decide)
  have hlow : "JOB SELECT".map Char.toLower = "job select" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.jobSelect_ofName?]
  rfl

/-- CR 702.182a: `Keyword.jobSelect` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .jobSelect`. -/
theorem matchesTag_jobSelect_simple_iff (sk : SimpleKeyword) :
    Keyword.jobSelect.matchesTag (.simple sk) = true ↔ sk = .mechanic .jobSelect :=
  matchesTag_simple_simple_iff (.mechanic .jobSelect) sk

/-- CR 702.182a: `Keyword.jobSelect` never matches any parameterized keyword tag. -/
theorem matchesTag_jobSelect_param (pt : ParamKeywordTag) :
    Keyword.jobSelect.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .jobSelect) (by decide) pt

/-- CR 702.182a: A `KeywordAbility` matches `KeywordTag.simple (.mechanic .jobSelect)` if and only
if it is `Keyword.jobSelect`. -/
theorem matchesTag_eq_simple_jobSelect_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .jobSelect)) = true ↔ kw = Keyword.jobSelect := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .jobSelect) = true ↔
      KeywordAbility.simple sk = Keyword.jobSelect
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.182a: `KeywordAbility.hasTag ks (.simple (.mechanic .jobSelect))` agrees identically with
`KeywordAbility.hasJobSelect ks`. -/
theorem hasTag_jobSelect_eq_hasJobSelect (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .jobSelect)) =
      KeywordAbility.hasJobSelect ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag KeywordAbility.hasJobSelect
  rw [← Array.any_toList, List.any_eq_true, hasSimple_iff_mem]
  constructor
  · rintro ⟨k, hk, hm⟩
    rw [(matchesTag_eq_simple_jobSelect_iff k).mp hm] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨Keyword.jobSelect, Array.mem_toList_iff.mpr hmem,
      (matchesTag_eq_simple_jobSelect_iff Keyword.jobSelect).mpr rfl⟩

/-- CR 702.182a: `KeywordAbility.expand Keyword.jobSelect` expands purely to the sole
`"When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this Equipment to it."`
triggered ability `jobSelectTrigger`, with zero static, activated, special-action, additional-cost,
alternative-cost, or spell-instruction components. -/
theorem expand_jobSelect :
    KeywordAbility.expand Keyword.jobSelect =
      { triggeredAbilities := #[KeywordAbility.jobSelectTrigger] } := rfl

/-- CR 702.182a: Component projection of `KeywordAbility.expand Keyword.jobSelect`. -/
theorem expand_jobSelect_components :
    (KeywordAbility.expand Keyword.jobSelect).triggeredAbilities = #[KeywordAbility.jobSelectTrigger] ∧
    (KeywordAbility.expand Keyword.jobSelect).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.jobSelect).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.jobSelect).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.jobSelect).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.jobSelect).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.jobSelect).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.182a / CR 113.6 / CR 115.10a / CR 603.2c / CR 603.4 / CR 603.6a / CR 603.10 / CR 605.1b:
Exact structural fields of `KeywordAbility.jobSelectTrigger` — `.when`, `TriggerPattern.thisEnters`
(`.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield`), non-look-back (`usesLookBack = false`),
non-attack (`isAttackTrigger = false`), `.perOccurrence` grouping, no intervening-if, battlefield-only
`activeZones`, `.unlimited` per-turn limit, not a mana ability, not a mana-spent-cast scry trigger,
untargeted (`TargetSpec.none`), and resolving `jobSelectBody`. -/
theorem jobSelectTrigger_fields :
    jobSelectTrigger.word = .when ∧
    jobSelectTrigger.pattern = TriggerPattern.thisEnters ∧
    jobSelectTrigger.pattern = .zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield ∧
    jobSelectTrigger.pattern.usesLookBack = false ∧
    jobSelectTrigger.pattern.isAttackTrigger = false ∧
    jobSelectTrigger.grouping = .perOccurrence ∧
    jobSelectTrigger.interveningIf? = none ∧
    jobSelectTrigger.activeZones = #[.battlefield] ∧
    jobSelectTrigger.limit = .unlimited ∧
    jobSelectTrigger.isManaAbility = false ∧
    jobSelectTrigger.isManaSpentCastScry = false ∧
    jobSelectTrigger.effect.targets = .none ∧
    jobSelectTrigger.effect.body = jobSelectBody := by
  have hlb : jobSelectTrigger.pattern.usesLookBack = false := by
    simp [jobSelectTrigger, TriggerPattern.thisEnters, TriggerPattern.permanentEnters,
      TriggerPattern.usesLookBack, ZoneEndpointSpec.isBattlefieldOnly,
      ZoneEndpointSpec.isGraveyardOnly, ZoneEndpointSpec.isPublicOnly,
      ZoneEndpointSpec.targetsHandOrLibrary, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone]
  have hmana : jobSelectTrigger.isManaAbility = false := by
    simp [jobSelectTrigger, TriggerPattern.thisEnters, TriggerPattern.permanentEnters,
      TriggeredAbility.isManaAbility, TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, hlb, rfl, rfl, rfl, rfl, rfl, hmana, rfl, rfl, rfl⟩

/-- CR 612.2 / CR 613.1c / CR 702.182a: Layer-3 text-changing effects neither add nor remove job
select from any keyword array. -/
theorem hasJobSelect_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasJobSelect (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasJobSelect ks :=
  hasSimple_applyTextChanges (.mechanic .jobSelect) tcs ks

/-- CR 612.2 / CR 613.1c / CR 113.2c / CR 702.182a: Layer-3 text-changing effects preserve the
exact number of job select instances in any keyword array. -/
theorem jobSelectCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.jobSelectCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.jobSelectCount ks :=
  countSimple_applyTextChanges (.mechanic .jobSelect) tcs ks

/-! ### 2. CR 113.2c — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.jobSelectCount ks` is definitionally
`KeywordAbility.countSimple ks (.mechanic .jobSelect)`. -/
theorem jobSelectCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.jobSelectCount ks = KeywordAbility.countSimple ks (.mechanic .jobSelect) := rfl

/-- `KeywordAbility.hasJobSelect ks = true` if and only if `Keyword.jobSelect ∈ ks`. -/
theorem hasJobSelect_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasJobSelect ks = true ↔ Keyword.jobSelect ∈ ks :=
  hasSimple_iff_mem (.mechanic .jobSelect) ks

/-- `0 < KeywordAbility.jobSelectCount ks` if and only if `KeywordAbility.hasJobSelect ks = true`. -/
theorem jobSelectCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.jobSelectCount ks ↔ KeywordAbility.hasJobSelect ks = true :=
  countSimple_pos_iff (.mechanic .jobSelect) ks

/-- `KeywordAbility.jobSelectCount ks = 0` if and only if `KeywordAbility.hasJobSelect ks = false`. -/
theorem jobSelectCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.jobSelectCount ks = 0 ↔ KeywordAbility.hasJobSelect ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasJobSelect ks with
    | false => rfl
    | true =>
      have hpos := (jobSelectCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple (.mechanic .jobSelect)

/-- CR 113.2c / CR 702.182a: Adding `Keyword.jobSelect` always appends a new instance (never
deduplicating). -/
theorem add_jobSelect (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.jobSelect = ks.push Keyword.jobSelect := rfl

/-- CR 113.2c / CR 702.182a: Adding `Keyword.jobSelect` increments `jobSelectCount` by exactly `1`,
even when `ks` already contains one or more job select instances. -/
theorem jobSelectCount_add_jobSelect (ks : Array KeywordAbility) :
    KeywordAbility.jobSelectCount (KeywordAbility.add ks Keyword.jobSelect) =
      KeywordAbility.jobSelectCount ks + 1 := by
  rw [add_jobSelect, jobSelectCount_eq_countSimple, countSimple_push]
  rfl

/-- CR 113.2c / CR 702.182a: `KeywordAbility.add ks k` increases `jobSelectCount` by `1` when
`k = Keyword.jobSelect` and leaves `jobSelectCount` unchanged for every other keyword `k`. -/
theorem jobSelectCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.jobSelectCount (KeywordAbility.add ks k) =
      KeywordAbility.jobSelectCount ks + (if k == Keyword.jobSelect then 1 else 0) := by
  by_cases hk : k = Keyword.jobSelect
  · subst hk
    rw [jobSelectCount_add_jobSelect]
    rfl
  · have hbeq : (k == KeywordAbility.simple (.mechanic .jobSelect)) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .jobSelect)).mp h)
    have hbeq' : (k == Keyword.jobSelect) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · rw [jobSelectCount_eq_countSimple, countSimple_push, hbeq]
      rfl
    · rfl

/-- CR 113.2c / CR 702.182a: Merging two job select arrays retains both instances rather than
deduplicating. -/
theorem merge_jobSelect_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.jobSelect] #[Keyword.jobSelect] =
      #[Keyword.jobSelect, Keyword.jobSelect] := rfl

/-- CR 113.2c / CR 702.182a: `KeywordAbility.merge` sums `jobSelectCount` additively across both
arrays. -/
theorem jobSelectCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.jobSelectCount (KeywordAbility.merge a b) =
      KeywordAbility.jobSelectCount a + KeywordAbility.jobSelectCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.jobSelectCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.jobSelectCount acc +
          xs.foldl (fun n k => if k == Keyword.jobSelect then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), jobSelectCount_add]
      rw [foldl_jobSelectCount_add_init rest (if k == Keyword.jobSelect then 1 else 0)]
      cases (k == Keyword.jobSelect) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.jobSelectCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.182a: `KeywordAbility.merge a b` has job select if and only if `a` or `b` has job
select. -/
theorem merge_hasJobSelect_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasJobSelect (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasJobSelect a = true ∨ KeywordAbility.hasJobSelect b = true :=
  merge_hasSimple_iff (.mechanic .jobSelect) a b

/-- CR 113.2c / CR 702.182a: `KeywordAbility.mergeAll` sums `jobSelectCount` additively across all
arrays. -/
theorem jobSelectCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.jobSelectCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.jobSelectCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.jobSelectCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.jobSelectCount ks)
          (KeywordAbility.jobSelectCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), jobSelectCount_merge]
  exact h kss.toList #[]

/-- CR 702.182a: `KeywordAbility.mergeAll kss` has job select if and only if at least one member
array has job select. -/
theorem mergeAll_hasJobSelect_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasJobSelect (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasJobSelect ks = true :=
  mergeAll_hasSimple_iff (.mechanic .jobSelect) kss

/-- CR 113.2c / CR 702.182a: `Array.replicate k Keyword.jobSelect` has exact
`jobSelectCount = k`. -/
theorem jobSelectCount_replicate (k : Nat) :
    KeywordAbility.jobSelectCount (Array.replicate k Keyword.jobSelect) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.jobSelect =
        (Array.replicate n Keyword.jobSelect).push Keyword.jobSelect := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, jobSelectCount_eq_countSimple, countSimple_push]
    change KeywordAbility.jobSelectCount (Array.replicate n Keyword.jobSelect) + 1 = n + 1
    rw [ih]

/-- CR 113.2c / CR 702.182a: `KeywordAbility.expandAll` on `k` job select instances produces
exactly `k` independent copies of `jobSelectTrigger` and zero non-trigger components. -/
theorem expandAll_jobSelect_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.jobSelect) =
      { triggeredAbilities := Array.replicate k KeywordAbility.jobSelectTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.jobSelect)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.jobSelectTrigger } by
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
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.jobSelect) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.jobSelectTrigger] } := by
      simp [ExpandedKeyword.merge, expand_jobSelect]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 113.7a / CR 702.182a: `EventObject.hasSimpleKeyword (.mechanic .jobSelect)` agrees with
`KeywordAbility.hasJobSelect eo.keywords`. -/
theorem hasSimpleKeyword_jobSelect_eq_hasJobSelect (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .jobSelect) = KeywordAbility.hasJobSelect eo.keywords := rfl

/-- CR 113.7a / CR 702.182a: `EventObject.hasSimpleKeyword (.mechanic .jobSelect)` holds if and
only if `Keyword.jobSelect ∈ eo.keywords`. -/
theorem hasSimpleKeyword_jobSelect_iff (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .jobSelect) = true ↔ Keyword.jobSelect ∈ eo.keywords :=
  KeywordAbility.hasJobSelect_iff_mem eo.keywords

end EventObject

namespace Game

/-- CR 113.7a / CR 702.182a: `staticLkiHasKeyword` for the job select keyword tag checks
`KeywordAbility.hasJobSelect target.printed.keywords`. -/
theorem staticLkiHasKeyword_jobSelect (target : GameObject) :
    staticLkiHasKeyword target (.simple (.mechanic .jobSelect)) =
      KeywordAbility.hasJobSelect target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_jobSelect_eq_hasJobSelect]
  cases KeywordAbility.hasJobSelect target.printed.keywords <;> rfl

end Game

namespace EvalExpr

/-- CR 113.7a / CR 702.182a: `viewHasKeywordWith` on an LKI `EventObject` checks
`KeywordAbility.hasJobSelect eo.keywords`. -/
theorem viewHasKeywordWith_lki_jobSelect (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple (.mechanic .jobSelect)) =
      KeywordAbility.hasJobSelect eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_jobSelect_eq_hasJobSelect]
  cases KeywordAbility.hasJobSelect eo.keywords <;> rfl

/-- CR 113.7a / CR 702.182a: `viewHasKeywordWith` on a live LKI-snapshot `GameObject` checks
`KeywordAbility.hasJobSelect o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_jobSelect (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple (.mechanic .jobSelect)) =
      KeywordAbility.hasJobSelect o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_jobSelect o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of Job Select Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants job select (job select is not in the CR 122.1b list of
keyword counters). -/
theorem grantedKeyword?_ne_jobSelect (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.jobSelect :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.jobSelect rfl

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant job select. -/
theorem keywordCounterAbilities_hasJobSelect_false (o : GameObject) :
    KeywordAbility.hasJobSelect (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .jobSelect)
    CounterKind.grantedKeyword?_ne_jobSelect o

/-- CR 122.1b: Keyword counters contribute `0` job select instances. -/
theorem keywordCounterAbilities_jobSelectCount_zero (o : GameObject) :
    KeywordAbility.jobSelectCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .jobSelect)
    CounterKind.grantedKeyword?_ne_jobSelect o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.182a / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / CR 702.182a: Job select functions exclusively on the battlefield
(`zk == .battlefield`). -/
theorem keywordFunctionsInZone_jobSelect (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.jobSelect = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.182a: `expandedKeywordTriggers` expands a single `Job select` instance into its
`KeywordAbility.expand` enters-the-battlefield triggered ability. -/
theorem expandedKeywordTriggers_jobSelect_singleton :
    expandedKeywordTriggers #[Keyword.jobSelect] =
      (KeywordAbility.expand Keyword.jobSelect).triggeredAbilities := rfl

/-- CR 113.2c / CR 702.182a: `expandedKeywordTriggers` preserves multiplicity for multiple
`Job select` instances so each triggers separately. -/
theorem expandedKeywordTriggers_jobSelect_pair :
    expandedKeywordTriggers #[Keyword.jobSelect, Keyword.jobSelect] =
      (KeywordAbility.expand Keyword.jobSelect).triggeredAbilities ++
        (KeywordAbility.expand Keyword.jobSelect).triggeredAbilities := rfl

/-- CR 113.2c / CR 702.182a: Pushing `Keyword.jobSelect` onto `ks` appends `jobSelectTrigger` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_jobSelect (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.jobSelect) =
      (expandedKeywordTriggers ks).push KeywordAbility.jobSelectTrigger := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_shared,
    expandedKeywordTriggers_jobSelect_singleton, KeywordAbility.expand_jobSelect]
  rfl

/-- CR 113.2c / CR 702.182a: `expandedKeywordTriggers` on `k` instances of `Keyword.jobSelect`
produces exactly `k` copies of `jobSelectTrigger`. -/
theorem expandedKeywordTriggers_jobSelect_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.jobSelect) =
      Array.replicate k KeywordAbility.jobSelectTrigger := by
  induction k with
  | zero => exact expandedKeywordTriggers_empty
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_jobSelect, ih, Array.replicate_succ]

/-- Fast classifier for `.when` ETB triggers whose body is `.bind ⟨0⟩ (.create ..) (.permanent (.attach ..))`
(only `Job select`, `For Mirrodin!`, and `Living weapon` expand to this shape). -/
private def isWhenBindCreateAttachTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.effect.body with
  | .when, .zoneChange .., .bind ⟨0⟩ (.create ..) (.permanent (.attach ..)) => true
  | _, _, _ => false

private theorem isJobSelectTrigger_imp_whenBindCreateAttach (tr : TriggeredAbility)
    (h : KeywordAbility.isJobSelectTrigger tr = true) :
    isWhenBindCreateAttachTrigger tr = true := by
  unfold KeywordAbility.isJobSelectTrigger at h
  cases hw : tr.word with
  | when =>
    cases hp : tr.pattern with
    | zoneChange subj fromZ toZ v a c =>
      cases hb : tr.effect.body with
      | bind vid step body =>
        cases vid with
        | mk idx =>
          cases idx with
          | zero =>
            cases step with
            | create op =>
              cases body with
              | permanent pop =>
                cases pop with
                | attach _ _ _ => simp [isWhenBindCreateAttachTrigger, hw, hp, hb]
                | _ => simp [hw, hp, hb] at h
              | _ => simp [hw, hp, hb] at h
            | _ => simp [hw, hp, hb] at h
          | succ _ => simp [hw, hp, hb] at h
      | _ => simp [hw, hp, hb] at h
    | _ => simp [hw, hp] at h
  | _ => simp [hw] at h

private theorem array_filter_eq_empty_of_all_not_js {α : Type} (xs : Array α) (p q : α → Bool)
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

private theorem expandKwTrigStep_filter_nonJobSelect_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.jobSelect) :
    (expandKwTrigStep #[] k).filter KeywordAbility.isJobSelectTrigger = #[] := by
  rcases expandKwTrigStep_eq_or #[] k with h0 | h1
  · rw [h0]; rfl
  · rw [h1, Array.empty_append]
    cases k with
    | simple sk =>
      cases sk with
      | mechanic mk =>
        cases mk with
        | jobSelect => exact absurd rfl hnon
        | forMirrodin =>
          -- `forMirrodinRebel` is red (`red := true`) vs. colorless (`red := false`), so `rfl` closes it.
          rfl
        | _ =>
          exact array_filter_eq_empty_of_all_not_js _ KeywordAbility.isJobSelectTrigger
            isWhenBindCreateAttachTrigger isJobSelectTrigger_imp_whenBindCreateAttach rfl
      | playtest pk =>
        cases pk <;>
          exact array_filter_eq_empty_of_all_not_js _ KeywordAbility.isJobSelectTrigger
            isWhenBindCreateAttachTrigger isJobSelectTrigger_imp_whenBindCreateAttach rfl
      | _ =>
        exact array_filter_eq_empty_of_all_not_js _ KeywordAbility.isJobSelectTrigger
          isWhenBindCreateAttachTrigger isJobSelectTrigger_imp_whenBindCreateAttach rfl
    | livingWeapon =>
      -- `phyrexianGerm` has two subtypes `[.phyrexian, .germ]` and black color, so `rfl` closes it.
      rfl
    | playtest pk =>
      cases pk <;>
        exact array_filter_eq_empty_of_all_not_js _ KeywordAbility.isJobSelectTrigger
          isWhenBindCreateAttachTrigger isJobSelectTrigger_imp_whenBindCreateAttach rfl
    | counted ck _ =>
      cases ck <;>
        exact array_filter_eq_empty_of_all_not_js _ KeywordAbility.isJobSelectTrigger
          isWhenBindCreateAttachTrigger isJobSelectTrigger_imp_whenBindCreateAttach rfl
    | gift kind =>
      cases kind <;>
        exact array_filter_eq_empty_of_all_not_js _ KeywordAbility.isJobSelectTrigger
          isWhenBindCreateAttachTrigger isJobSelectTrigger_imp_whenBindCreateAttach rfl
    | mayhem cost =>
      have hno : expandKwTrigStep #[] (.mayhem cost) = #[] := rfl
      rw [hno, Array.empty_append] at h1
      rw [← h1]; rfl
    | _ =>
      exact array_filter_eq_empty_of_all_not_js _ KeywordAbility.isJobSelectTrigger
        isWhenBindCreateAttachTrigger isJobSelectTrigger_imp_whenBindCreateAttach rfl

/-- CR 113.2c / CR 702.182a: Across ANY keyword array `ks` (containing Job select alongside
arbitrary other keywords, including `For Mirrodin!` and `Living weapon`), filtering
`expandedKeywordTriggers ks` by `isJobSelectTrigger` yields exactly
`Array.replicate (KeywordAbility.jobSelectCount ks) KeywordAbility.jobSelectTrigger` — proving an
exact multiplicity-preserving bijection with zero spurious job select triggers from other
keywords. -/
theorem expandedKeywordTriggers_filter_isJobSelectTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isJobSelectTrigger =
      Array.replicate (KeywordAbility.jobSelectCount ks) KeywordAbility.jobSelectTrigger :=
  expandedKeywordTriggers_filter_of_singleton (.mechanic .jobSelect)
    KeywordAbility.jobSelectTrigger KeywordAbility.isJobSelectTrigger rfl
    KeywordAbility.isJobSelectTrigger_jobSelectTrigger expandKwTrigStep_filter_nonJobSelect_empty ks

/-- CR 702.182a: If `Keyword.jobSelect ∈ ks`, then
`KeywordAbility.jobSelectTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_jobSelect_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.jobSelect ∈ ks) :
    KeywordAbility.jobSelectTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.jobSelectCount ks :=
    (KeywordAbility.jobSelectCount_pos_iff ks).mpr ((KeywordAbility.hasJobSelect_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.jobSelectTrigger ∈
      Array.replicate (KeywordAbility.jobSelectCount ks) KeywordAbility.jobSelectTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isJobSelectTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

/-- CR 613.1f / CR 702.182a: Resolving dynamic protection placeholders neither adds nor removes
job select. -/
theorem resolveProtectionKeywords_hasJobSelect (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasJobSelect (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasJobSelect ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .jobSelect) src ks isLki

/-- CR 113.2c / CR 613.1f / CR 702.182a: Resolving dynamic protection placeholders preserves exact
`jobSelectCount`. -/
theorem resolveProtectionKeywords_jobSelectCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.jobSelectCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.jobSelectCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .jobSelect) src ks isLki

/-- CR 113.7a / CR 702.182a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
job select presence. -/
theorem baseKeywordsWithCounters_lki_hasJobSelect (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasJobSelect (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasJobSelect o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .jobSelect) g o hlki

/-- CR 113.2c / CR 113.7a / CR 702.182a: `baseKeywordsWithCounters` on an LKI snapshot preserves
its exact `jobSelectCount`. -/
theorem baseKeywordsWithCounters_lki_jobSelectCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.jobSelectCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.jobSelectCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_jobSelectCount o o.printed.keywords false

/-- CR 708.2a / CR 122.1b / CR 702.182a: A face-down masked non-LKI permanent has no base job
select (printed job select is hidden face down, and no keyword counter grants job select). -/
theorem baseKeywordsWithCounters_faceDown_hasJobSelect_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasJobSelect (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .jobSelect)
    CounterKind.grantedKeyword?_ne_jobSelect g o hlki hfd

/-- CR 708.2a / CR 122.1b / CR 113.2c / CR 702.182a: A face-down masked non-LKI permanent has base
`jobSelectCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_jobSelectCount_zero (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.jobSelectCount (g.baseKeywordsWithCounters o) = 0 :=
  (KeywordAbility.jobSelectCount_eq_zero_iff _).mpr
    (baseKeywordsWithCounters_faceDown_hasJobSelect_false g o hlki hfd)

/-- CR 613.1a,c / CR 122.1b / CR 702.182a: On a face-up non-LKI object, `baseKeywordsWithCounters`
has job select if and only if its Layer-1 `baseCard` has job select. -/
theorem baseKeywordsWithCounters_faceUp_hasJobSelect (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasJobSelect (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasJobSelect (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .jobSelect)
    CounterKind.grantedKeyword?_ne_jobSelect g o hlki hfd

/-- CR 613.1a,c / CR 122.1b / CR 113.2c / CR 702.182a: On a face-up non-LKI object,
`baseKeywordsWithCounters` has the exact `jobSelectCount` of its Layer-1 `baseCard`. -/
theorem baseKeywordsWithCounters_faceUp_jobSelectCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.jobSelectCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.jobSelectCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.jobSelectCount_merge, resolveProtectionKeywords_jobSelectCount,
    keywordCounterAbilities_jobSelectCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.jobSelectCount_applyTextChanges]

/-- CR 113.7a / CR 702.182a: `Game.hasJobSelect` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasJobSelect_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasJobSelect o = KeywordAbility.hasJobSelect o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .jobSelect) g o hlki

/-- CR 113.7a / CR 702.182a: `Game.hasJobSelect` on `lkiEventObjectAsGameObject eo` recovers
`KeywordAbility.hasJobSelect eo.keywords`. -/
theorem hasJobSelect_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasJobSelect (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasJobSelect eo.keywords := by
  rw [hasJobSelect_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasJobSelect (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasJobSelect kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasJobSelect
      rw [KeywordAbility.hasSimple_push]
      change (KeywordAbility.hasSimple kws (.mechanic .jobSelect) || false) =
        KeywordAbility.hasSimple kws (.mechanic .jobSelect)
      exact Bool.or_false _
  have hch : KeywordAbility.hasJobSelect
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords) =
      KeywordAbility.hasJobSelect eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasJobSelect_iff]
      have hnc : KeywordAbility.hasJobSelect #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasJobSelect
        rw [KeywordAbility.hasSimple_eq_any_list]
        rfl
      simp [hnc]
  change KeywordAbility.hasJobSelect (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasJobSelect eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 708.2a / CR 305.7 / CR 702.182a: `mkLayer6InitState` masks all base job select when face
down or stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_hasJobSelect (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasJobSelect
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .jobSelect) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 708.2a / CR 305.7 / CR 113.2c / CR 702.182a: `mkLayer6InitState` yields
`jobSelectCount = 0` when face down or stripped by CR 305.7. -/
theorem mkLayer6InitState_masked_jobSelectCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.jobSelectCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
  (KeywordAbility.jobSelectCount_eq_zero_iff _).mpr
    (mkLayer6InitState_masked_hasJobSelect mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 613.1a,c,f / CR 702.182a: `mkLayer6InitState` on a face-up unstripped object preserves base
job select presence whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_hasJobSelect (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasJobSelect
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasJobSelect bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .jobSelect) mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / CR 113.2c / CR 702.182a: `mkLayer6InitState` on a face-up unstripped object
preserves the exact printed `jobSelectCount` (including multiple printed job select instances)
whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_jobSelectCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.jobSelectCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.jobSelectCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_jobSelectCount]
  split
  · rfl
  · exact KeywordAbility.jobSelectCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / CR 702.182a: `"loses all abilities"` (`AbilityRemoval.all`) removes all job
select. -/
theorem applyLayer6Removal_all_hasJobSelect (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasJobSelect (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .jobSelect) trackKw isOnBf st

/-- CR 613.1f / CR 113.2c / CR 702.182a: `"loses all abilities"` reduces `jobSelectCount` to `0`. -/
theorem applyLayer6Removal_all_jobSelectCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.jobSelectCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 :=
  (KeywordAbility.jobSelectCount_eq_zero_iff _).mpr
    (applyLayer6Removal_all_hasJobSelect trackKw isOnBf st)

/-- CR 613.1f / CR 702.182a: `"loses indestructible"` leaves job select presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasJobSelect (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasJobSelect (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasJobSelect st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .jobSelect) (by decide) trackKw isOnBf st

/-- CR 613.1f / CR 113.2c / CR 702.182a: `"loses indestructible"` preserves exact
`jobSelectCount`. -/
theorem applyLayer6Removal_loseIndestructible_jobSelectCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.jobSelectCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.jobSelectCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_jobSelectCount_eq]
    rfl
  · rfl

/-- CR 613.1f / CR 702.182a: `"loses [keywords]"` removes job select whenever
`Keyword.jobSelect ∈ ks`. -/
theorem applyLayer6Removal_loseJobSelect_hasJobSelect (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.jobSelect ∈ ks) :
    KeywordAbility.hasJobSelect (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .jobSelect) isOnBf ks st hmem

/-- CR 613.1f / CR 113.2c / CR 702.182a: `"loses [keywords]"` zeroes `jobSelectCount` (removing
every job select instance) whenever `Keyword.jobSelect ∈ ks`. -/
theorem applyLayer6Removal_loseJobSelect_jobSelectCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.jobSelect ∈ ks) :
    KeywordAbility.jobSelectCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 :=
  (KeywordAbility.jobSelectCount_eq_zero_iff _).mpr
    (applyLayer6Removal_loseJobSelect_hasJobSelect isOnBf ks st hmem)

/-- CR 613.1f / CR 702.182a: `"loses [keywords]"` leaves job select presence untouched whenever
`Keyword.jobSelect ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_jobSelect (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.jobSelect ∉ ks) :
    KeywordAbility.hasJobSelect (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasJobSelect st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .jobSelect) trackKw isOnBf ks st hnot

/-- CR 613.1f / CR 113.2c / CR 702.182a: `"loses [keywords]"` preserves exact `jobSelectCount`
whenever `Keyword.jobSelect ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_jobSelectCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.jobSelect ∉ ks) :
    KeywordAbility.jobSelectCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.jobSelectCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_jobSelectCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [Bool.not_eq_true', ← Array.any_toList] at hfalse
      have hex : ∃ r ∈ ks.toList,
          (match r, Keyword.jobSelect with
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
        have hsk : sk' = .mechanic .jobSelect :=
          (simpleKeyword_beq_iff sk' (.mechanic .jobSelect)).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? => cases q? <;> exact Bool.noConfusion hmatch
      | protection pq => cases pq <;> exact Bool.noConfusion hmatch
      | ward _ | disguise _ | outlast _ | blitz _ | reinforce _ _ | transfigure _ | transmute _ | scavenge _
      | entwine _ | escalate _ | buyback _ | freerunning _ | surge _ | offspring _ | prowl _ | emerge _ _ =>
        exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / CR 113.2c / CR 702.182a: Layer-6 ability removals never increase `jobSelectCount`. -/
theorem applyLayer6Removal_jobSelectCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.jobSelectCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.jobSelectCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .jobSelect) trackKw isOnBf rem st

/-- CR 613.1f / CR 702.182a: Any Layer-6 entry whose `addKw` contains job select grants job select
to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasJobSelect_of_addJobSelect (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasJobSelect e.addKw = true) :
    KeywordAbility.hasJobSelect (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .jobSelect) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / CR 113.2c / CR 702.182a: Applying a non-removing Layer-6 entry (`e.rem = .none`)
with `trackKw = true` adds `e.addKw`'s `jobSelectCount` cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_jobSelectCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.jobSelectCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.jobSelectCount cur.kw + KeywordAbility.jobSelectCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.jobSelectCount_merge cur.kw e.addKw

/-- CR 101.2 / CR 613.1f / CR 113.2c / CR 702.182a: `finalizeLayer6State` (including CR 101.2
`cantHaveKeywords` filtering on the battlefield) never increases `jobSelectCount`. -/
theorem finalizeLayer6State_jobSelectCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.jobSelectCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.jobSelectCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .jobSelect) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 101.2 / CR 613.1f / CR 702.182a: In `.full` mode, whenever `Keyword.jobSelect ∈ fin.kw`
(having survived Layer-6 removals and CR 101.2 `cantHaveKeywords` filtering), `finalizeLayer6State`
includes `KeywordAbility.jobSelectTrigger` in `fin.triggers`. -/
theorem finalizeLayer6State_full_jobSelect_triggers (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    Keyword.jobSelect ∈ fin.kw → KeywordAbility.jobSelectTrigger ∈ fin.triggers := by
  intro fin hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.jobSelectTrigger ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_jobSelect_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hkw))))

/-- CR 113.2c / CR 613.1f / CR 702.182a: In `.full` mode, the number of `jobSelectTrigger` entries
in the finalized `triggers` array is always at least `KeywordAbility.jobSelectCount fin.kw` (one
separate `jobSelectTrigger` per finalized Job select instance). -/
theorem finalizeLayer6State_full_jobSelectTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.jobSelectCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isJobSelectTrigger).size := by
  intro fin
  change KeywordAbility.jobSelectCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isJobSelectTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isJobSelectTrigger).size =
        (u.filter KeywordAbility.isJobSelectTrigger).size +
          (v.filter KeywordAbility.isJobSelectTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isJobSelectTrigger =
        u.filter KeywordAbility.isJobSelectTrigger ++
          v.filter KeywordAbility.isJobSelectTrigger := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isJobSelectTrigger, Array.size_replicate]
  omega

/-- CR 613.1f / CR 702.182a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasJobSelect`. -/
theorem evalLayer6Fast_hasJobSelect_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasJobSelect (g.evalLayer6Fast o).kw =
      KeywordAbility.hasJobSelect (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasJobSelect (g.evalLayer6Fast_kw o)

/-- CR 113.2c / CR 613.1f / CR 702.182a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.jobSelectCount` over `.kw`. -/
theorem evalLayer6Fast_jobSelectCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.jobSelectCount (g.evalLayer6Fast o).kw =
      KeywordAbility.jobSelectCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.jobSelectCount (g.evalLayer6Fast_kw o)

/-- CR 113.2c / CR 613.1f / CR 702.182a: `Game.triggeredAbilities g o` agrees with full Layer-6
evaluation `(g.evalLayer6 o).triggers` (preserving all expanded Job select triggers). -/
theorem triggeredAbilities_eq_evalLayer6_jobSelect (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / CR 613.1f / CR 702.182a: `Game.snapshot g o` records the exact Layer-6 job select
presence of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasJobSelect_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasJobSelect (g.snapshot o).keywords =
      KeywordAbility.hasJobSelect (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / CR 613.1f / CR 702.182a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on job select presence. -/
theorem snapshot_hasJobSelect_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasJobSelect (g.snapshot o).keywords =
      KeywordAbility.hasJobSelect (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasJobSelect_eq_evalLayer6 g o

/-- CR 113.2c / CR 113.7a / CR 613.1f / CR 702.182a: `Game.snapshot g o` agrees with full Layer-6
evaluation `g.evalLayer6 o` on keyword-array `jobSelectCount`. -/
theorem snapshot_jobSelectCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.jobSelectCount (g.snapshot o).keywords =
      KeywordAbility.jobSelectCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_jobSelectCount_eq_evalLayer6 g o

/-- CR 113.2c / CR 113.7a / CR 613.1f / CR 702.182a: `Game.snapshot g o` records the exact Layer-6
triggered abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_jobSelect (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / CR 702.182a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its Layer-6 job select presence. -/
theorem hasJobSelect_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.hasJobSelect (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.hasJobSelect (g.evalLayer6 o).kw := by
  rw [hasJobSelect_lkiEventObjectAsGameObject, snapshot_hasJobSelect_eq_evalLayer6]

end Game
end Mtg.Engine
