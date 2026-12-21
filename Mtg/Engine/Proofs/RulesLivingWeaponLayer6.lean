import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.92 Living Weapon AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesLivingWeaponLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.92 (Living weapon)** (sole subrule **CR 702.92a**; `Card/AstTransform.lean` +
`Game/Layers/Snapshot.lean` + `Proofs/RulesSimpleKeywordLayer6.lean`, completely off
`Mtg.Engine.Game`, `Mtg.Engine.OracleParser`, and `Mtg.Engine.CardPrint`):

- **CR 702.92a** (AST, `ParamKeywordTag.livingWeapon` canonical Oracle name `"living weapon"` and
  parsing across lowercase/title/uppercase forms, `KeywordAbility.ofSimpleName?` parsing,
  `KeywordTag` matching and `hasTag` equivalence with `KeywordAbility.hasLivingWeapon`, pure
  `AstTransform.mapKeywordAbility` invariance, exact `KeywordAbility.expand Keyword.livingWeapon`
  producing the sole `"When this Equipment enters, create a 0/0 black Phyrexian Germ creature token,
  then attach this Equipment to it."` triggered ability `livingWeaponTrigger` with zero static/
  activated/special-action/additional-cost/alternative-cost/spell-instruction expansions,
  `usesLookBack = false` per CR 603.10, `isAttackTrigger = false`, `activeZones = #[.battlefield]`
  per CR 113.6, `interveningIf? = none` per CR 603.4, `effect.targets = .none` per CR 115.10a,
  `grouping = .perOccurrence` per CR 603.2c, `limit = .unlimited`, `isManaAbility = false` per
  CR 605.1b, `isManaSpentCastScry = false`, exact `TokenSpec.phyrexianGerm` 0/0 black Phyrexian
  Germ creature token specification per CR 105.1 / 105.2a / 111.3, Layer-3 text-change invariance
  across `Keyword.livingWeapon`, `hasLivingWeapon`, and `livingWeaponCount` — including immunity to
  color-word and creature-type text changes — plus empty text-change invariance on
  `livingWeaponTrigger` per CR 612.2 / 613.1c, and `staticLkiHasKeyword` / `viewHasKeywordWith` LKI
  consistency per CR 113.7a)
- **CR 113.2c** (cumulative multiplicity of multiple Living weapon instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.livingWeapon` instance additively
  rather than deduplicating, `KeywordAbility.livingWeaponCount` exact additivity across `add`,
  `merge`, `mergeAll`, and `Array.replicate`, `KeywordAbility.expandAll` emitting one
  `livingWeaponTrigger` per `Keyword.livingWeapon` instance, and exact `expandedKeywordTriggers`
  bijection with `KeywordAbility.livingWeaponCount` across arbitrary keyword arrays)
- **CR 122.1b** (absence of Living weapon keyword counters: `CounterKind.grantedKeyword?_ne_livingWeapon`,
  `keywordCounterAbilities_hasLivingWeapon_false`, and `keywordCounterAbilities_livingWeaponCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 612.2 / 613.1a,c,f / 702.92a / 708.2a**
  (CR 113.6 battlefield-only zone filter in `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down/stripped masking and
  face-up multiplicity preservation under arbitrary Layer-3 text changes `oTcs`,
  `applyLayer6Removal` across `.all`, `.loseIndestructible`, and selective `.loseKeywords`,
  `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2 `cantHaveKeywords`
  suppression and `.full`-mode trigger preservation, `evalLayer6Fast` vs. `evalLayer6` agreement on
  keywords, Living weapon count, and triggered abilities, and `Game.snapshot` /
  `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesLivingWeapon`, which adds CR 702.92a canonical Oracle
rendering (`KeywordAbility.toOracleStr`), ETB trigger-pattern matching (`BatchEventMask` for
`hasZoneEnter`, `patternCouldMatchMask`, `zoneEndpointMatches`, `evalTriggerPred`,
`matchZoneAndResourcePattern`, and `matchAtomicPattern` covering non-battlefield `.moved` and
battlefield `.created` entries while excluding phased-out entries, `eventSuppressedByKarn`
suppression, non-battlefield moves, battlefield-leaving moves, other permanents, `.ceasedToExist`,
and `.phasedIn`/`.phasedOut` per CR 603.2c / 603.6a / 603.10 / 702.26b,d), unconditional firing
(`triggerConditionHolds`, CR 603.4), CR 603.2d trigger doubling (ETB doublers, event-agnostic
permanent doublers, and `.extraTrigger` effects, while excluding attack-only and dies-only
doublers), CR 800.4d departed-controller suppression (`enqueueWaitingTriggers`), CR 105.1 /
105.2a / 111.1–111.3, 111.5 / 202.1b / 202.2e / 202.3a printed Phyrexian Germ token realization
(`phyrexianGermPrinted`), `.bind` / `execCreate` / `createKindTokens` / `createToken` /
`expandTokenBatches` / `applyZoneCreatedEvent` / `applyZoneCeasedEvent` token-creation & CR 616.1
replacement semantics, CR 301.5c / 400.7 / 609.3 / 613.7e / 700.7 / 701.3a–b / 702.16d / 702.151 /
800.4g `execPermanent` / `canAttachSourceTo` / `attachSourceTo` / `attachSourceToWithExpiry` /
`stepInterpCont` / `applyPermanentAttachEvent` Equipment attachment semantics, and CR 704.3 /
704.5d,f 0/0 Phyrexian Germ state-based action semantics.
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Living weapon` keyword ability (CR 702.92a). -/
def livingWeapon : KeywordAbility := .livingWeapon

end Keyword

namespace KeywordAbility

/-- The CR 702.92a Step 1 token-creation instruction creating one 0/0 black Phyrexian Germ creature
token for the trigger's controller (`TokenSpec.phyrexianGerm` with empty `EnterMods`). -/
def livingWeaponCreateInstr : Instruction :=
  .create (.tokens .you (.const 1) TokenSpec.phyrexianGerm {})

/-- The CR 702.92a Step 2 attachment instruction attaching this Equipment to the created token
pool bound in `⟨0⟩` (`chooseFromPool = true`). -/
def livingWeaponAttachInstr : Instruction :=
  .permanent (.attach .this (.stepObjects ⟨0⟩) true)

/-- The CR 702.92a resolution body: create a 0/0 black Phyrexian Germ creature token, then attach
this Equipment to it. -/
def livingWeaponBody : Instruction :=
  .bind ⟨0⟩ livingWeaponCreateInstr livingWeaponAttachInstr

/-- The CR 702.92a triggered ability expanded from `Living weapon`:
`"When this Equipment enters, create a 0/0 black Phyrexian Germ creature token, then attach this Equipment to it."` -/
def livingWeaponTrigger : TriggeredAbility :=
  { word := .when
    pattern := TriggerPattern.thisEnters
    effect := { body := livingWeaponBody } }

/-- True when `ks` contains any `Living weapon` keyword ability (CR 702.92a). -/
def hasLivingWeapon (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .livingWeapon => true | _ => false

/-- Number of `Living weapon` instances in `ks` (CR 113.2c cumulative multiplicity). -/
def livingWeaponCount (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun n k => match k with | .livingWeapon => n + 1 | _ => n) 0

/-- Structural matcher checking whether `spec` is literally `TokenSpec.phyrexianGerm`. -/
private def isPhyrexianGermSpec : TokenSpec → Bool
  | .custom s =>
    match s.name?, s.supertypes.toList, s.types.toList, s.subtypes.toList, s.colors,
        s.power?, s.toughness?, s.loyalty?, s.keywords.toList, s.abilities.toList with
    | none, [], [.creature], [sub1, sub2],
      { white := false, blue := false, black := true, red := false, green := false },
      some (.const 0), some (.const 0), none, [], [] =>
      decide (sub1 = .phyrexian ∧ sub2 = .germ)
    | _, _, _, _, _, _, _, _, _, _ => false
  | _ => false

/-- Structural matcher checking whether `mods` is literally the default empty `EnterMods` (`{}`). -/
private def isEmptyEnterModsLw (mods : EnterMods) : Bool :=
  match mods.tapped, mods.attacking, mods.attackingPlayer?, mods.attackingPlayerOnly, mods.mustAttackPlayer?,
      mods.attacksThisCombatIfAble, mods.linkObjects?, mods.goaded, mods.goadIndefinitely,
      mods.attachTo?, mods.attachToPlayer?, mods.counters.toList,
      mods.grantKeywordsUntilEot.toList, mods.grantKeywordsIndefinite.toList,
      mods.delayedAction?, mods.chooseOneCopySource, mods.isEmbalmed, mods.blocking?,
      mods.chooseName with
  | false, false, none, false, none, false, none, false, false, none, none, [], [], [],
    none, false, false, none, false => true
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false

/-- Recognizer matching exclusively `KeywordAbility.livingWeaponTrigger` (used to establish an exact
bijection between `Keyword.livingWeapon` instances and expanded Living weapon triggers across
arbitrary keyword arrays, distinguishing it from `Job select`, `For Mirrodin!`, and every other
keyword). -/
def isLivingWeaponTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .when,
    .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones tz) none none none,
    .perOccurrence, none, [.battlefield], .unlimited, [], [],
    .bind ⟨0⟩ (.create (.tokens .you (.const 1) spec mods))
      (.permanent (.attach .this (.stepObjects ⟨0⟩) true)) =>
    match tz.zones.toList, tz.owner with
    | [.battlefield], .any => isPhyrexianGermSpec spec && isEmptyEnterModsLw mods
    | _, _ => false
  | _, _, _, _, _, _, _, _, _ => false

theorem isLivingWeaponTrigger_livingWeaponTrigger :
    isLivingWeaponTrigger livingWeaponTrigger = true := by
  simp [isLivingWeaponTrigger, livingWeaponTrigger, TriggerPattern.thisEnters,
    TriggerPattern.permanentEnters, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone,
    TargetSpec.none, livingWeaponBody, livingWeaponCreateInstr, livingWeaponAttachInstr,
    isPhyrexianGermSpec, TokenSpec.phyrexianGerm, TokenSpec.creature, ColorSet.singleton,
    isEmptyEnterModsLw]

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Living weapon` keyword ability in Layer 6 (CR 702.92a). -/
def hasLivingWeapon (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasLivingWeapon (g.currentKeywords o)

/-- Number of `Living weapon` instances currently on `o` in Layer 6 keywords
(CR 113.2c / 702.92a). -/
def livingWeaponCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.livingWeaponCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.livingWeapon` -/

private def isLivingWeaponKw : KeywordAbility → Bool
  | .livingWeapon => true
  | _ => false

private theorem hasLivingWeapon_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasLivingWeapon ks = ks.toList.any isLivingWeaponKw := by
  unfold KeywordAbility.hasLivingWeapon
  rw [← Array.any_toList]
  rfl

private theorem list_livingWeaponCount_foldl_eq (f : Nat → KeywordAbility → Nat)
    (hf : ∀ acc k, f acc k = match k with | .livingWeapon => acc + 1 | _ => acc)
    (xs : List KeywordAbility) (init : Nat) :
    xs.foldl f init = init + xs.countP isLivingWeaponKw := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, hf, List.countP_cons]
    cases k with
    | livingWeapon =>
      rw [ih (init + 1)]
      simp only [isLivingWeaponKw, ↓reduceIte]
      omega
    | _ =>
      rw [ih init]
      simp only [isLivingWeaponKw, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem livingWeaponCount_eq_countP (ks : Array KeywordAbility) :
    KeywordAbility.livingWeaponCount ks = ks.toList.countP isLivingWeaponKw := by
  unfold KeywordAbility.livingWeaponCount
  rw [← Array.foldl_toList, list_livingWeaponCount_foldl_eq _ (fun _ k => by cases k <;> rfl)]
  simp

private theorem livingWeaponCount_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.livingWeaponCount (ks.push k) =
      KeywordAbility.livingWeaponCount ks + (if isLivingWeaponKw k then 1 else 0) := by
  rw [livingWeaponCount_eq_countP, livingWeaponCount_eq_countP, Array.toList_push,
    List.countP_append, List.countP_singleton]

private theorem list_countP_filter_livingWeapon (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) :
    (xs.filter p).countP isLivingWeaponKw =
      if p .livingWeapon then xs.countP isLivingWeaponKw else 0 := by
  induction xs with
  | nil => cases p .livingWeapon <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases k with
    | livingWeapon =>
      cases hp : p .livingWeapon with
      | true =>
        simp only [List.countP_cons, isLivingWeaponKw, ↓reduceIte]
        rw [ih, hp]
        simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih, hp]
        rfl
    | _ =>
      cases hp : p _ with
      | true =>
        simp only [List.countP_cons, isLivingWeaponKw, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih
      | false =>
        simp only [List.countP_cons, isLivingWeaponKw, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih

private theorem array_filter_livingWeaponCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.livingWeaponCount (ks.filter p) =
      if p .livingWeapon then KeywordAbility.livingWeaponCount ks else 0 := by
  rw [livingWeaponCount_eq_countP, livingWeaponCount_eq_countP, Array.toList_filter]
  exact list_countP_filter_livingWeapon p ks.toList

private theorem array_filter_livingWeaponCount_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.livingWeaponCount (ks.filter p) ≤ KeywordAbility.livingWeaponCount ks := by
  rw [array_filter_livingWeaponCount_eq]
  cases p .livingWeapon <;> simp

private theorem keyword_beq_livingWeapon_iff (a : KeywordAbility) :
    (a == KeywordAbility.livingWeapon) = true ↔ a = .livingWeapon := by
  cases a with
  | livingWeapon => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem livingWeapon_beq_keyword_iff (b : KeywordAbility) :
    (KeywordAbility.livingWeapon == b) = true ↔ b = .livingWeapon := by
  cases b with
  | livingWeapon => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-! ### 1. CR 702.92a — AST, Canonical Name, Parsing, Tag Matching, Expansion, Phyrexian Germ Token Spec & Layer-3 Invariance -/

namespace ParamKeywordTag

/-- CR 702.92a: Canonical Oracle text name of `ParamKeywordTag.livingWeapon`. -/
theorem livingWeapon_oracleName : ParamKeywordTag.livingWeapon.oracleName = "living weapon" := rfl

/-- CR 702.92a: `ParamKeywordTag.ofOracle?` parses lowercase `"living weapon"` to
`some .livingWeapon`. -/
theorem livingWeapon_ofOracle? : ParamKeywordTag.ofOracle? "living weapon" = some .livingWeapon := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "living weapon".trimAscii.copy = "living weapon" :=
    trimAscii_copy_eq_self_of_ends_non_ws "living weapon" (by decide) (by decide)
  have hlow : "living weapon".map Char.toLower = "living weapon" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.92a: `ParamKeywordTag.ofOracle?` parses sentence-case `"Living weapon"` to
`some .livingWeapon`. -/
theorem livingWeapon_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Living weapon" = some .livingWeapon := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Living weapon".trimAscii.copy = "Living weapon" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Living weapon" (by decide) (by decide)
  have hlow : "Living weapon".map Char.toLower = "living weapon" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.92a: `ParamKeywordTag.ofOracle?` parses title-case `"Living Weapon"` to
`some .livingWeapon`. -/
theorem livingWeapon_ofOracle?_titleBoth :
    ParamKeywordTag.ofOracle? "Living Weapon" = some .livingWeapon := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Living Weapon".trimAscii.copy = "Living Weapon" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Living Weapon" (by decide) (by decide)
  have hlow : "Living Weapon".map Char.toLower = "living weapon" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.92a: `ParamKeywordTag.ofOracle?` parses uppercase `"LIVING WEAPON"` to
`some .livingWeapon`. -/
theorem livingWeapon_ofOracle?_upper :
    ParamKeywordTag.ofOracle? "LIVING WEAPON" = some .livingWeapon := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "LIVING WEAPON".trimAscii.copy = "LIVING WEAPON" :=
    trimAscii_copy_eq_self_of_ends_non_ws "LIVING WEAPON" (by decide) (by decide)
  have hlow : "LIVING WEAPON".map Char.toLower = "living weapon" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / CR 613.1c / CR 702.92a: Layer-3 text-changing effects leave
`Keyword.livingWeapon` completely unchanged. -/
theorem applyTextChanges_livingWeapon (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.livingWeapon = Keyword.livingWeapon := by
  change (if tcs.isEmpty then KeywordAbility.livingWeapon else KeywordAbility.livingWeapon) = _
  split <;> rfl

/-- CR 612.2 / CR 613.1c / CR 702.92a: Concrete color-word and creature-type text-change immunity
on `Keyword.livingWeapon`. -/
theorem applyTextChanges_livingWeapon_colorAndSubtype (c1 c2 : Color) (s1 s2 : CardSubtype) :
    HasTextChange.applyTextChanges #[.replaceColorWord c1 c2] Keyword.livingWeapon = Keyword.livingWeapon ∧
    HasTextChange.applyTextChanges #[.replaceCreatureType s1 s2] Keyword.livingWeapon = Keyword.livingWeapon :=
  ⟨applyTextChanges_livingWeapon _, applyTextChanges_livingWeapon _⟩

/-- Empty Layer-3 text-change list leaves `livingWeaponTrigger` unchanged. -/
theorem applyTextChanges_empty_livingWeaponTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.livingWeaponTrigger =
      KeywordAbility.livingWeaponTrigger := rfl

private theorem isLivingWeaponKw_applyTextChanges (tcs : Array TextChange) (kw : KeywordAbility) :
    isLivingWeaponKw (HasTextChange.applyTextChanges tcs kw) = isLivingWeaponKw kw := by
  by_cases hemp : tcs.isEmpty = true
  · have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs
    cases kw <;> rfl
  · cases kw with
    | livingWeapon =>
      exact congrArg isLivingWeaponKw (applyTextChanges_livingWeapon tcs)
    | _ =>
      change isLivingWeaponKw (if tcs.isEmpty then _ else _) = false
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl

end HasTextChange

namespace AstTransform

/-- CR 702.92a: Pure AST traversal (`AstTransform.mapKeywordAbility`) leaves
`Keyword.livingWeapon` invariant for every `tr : AstTransform`. -/
theorem mapKeywordAbility_livingWeapon (tr : AstTransform) :
    tr.mapKeywordAbility Keyword.livingWeapon = Keyword.livingWeapon := rfl

end AstTransform

namespace TokenSpec

/-- CR 702.92a / CR 105.1 / CR 105.2a / CR 111.3: `TokenSpec.phyrexianGerm` defines the exact
custom token specification for a 0/0 black Phyrexian Germ creature token (`name? := none` leaves
the token unnamed in the spec; `buildCustomTokenPrinted` currently realizes this as the
subtype-only default `"Phyrexian Germ"`, outside CR 111.4's `"Phyrexian Germ Token"` naming
rule). -/
theorem phyrexianGerm_spec :
    TokenSpec.phyrexianGerm = .custom {
      name? := none
      supertypes := #[]
      types := #[.creature]
      subtypes := #[.phyrexian, .germ]
      colors := ColorSet.singleton .black
      power? := some (.const 0)
      toughness? := some (.const 0)
      loyalty? := none
      keywords := #[]
      abilities := #[]
    } := rfl

/-- CR 105.1 / CR 105.2a / CR 702.92a: The Living weapon Phyrexian Germ token's color set is
monocolored black (`black = true`, all other four colors `false`, `count = 1`, `isColorless = false`,
`isMonocolored = true`, `isMulticolored = false`). -/
theorem phyrexianGerm_colors :
    (ColorSet.singleton .black).contains .white = false ∧
    (ColorSet.singleton .black).contains .blue = false ∧
    (ColorSet.singleton .black).contains .black = true ∧
    (ColorSet.singleton .black).contains .red = false ∧
    (ColorSet.singleton .black).contains .green = false ∧
    (ColorSet.singleton .black).count = 1 ∧
    (ColorSet.singleton .black).isColorless = false ∧
    (ColorSet.singleton .black).isMonocolored = true ∧
    (ColorSet.singleton .black).isMulticolored = false := by
  decide

end TokenSpec

namespace KeywordAbility

/-- CR 113.2c / CR 702.92a: `Keyword.livingWeapon` is cumulative (`isCumulative = true`), so
multiple instances on the same Equipment trigger separately. -/
theorem isCumulative_livingWeapon : Keyword.livingWeapon.isCumulative = true := rfl

private theorem simpleKeyword_ofName?_livingWeapon_none :
    SimpleKeyword.ofName? "living weapon" = none := by
  unfold SimpleKeyword.ofName?
  have htr : "living weapon".trimAscii.copy = "living weapon" :=
    trimAscii_copy_eq_self_of_ends_non_ws "living weapon" (by decide) (by decide)
  have hlow : "living weapon".map Char.toLower = "living weapon" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.92a: `KeywordAbility.ofSimpleName?` parses lowercase `"living weapon"` to
`some Keyword.livingWeapon`. -/
theorem ofSimpleName?_livingWeapon :
    KeywordAbility.ofSimpleName? "living weapon" = some Keyword.livingWeapon := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "living weapon".trimAscii.copy = "living weapon" :=
    trimAscii_copy_eq_self_of_ends_non_ws "living weapon" (by decide) (by decide)
  have hlow : "living weapon".map Char.toLower = "living weapon" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [simpleKeyword_ofName?_livingWeapon_none]
  rfl

/-- CR 702.92a: `KeywordAbility.ofSimpleName?` parses sentence-case `"Living weapon"` to
`some Keyword.livingWeapon`. -/
theorem ofSimpleName?_livingWeapon_title :
    KeywordAbility.ofSimpleName? "Living weapon" = some Keyword.livingWeapon := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Living weapon".trimAscii.copy = "Living weapon" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Living weapon" (by decide) (by decide)
  have hlow : "Living weapon".map Char.toLower = "living weapon" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [simpleKeyword_ofName?_livingWeapon_none]
  rfl

/-- CR 702.92a: `KeywordAbility.ofSimpleName?` parses title-case `"Living Weapon"` to
`some Keyword.livingWeapon`. -/
theorem ofSimpleName?_livingWeapon_titleBoth :
    KeywordAbility.ofSimpleName? "Living Weapon" = some Keyword.livingWeapon := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Living Weapon".trimAscii.copy = "Living Weapon" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Living Weapon" (by decide) (by decide)
  have hlow : "Living Weapon".map Char.toLower = "living weapon" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [simpleKeyword_ofName?_livingWeapon_none]
  rfl

/-- CR 702.92a: `KeywordAbility.ofSimpleName?` parses uppercase `"LIVING WEAPON"` to
`some Keyword.livingWeapon`. -/
theorem ofSimpleName?_livingWeapon_upper :
    KeywordAbility.ofSimpleName? "LIVING WEAPON" = some Keyword.livingWeapon := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "LIVING WEAPON".trimAscii.copy = "LIVING WEAPON" :=
    trimAscii_copy_eq_self_of_ends_non_ws "LIVING WEAPON" (by decide) (by decide)
  have hlow : "LIVING WEAPON".map Char.toLower = "living weapon" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [simpleKeyword_ofName?_livingWeapon_none]
  rfl

/-- CR 702.92a: `Keyword.livingWeapon` never matches any simple keyword tag. -/
theorem matchesTag_livingWeapon_simple (sk : SimpleKeyword) :
    Keyword.livingWeapon.matchesTag (.simple sk) = false := rfl

/-- CR 702.92a: `Keyword.livingWeapon` matches `.param pt` if and only if `pt = .livingWeapon`. -/
theorem matchesTag_livingWeapon_param_iff (pt : ParamKeywordTag) :
    Keyword.livingWeapon.matchesTag (.param pt) = true ↔ pt = .livingWeapon := by
  cases pt with
  | livingWeapon => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.92a: A `KeywordAbility` matches `KeywordTag.param .livingWeapon` if and only if it is
`Keyword.livingWeapon`. -/
theorem matchesTag_eq_param_livingWeapon_iff (kw : KeywordAbility) :
    kw.matchesTag (.param .livingWeapon) = true ↔ kw = Keyword.livingWeapon := by
  cases kw with
  | livingWeapon => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk <;> exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.92a: `KeywordAbility.hasTag ks (.param .livingWeapon)` agrees identically with
`KeywordAbility.hasLivingWeapon ks`. -/
theorem hasTag_livingWeapon_eq_hasLivingWeapon (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param .livingWeapon) = KeywordAbility.hasLivingWeapon ks := by
  unfold KeywordAbility.hasTag
  rw [← Array.any_toList, hasLivingWeapon_eq_any_list]
  have hfn : (fun k : KeywordAbility => k.matchesTag (.param .livingWeapon)) = isLivingWeaponKw := by
    funext k
    apply Bool.eq_iff_iff.mpr
    rw [matchesTag_eq_param_livingWeapon_iff]
    cases k with
    | livingWeapon => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | _ => exact ⟨fun h => KeywordAbility.noConfusion h, fun h => Bool.noConfusion h⟩
  rw [hfn]

/-- CR 702.92a: `KeywordAbility.expand Keyword.livingWeapon` expands purely to the sole
`"When this Equipment enters, create a 0/0 black Phyrexian Germ creature token, then attach this Equipment to it."`
triggered ability `livingWeaponTrigger`, with zero static, activated, special-action,
additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_livingWeapon :
    KeywordAbility.expand Keyword.livingWeapon =
      { triggeredAbilities := #[KeywordAbility.livingWeaponTrigger] } := rfl

/-- CR 702.92a: Component projection of `KeywordAbility.expand Keyword.livingWeapon`. -/
theorem expand_livingWeapon_components :
    (KeywordAbility.expand Keyword.livingWeapon).triggeredAbilities = #[KeywordAbility.livingWeaponTrigger] ∧
    (KeywordAbility.expand Keyword.livingWeapon).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.livingWeapon).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.livingWeapon).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.livingWeapon).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.livingWeapon).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.livingWeapon).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.92a / CR 113.6 / CR 115.10a / CR 603.2c / CR 603.4 / CR 603.6a / CR 603.10 / CR 605.1b:
Exact structural fields of `KeywordAbility.livingWeaponTrigger` — `.when`, `TriggerPattern.thisEnters`
(`.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield`), non-look-back
(`usesLookBack = false`), non-attack (`isAttackTrigger = false`), `.perOccurrence` grouping, no
intervening-if, battlefield-only `activeZones`, `.unlimited` per-turn limit, not a mana ability,
not a mana-spent-cast scry trigger, untargeted (`TargetSpec.none`), and resolving
`livingWeaponBody`. -/
theorem livingWeaponTrigger_fields :
    livingWeaponTrigger.word = .when ∧
    livingWeaponTrigger.pattern = TriggerPattern.thisEnters ∧
    livingWeaponTrigger.pattern = .zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield ∧
    livingWeaponTrigger.pattern.usesLookBack = false ∧
    livingWeaponTrigger.pattern.isAttackTrigger = false ∧
    livingWeaponTrigger.grouping = .perOccurrence ∧
    livingWeaponTrigger.interveningIf? = none ∧
    livingWeaponTrigger.activeZones = #[.battlefield] ∧
    livingWeaponTrigger.limit = .unlimited ∧
    livingWeaponTrigger.isManaAbility = false ∧
    livingWeaponTrigger.isManaSpentCastScry = false ∧
    livingWeaponTrigger.effect.targets = .none ∧
    livingWeaponTrigger.effect.body = livingWeaponBody := by
  have hlb : livingWeaponTrigger.pattern.usesLookBack = false := by
    simp [livingWeaponTrigger, TriggerPattern.thisEnters, TriggerPattern.permanentEnters,
      TriggerPattern.usesLookBack, ZoneEndpointSpec.isBattlefieldOnly,
      ZoneEndpointSpec.isGraveyardOnly, ZoneEndpointSpec.isPublicOnly,
      ZoneEndpointSpec.targetsHandOrLibrary, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone]
  have hmana : livingWeaponTrigger.isManaAbility = false := by
    simp [livingWeaponTrigger, TriggerPattern.thisEnters, TriggerPattern.permanentEnters,
      TriggeredAbility.isManaAbility, TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, hlb, rfl, rfl, rfl, rfl, rfl, hmana, rfl, rfl, rfl⟩

/-- CR 612.2 / CR 613.1c / CR 113.2c / CR 702.92a: Layer-3 text-changing effects preserve the exact
number of Living weapon instances in any keyword array. -/
theorem livingWeaponCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.livingWeaponCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.livingWeaponCount ks := by
  by_cases hemp : tcs.isEmpty = true
  · have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs
    have h1 : HasTextChange.applyTextChanges #[] ks = ks := rfl
    rw [h1]
  · have hmap : HasTextChange.applyTextChanges tcs ks =
        ks.map (HasTextChange.applyTextChanges tcs) := by
      change (if tcs.isEmpty || ks.isEmpty then ks
        else ks.map (HasTextChange.applyTextChanges tcs)) = _
      by_cases hks : ks.isEmpty = true
      · have hkeq : ks = #[] := Array.isEmpty_iff.mp hks
        subst hkeq
        simp
      · simp [hemp, hks]
    rw [hmap, livingWeaponCount_eq_countP, livingWeaponCount_eq_countP, Array.toList_map,
      List.countP_map]
    have hcomp : (isLivingWeaponKw ∘ HasTextChange.applyTextChanges tcs) = isLivingWeaponKw :=
      funext (HasTextChange.isLivingWeaponKw_applyTextChanges tcs)
    rw [hcomp]

/-! ### 2. CR 113.2c — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.hasLivingWeapon ks = true` if and only if `Keyword.livingWeapon ∈ ks`. -/
theorem hasLivingWeapon_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasLivingWeapon ks = true ↔ Keyword.livingWeapon ∈ ks := by
  rw [hasLivingWeapon_eq_any_list, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hlw⟩
    cases k with
    | livingWeapon => exact Array.mem_toList_iff.mp hk
    | _ => exact Bool.noConfusion hlw
  · intro hmem
    exact ⟨.livingWeapon, Array.mem_toList_iff.mpr hmem, rfl⟩

/-- `0 < KeywordAbility.livingWeaponCount ks` if and only if
`KeywordAbility.hasLivingWeapon ks = true`. -/
theorem livingWeaponCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.livingWeaponCount ks ↔ KeywordAbility.hasLivingWeapon ks = true := by
  rw [livingWeaponCount_eq_countP, hasLivingWeapon_eq_any_list, List.countP_pos_iff,
    List.any_eq_true]

/-- `KeywordAbility.livingWeaponCount ks = 0` if and only if
`KeywordAbility.hasLivingWeapon ks = false`. -/
theorem livingWeaponCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.livingWeaponCount ks = 0 ↔ KeywordAbility.hasLivingWeapon ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasLivingWeapon ks with
    | false => rfl
    | true =>
      have hpos := (livingWeaponCount_pos_iff ks).mpr hhas
      omega
  · intro hfalse
    cases hcnt : KeywordAbility.livingWeaponCount ks with
    | zero => rfl
    | succ m =>
      have hpos : 0 < KeywordAbility.livingWeaponCount ks := by omega
      have htrue := (livingWeaponCount_pos_iff ks).mp hpos
      rw [hfalse] at htrue
      exact Bool.noConfusion htrue

/-- CR 612.2 / CR 613.1c / CR 702.92a: Layer-3 text-changing effects neither add nor remove
Living weapon from any keyword array. -/
theorem hasLivingWeapon_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasLivingWeapon (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasLivingWeapon ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← livingWeaponCount_pos_iff, ← livingWeaponCount_pos_iff, livingWeaponCount_applyTextChanges]

/-- CR 113.2c / CR 702.92a: Adding `Keyword.livingWeapon` always appends a new instance (never
deduplicating). -/
theorem add_livingWeapon (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.livingWeapon = ks.push Keyword.livingWeapon := rfl

/-- CR 113.2c / CR 702.92a: Adding `Keyword.livingWeapon` increments `livingWeaponCount` by
exactly `1`, even when `ks` already contains one or more Living weapon instances. -/
theorem livingWeaponCount_add_livingWeapon (ks : Array KeywordAbility) :
    KeywordAbility.livingWeaponCount (KeywordAbility.add ks Keyword.livingWeapon) =
      KeywordAbility.livingWeaponCount ks + 1 := by
  rw [add_livingWeapon, livingWeaponCount_push]
  rfl

/-- CR 113.2c / CR 702.92a: Adding any non-Living-weapon keyword `k` leaves `livingWeaponCount`
unchanged. -/
theorem livingWeaponCount_add_other (ks : Array KeywordAbility) (k : KeywordAbility)
    (hne : k ≠ Keyword.livingWeapon) :
    KeywordAbility.livingWeaponCount (KeywordAbility.add ks k) =
      KeywordAbility.livingWeaponCount ks := by
  unfold KeywordAbility.add
  split
  · rw [livingWeaponCount_push]
    cases k with
    | livingWeapon => exact absurd rfl hne
    | _ => rfl
  · rfl

/-- CR 113.2c / CR 702.92a: `KeywordAbility.add ks k` increases `livingWeaponCount` by `1` when
`k = Keyword.livingWeapon` and leaves `livingWeaponCount` unchanged for every other keyword `k`. -/
theorem livingWeaponCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.livingWeaponCount (KeywordAbility.add ks k) =
      KeywordAbility.livingWeaponCount ks + (if k == Keyword.livingWeapon then 1 else 0) := by
  by_cases hk : k = Keyword.livingWeapon
  · subst hk
    rw [livingWeaponCount_add_livingWeapon]
    rfl
  · have hbeq : (k == Keyword.livingWeapon) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_livingWeapon_iff k).mp h)
    rw [hbeq, livingWeaponCount_add_other ks k hk]
    simp

/-- CR 113.2c / CR 702.92a: Merging two singleton Living weapon arrays retains both instances
rather than deduplicating. -/
theorem merge_livingWeapon_pair :
    KeywordAbility.merge #[Keyword.livingWeapon] #[Keyword.livingWeapon] =
      #[Keyword.livingWeapon, Keyword.livingWeapon] := rfl

/-- CR 113.2c / CR 702.92a: `KeywordAbility.merge` sums `livingWeaponCount` additively across
both arrays. -/
theorem livingWeaponCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.livingWeaponCount (KeywordAbility.merge a b) =
      KeywordAbility.livingWeaponCount a + KeywordAbility.livingWeaponCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList, livingWeaponCount_eq_countP b]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.livingWeaponCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.livingWeaponCount acc + xs.countP isLivingWeaponKw from
    this b.toList a
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons, List.countP_cons]
    rw [ih]
    cases k with
    | livingWeapon =>
      have hadd : KeywordAbility.livingWeaponCount (KeywordAbility.add acc .livingWeapon) =
          KeywordAbility.livingWeaponCount acc + 1 :=
        livingWeaponCount_add_livingWeapon acc
      rw [hadd]
      simp only [isLivingWeaponKw, ↓reduceIte]
      omega
    | _ =>
      rw [livingWeaponCount_add_other acc _ (fun h => KeywordAbility.noConfusion h)]
      simp only [isLivingWeaponKw, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- CR 702.92a: `KeywordAbility.merge a b` has Living weapon if and only if `a` or `b` has
Living weapon. -/
theorem merge_hasLivingWeapon_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasLivingWeapon (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasLivingWeapon a = true ∨ KeywordAbility.hasLivingWeapon b = true := by
  rw [← livingWeaponCount_pos_iff, ← livingWeaponCount_pos_iff, ← livingWeaponCount_pos_iff,
    livingWeaponCount_merge]
  omega

/-- CR 113.2c / CR 702.92a: `KeywordAbility.mergeAll` sums `livingWeaponCount` additively across
all arrays. -/
theorem livingWeaponCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.livingWeaponCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.livingWeaponCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.livingWeaponCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.livingWeaponCount ks)
          (KeywordAbility.livingWeaponCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), livingWeaponCount_merge]
  exact h kss.toList #[]

/-- CR 702.92a: `KeywordAbility.mergeAll kss` has Living weapon if and only if at least one member
array has Living weapon. -/
theorem mergeAll_hasLivingWeapon_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasLivingWeapon (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasLivingWeapon ks = true := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.hasLivingWeapon (xss.foldl KeywordAbility.merge acc) = true ↔
        KeywordAbility.hasLivingWeapon acc = true ∨
          ∃ ks ∈ xss, KeywordAbility.hasLivingWeapon ks = true by
    have h := this kss.toList #[]
    have hemp : KeywordAbility.hasLivingWeapon #[] = false := by
      simp [KeywordAbility.hasLivingWeapon]
    simpa [hemp, Array.mem_toList_iff] using h
  intro xss
  induction xss with
  | nil => intro acc; simp
  | cons ks rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, merge_hasLivingWeapon_iff]
    constructor
    · rintro ((ha | hk) | ⟨x, hx, hxlw⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨ks, List.mem_cons_self, hk⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem ks hx, hxlw⟩
    · rintro (ha | ⟨x, hx, hxlw⟩)
      · exact Or.inl (Or.inl ha)
      · rcases List.mem_cons.mp hx with rfl | hrest
        · exact Or.inl (Or.inr hxlw)
        · exact Or.inr ⟨x, hrest, hxlw⟩

/-- CR 113.2c / CR 702.92a: `Array.replicate k Keyword.livingWeapon` has exact
`livingWeaponCount = k`. -/
theorem livingWeaponCount_replicate (k : Nat) :
    KeywordAbility.livingWeaponCount (Array.replicate k Keyword.livingWeapon) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.livingWeapon =
        (Array.replicate n Keyword.livingWeapon).push Keyword.livingWeapon := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, livingWeaponCount_push]
    change KeywordAbility.livingWeaponCount (Array.replicate n Keyword.livingWeapon) + 1 = n + 1
    rw [ih]

/-- CR 113.2c / CR 702.92a: `KeywordAbility.expandAll` on `k` Living weapon instances produces
exactly `k` independent copies of `livingWeaponTrigger` and zero non-trigger components. -/
theorem expandAll_livingWeapon_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.livingWeapon) =
      { triggeredAbilities := Array.replicate k KeywordAbility.livingWeaponTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.livingWeapon)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.livingWeaponTrigger } by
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
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.livingWeapon) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.livingWeaponTrigger] } := by
      simp [ExpandedKeyword.merge, expand_livingWeapon]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace Game

/-- CR 113.7a / CR 702.92a: `staticLkiHasKeyword` for the Living weapon keyword tag checks
`KeywordAbility.hasLivingWeapon target.printed.keywords`. -/
theorem staticLkiHasKeyword_livingWeapon (target : GameObject) :
    staticLkiHasKeyword target (.param .livingWeapon) =
      KeywordAbility.hasLivingWeapon target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_livingWeapon_eq_hasLivingWeapon]
  cases KeywordAbility.hasLivingWeapon target.printed.keywords <;> rfl

end Game

namespace EvalExpr

/-- CR 702.92a: For any non-LKI live object `o`, `viewHasKeywordWith` with `hasKwExtra? = none`
evaluates `.param .livingWeapon` to `KeywordAbility.hasLivingWeapon` over `ops.kwOf?` (or
`st.baseKeywordsWithCounters o`). -/
theorem viewHasKeywordWith_live_livingWeapon (ops : CharacteristicOps)
    (hnoExtra : ops.hasKwExtra? = none) (st : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) :
    viewHasKeywordWith ops st (.live o) (.param .livingWeapon) =
      KeywordAbility.hasLivingWeapon (match ops.kwOf? with
        | some f => f st o
        | none => st.baseKeywordsWithCounters o) := by
  unfold viewHasKeywordWith
  simp only [hlki, Bool.false_eq_true, ↓reduceIte,
    KeywordAbility.hasTag_livingWeapon_eq_hasLivingWeapon, hnoExtra]
  cases KeywordAbility.hasLivingWeapon (match ops.kwOf? with
    | some f => f st o
    | none => st.baseKeywordsWithCounters o) <;> rfl

/-- CR 113.7a / CR 702.92a: `viewHasKeywordWith` on an LKI `EventObject` checks
`KeywordAbility.hasLivingWeapon eo.keywords`. -/
theorem viewHasKeywordWith_lki_livingWeapon (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.param .livingWeapon) =
      KeywordAbility.hasLivingWeapon eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_livingWeapon_eq_hasLivingWeapon]
  cases KeywordAbility.hasLivingWeapon eo.keywords <;> rfl

/-- CR 113.7a / CR 702.92a: `viewHasKeywordWith` on a live LKI-snapshot `GameObject` checks
`KeywordAbility.hasLivingWeapon o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_livingWeapon (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.param .livingWeapon) =
      KeywordAbility.hasLivingWeapon o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_livingWeapon o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of Living Weapon Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants Living weapon (Living weapon is not in the CR 122.1b list
of keyword counters). -/
theorem grantedKeyword?_ne_livingWeapon (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.livingWeapon :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.livingWeapon rfl

end CounterKind

namespace Game

private theorem livingWeaponCount_replicate_nonLivingWeapon (cnt : Nat) (kw : KeywordAbility)
    (hne : kw ≠ Keyword.livingWeapon) :
    KeywordAbility.livingWeaponCount (Array.replicate cnt kw) = 0 := by
  rw [livingWeaponCount_eq_countP, Array.toList_replicate]
  induction cnt with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.countP_cons]
    have hf : isLivingWeaponKw kw = false := by
      cases kw with
      | livingWeapon => exact absurd rfl hne
      | _ => rfl
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ih

/-- CR 122.1b: Keyword counters contribute `0` Living weapon instances. -/
theorem keywordCounterAbilities_livingWeaponCount_zero (o : GameObject) :
    KeywordAbility.livingWeaponCount (keywordCounterAbilities o) = 0 := by
  unfold keywordCounterAbilities
  split
  · rfl
  · rw [← Array.foldl_toList]
    have hnoLw : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.livingWeapon := by
      intro p hp heq
      have hfm : p ∈ CounterKind.all.filterMap (fun k => k.grantedKeyword?.map (k, ·)) := by
        simpa [CounterKind.keywordCounters] using hp
      rcases List.mem_filterMap.mp hfm with ⟨k, _, hkv⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hkv
      | some kw =>
        simp [hgk] at hkv
        have h2 : kw = p.2 := congrArg Prod.snd hkv
        exact CounterKind.grantedKeyword?_ne_livingWeapon k
          (hgk.trans (congrArg some (h2.trans heq)))
    suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ entries, p.2 ≠ Keyword.livingWeapon) →
        KeywordAbility.livingWeaponCount acc = 0 →
        KeywordAbility.livingWeaponCount
          (entries.foldl (fun acc (k, kw) =>
            let cnt := o.status.counterCount k
            if cnt > 0 then
              let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
              KeywordAbility.merge acc kwArr
            else acc) acc) = 0 by
      exact this CounterKind.keywordCounters.toList #[] hnoLw rfl
    intro entries
    induction entries with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hall hacc
      rcases p with ⟨k, kw⟩
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      split
      · rw [KeywordAbility.livingWeaponCount_merge, hacc, Nat.zero_add]
        have hkw : kw ≠ Keyword.livingWeapon := hall (k, kw) List.mem_cons_self
        split
        · exact livingWeaponCount_replicate_nonLivingWeapon _ kw hkw
        · exact livingWeaponCount_replicate_nonLivingWeapon 1 kw hkw
      · exact hacc

/-- CR 122.1b: Keyword counters on an object never grant Living weapon. -/
theorem keywordCounterAbilities_hasLivingWeapon_false (o : GameObject) :
    KeywordAbility.hasLivingWeapon (keywordCounterAbilities o) = false :=
  (KeywordAbility.livingWeaponCount_eq_zero_iff _).mp
    (keywordCounterAbilities_livingWeaponCount_zero o)

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 612.2 / 613.1a,c,f / 702.92a / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / CR 702.92a: Living weapon functions exclusively on the battlefield
(`zk == .battlefield`). -/
theorem keywordFunctionsInZone_livingWeapon (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.livingWeapon = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.92a: `expandedKeywordTriggers` expands a single `Living weapon` instance into its
`KeywordAbility.expand` enters-the-battlefield triggered ability. -/
theorem expandedKeywordTriggers_livingWeapon_singleton :
    expandedKeywordTriggers #[Keyword.livingWeapon] =
      (KeywordAbility.expand Keyword.livingWeapon).triggeredAbilities := rfl

/-- CR 113.2c / CR 702.92a: `expandedKeywordTriggers` preserves multiplicity for multiple
`Living weapon` instances so each triggers separately. -/
theorem expandedKeywordTriggers_livingWeapon_pair :
    expandedKeywordTriggers #[Keyword.livingWeapon, Keyword.livingWeapon] =
      (KeywordAbility.expand Keyword.livingWeapon).triggeredAbilities ++
        (KeywordAbility.expand Keyword.livingWeapon).triggeredAbilities := rfl

/-- CR 113.2c / CR 702.92a: Pushing `Keyword.livingWeapon` onto `ks` appends `livingWeaponTrigger`
onto `expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_livingWeapon (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.livingWeapon) =
      (expandedKeywordTriggers ks).push KeywordAbility.livingWeaponTrigger := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_shared,
    expandedKeywordTriggers_livingWeapon_singleton, KeywordAbility.expand_livingWeapon]
  rfl

/-- CR 113.2c / CR 702.92a: `expandedKeywordTriggers` on `k` instances of `Keyword.livingWeapon`
produces exactly `k` copies of `livingWeaponTrigger`. -/
theorem expandedKeywordTriggers_livingWeapon_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.livingWeapon) =
      Array.replicate k KeywordAbility.livingWeaponTrigger := by
  induction k with
  | zero => exact expandedKeywordTriggers_empty
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_livingWeapon, ih, Array.replicate_succ]

/-- Fast classifier for `.when` ETB triggers whose body is `.bind ⟨0⟩ (.create ..) (.permanent (.attach ..))`
(only `Job select`, `For Mirrodin!`, and `Living weapon` expand to this shape). -/
private def isWhenBindCreateAttachTriggerLw (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.effect.body with
  | .when, .zoneChange .., .bind ⟨0⟩ (.create ..) (.permanent (.attach ..)) => true
  | _, _, _ => false

private theorem isLivingWeaponTrigger_imp_whenBindCreateAttach (tr : TriggeredAbility)
    (h : KeywordAbility.isLivingWeaponTrigger tr = true) :
    isWhenBindCreateAttachTriggerLw tr = true := by
  unfold KeywordAbility.isLivingWeaponTrigger at h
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
                | attach _ _ _ => simp [isWhenBindCreateAttachTriggerLw, hw, hp, hb]
                | _ => simp [hw, hp, hb] at h
              | _ => simp [hw, hp, hb] at h
            | _ => simp [hw, hp, hb] at h
          | succ _ => simp [hw, hp, hb] at h
      | _ => simp [hw, hp, hb] at h
    | _ => simp [hw, hp] at h
  | _ => simp [hw] at h

private theorem array_filter_eq_empty_of_all_not_lw {α : Type} (xs : Array α) (p q : α → Bool)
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

private theorem expandKwTrigStep_filter_nonLivingWeapon_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.livingWeapon) :
    (expandKwTrigStep #[] k).filter KeywordAbility.isLivingWeaponTrigger = #[] := by
  rcases expandKwTrigStep_eq_or #[] k with h0 | h1
  · rw [h0]; rfl
  · rw [h1, Array.empty_append]
    cases k with
    | simple sk =>
      cases sk with
      | mechanic mk =>
        cases mk with
        | jobSelect =>
          -- `jobSelectHero` has one subtype `[.hero]` and colorless vs. `[.phyrexian, .germ]` black, so `rfl` closes it.
          rfl
        | forMirrodin =>
          -- `forMirrodinRebel` has one subtype `[.rebel]` and red vs. `[.phyrexian, .germ]` black, so `rfl` closes it.
          rfl
        | _ =>
          exact array_filter_eq_empty_of_all_not_lw _ KeywordAbility.isLivingWeaponTrigger
            isWhenBindCreateAttachTriggerLw isLivingWeaponTrigger_imp_whenBindCreateAttach rfl
      | playtest pk =>
        cases pk <;>
          exact array_filter_eq_empty_of_all_not_lw _ KeywordAbility.isLivingWeaponTrigger
            isWhenBindCreateAttachTriggerLw isLivingWeaponTrigger_imp_whenBindCreateAttach rfl
      | _ =>
        exact array_filter_eq_empty_of_all_not_lw _ KeywordAbility.isLivingWeaponTrigger
          isWhenBindCreateAttachTriggerLw isLivingWeaponTrigger_imp_whenBindCreateAttach rfl
    | livingWeapon => exact absurd rfl hnon
    | playtest pk =>
      cases pk <;>
        exact array_filter_eq_empty_of_all_not_lw _ KeywordAbility.isLivingWeaponTrigger
          isWhenBindCreateAttachTriggerLw isLivingWeaponTrigger_imp_whenBindCreateAttach rfl
    | counted ck _ =>
      cases ck <;>
        exact array_filter_eq_empty_of_all_not_lw _ KeywordAbility.isLivingWeaponTrigger
          isWhenBindCreateAttachTriggerLw isLivingWeaponTrigger_imp_whenBindCreateAttach rfl
    | gift kind =>
      cases kind <;>
        exact array_filter_eq_empty_of_all_not_lw _ KeywordAbility.isLivingWeaponTrigger
          isWhenBindCreateAttachTriggerLw isLivingWeaponTrigger_imp_whenBindCreateAttach rfl
    | mayhem cost =>
      have hno : expandKwTrigStep #[] (.mayhem cost) = #[] := rfl
      rw [hno, Array.empty_append] at h1
      rw [← h1]; rfl
    | _ =>
      exact array_filter_eq_empty_of_all_not_lw _ KeywordAbility.isLivingWeaponTrigger
        isWhenBindCreateAttachTriggerLw isLivingWeaponTrigger_imp_whenBindCreateAttach rfl

/-- CR 113.2c / CR 702.92a: Across ANY keyword array `ks` (containing Living weapon alongside
arbitrary other keywords, including `Job select` and `For Mirrodin!`), filtering
`expandedKeywordTriggers ks` by `isLivingWeaponTrigger` yields exactly
`Array.replicate (KeywordAbility.livingWeaponCount ks) KeywordAbility.livingWeaponTrigger` — proving
an exact multiplicity-preserving bijection with zero spurious Living weapon triggers from other
keywords. -/
theorem expandedKeywordTriggers_filter_isLivingWeaponTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isLivingWeaponTrigger =
      Array.replicate (KeywordAbility.livingWeaponCount ks) KeywordAbility.livingWeaponTrigger := by
  have hfApp : ∀ (u v : Array TriggeredAbility),
      (u ++ v).filter KeywordAbility.isLivingWeaponTrigger =
        u.filter KeywordAbility.isLivingWeaponTrigger ++
          v.filter KeywordAbility.isLivingWeaponTrigger := fun u v => by
    apply Array.ext'
    simp
  rw [expandedKeywordTriggers_eq_foldl, ← Array.foldl_toList, livingWeaponCount_eq_countP]
  suffices ∀ (xs : List KeywordAbility) (acc : Array TriggeredAbility),
      (xs.foldl expandKwTrigStep acc).filter KeywordAbility.isLivingWeaponTrigger =
        acc.filter KeywordAbility.isLivingWeaponTrigger ++
          Array.replicate (xs.countP isLivingWeaponKw) KeywordAbility.livingWeaponTrigger by
    simpa using this ks.toList #[]
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons, List.countP_cons]
    have hstep : expandKwTrigStep acc k = acc ++ expandKwTrigStep #[] k := by
      unfold expandKwTrigStep
      split <;> simp
    rw [ih, hstep, hfApp]
    by_cases hk : k = Keyword.livingWeapon
    · subst hk
      have hsing : (expandKwTrigStep #[] Keyword.livingWeapon).filter
          KeywordAbility.isLivingWeaponTrigger = #[KeywordAbility.livingWeaponTrigger] := by
        change (#[KeywordAbility.livingWeaponTrigger]).filter KeywordAbility.isLivingWeaponTrigger = _
        simp [KeywordAbility.isLivingWeaponTrigger_livingWeaponTrigger]
      rw [hsing]
      simp only [Keyword.livingWeapon, isLivingWeaponKw, ↓reduceIte]
      apply Array.ext'
      simp [List.replicate_succ]
    · have hf : isLivingWeaponKw k = false := by
        cases k with
        | livingWeapon => exact absurd rfl hk
        | _ => rfl
      rw [expandKwTrigStep_filter_nonLivingWeapon_empty k hk, Array.append_empty]
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- CR 702.92a: If `Keyword.livingWeapon ∈ ks`, then
`KeywordAbility.livingWeaponTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_livingWeapon_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.livingWeapon ∈ ks) :
    KeywordAbility.livingWeaponTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.livingWeaponCount ks :=
    (KeywordAbility.livingWeaponCount_pos_iff ks).mpr ((KeywordAbility.hasLivingWeapon_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.livingWeaponTrigger ∈
      Array.replicate (KeywordAbility.livingWeaponCount ks) KeywordAbility.livingWeaponTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isLivingWeaponTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

/-- CR 113.2c / CR 613.1f / CR 702.92a: Resolving dynamic protection placeholders preserves exact
`livingWeaponCount`. -/
theorem resolveProtectionKeywords_livingWeaponCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.livingWeaponCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.livingWeaponCount ks := by
  unfold resolveProtectionKeywords
  rw [← Array.foldl_toList, livingWeaponCount_eq_countP ks]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.livingWeaponCount
        (xs.foldl (fun acc k =>
          match k with
          | .protection .chosenCardType =>
            match src.status.chosenCardType with
            | some t => acc.push (.protection (.cardType t))
            | none => if dropUnchosen then acc else acc.push (.protection .chosenCardType)
          | .protection (.color .chosenOnSource) =>
            match src.status.chosenColor with
            | some c => acc.push (.protection (.color (.literal c)))
            | none => if dropUnchosen then acc else acc.push (.protection (.color .chosenOnSource))
          | .protection (.subtype .chosenOnSource) =>
            match src.status.chosenCreatureType with
            | some ty => acc.push (.protection (.subtype (.literal ty)))
            | none => if dropUnchosen then acc else acc.push (.protection (.subtype .chosenOnSource))
          | .protection .notInCommanderIdentity =>
            match cmdId? with
            | some cmdCI =>
              Color.all.foldl (fun a c =>
                if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) acc
            | none => if dropUnchosen then acc else acc.push (.protection .notInCommanderIdentity)
          | .hexproof (some (.color .chosenOnSource)) =>
            match src.status.chosenColor with
            | some c => acc.push (.hexproof (some (.color (.literal c))))
            | none => if dropUnchosen then acc else acc.push (.hexproof (some (.color .chosenOnSource)))
          | .hexproof (some (.subtype .chosenOnSource)) =>
            match src.status.chosenCreatureType with
            | some ty => acc.push (.hexproof (some (.subtype (.literal ty))))
            | none => if dropUnchosen then acc else acc.push (.hexproof (some (.subtype .chosenOnSource)))
          | other => acc.push other) acc) =
        KeywordAbility.livingWeaponCount acc + xs.countP isLivingWeaponKw by
    have h := this ks.toList #[]
    have hemp : KeywordAbility.livingWeaponCount #[] = 0 := rfl
    rw [hemp, Nat.zero_add] at h
    exact h
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons, List.countP_cons]
    have hcolorFold : ∀ (cs : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
        KeywordAbility.livingWeaponCount
          (cs.foldl (fun a c =>
            if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
          KeywordAbility.livingWeaponCount a := by
      intro cs cmdCI
      induction cs with
      | nil => intro a; rfl
      | cons c rs ihc =>
        intro a
        simp only [List.foldl_cons]
        rw [ihc]
        split
        · rfl
        · rw [livingWeaponCount_push]; rfl
    rw [ih]
    split
    · cases src.status.chosenCardType with
      | some t => dsimp only; rw [livingWeaponCount_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [livingWeaponCount_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [livingWeaponCount_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [livingWeaponCount_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [livingWeaponCount_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [livingWeaponCount_push]; rfl)
    · cases cmdId? with
      | some cmdCI => dsimp only; rw [hcolorFold]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [livingWeaponCount_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [livingWeaponCount_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [livingWeaponCount_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [livingWeaponCount_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [livingWeaponCount_push]; rfl)
    · cases k with
      | livingWeapon =>
        rw [livingWeaponCount_push]
        simp only [isLivingWeaponKw, ↓reduceIte]
        omega
      | _ =>
        rw [livingWeaponCount_push]
        simp only [isLivingWeaponKw, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- CR 613.1f / CR 702.92a: Resolving dynamic protection placeholders neither adds nor removes
Living weapon. -/
theorem resolveProtectionKeywords_hasLivingWeapon (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasLivingWeapon (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasLivingWeapon ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.livingWeaponCount_pos_iff, ← KeywordAbility.livingWeaponCount_pos_iff,
    resolveProtectionKeywords_livingWeaponCount src ks dropUnchosen cmdId?]

/-- CR 113.2c / CR 113.7a / CR 702.92a: `baseKeywordsWithCounters` on an LKI snapshot preserves
its exact `livingWeaponCount`. -/
theorem baseKeywordsWithCounters_lki_livingWeaponCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.livingWeaponCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.livingWeaponCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_livingWeaponCount o o.printed.keywords false

/-- CR 113.7a / CR 702.92a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
Living weapon presence. -/
theorem baseKeywordsWithCounters_lki_hasLivingWeapon (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasLivingWeapon (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasLivingWeapon o.printed.keywords := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.livingWeaponCount_pos_iff, ← KeywordAbility.livingWeaponCount_pos_iff,
    baseKeywordsWithCounters_lki_livingWeaponCount g o hlki]

/-- CR 708.2a / CR 122.1b / CR 113.2c / CR 702.92a: A face-down masked non-LKI permanent has base
`livingWeaponCount = 0` (printed Living weapon is hidden face down, and no keyword counter grants
Living weapon). -/
theorem baseKeywordsWithCounters_faceDown_livingWeaponCount_zero (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.livingWeaponCount (g.baseKeywordsWithCounters o) = 0 := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  exact keywordCounterAbilities_livingWeaponCount_zero o

/-- CR 708.2a / CR 122.1b / CR 702.92a: A face-down masked non-LKI permanent has no base
Living weapon. -/
theorem baseKeywordsWithCounters_faceDown_hasLivingWeapon_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasLivingWeapon (g.baseKeywordsWithCounters o) = false :=
  (KeywordAbility.livingWeaponCount_eq_zero_iff _).mp
    (baseKeywordsWithCounters_faceDown_livingWeaponCount_zero g o hlki hfd)

/-- CR 613.1a,c / CR 122.1b / CR 113.2c / CR 702.92a: On a face-up non-LKI object,
`baseKeywordsWithCounters` has the exact `livingWeaponCount` of its Layer-1 `baseCard`. -/
theorem baseKeywordsWithCounters_faceUp_livingWeaponCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.livingWeaponCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.livingWeaponCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.livingWeaponCount_merge, resolveProtectionKeywords_livingWeaponCount,
    keywordCounterAbilities_livingWeaponCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.livingWeaponCount_applyTextChanges]

/-- CR 613.1a,c / CR 122.1b / CR 702.92a: On a face-up non-LKI object, `baseKeywordsWithCounters`
has Living weapon if and only if its Layer-1 `baseCard` has Living weapon (unaffected by Layer-3
text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasLivingWeapon (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasLivingWeapon (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasLivingWeapon (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.livingWeaponCount_pos_iff, ← KeywordAbility.livingWeaponCount_pos_iff,
    baseKeywordsWithCounters_faceUp_livingWeaponCount g o hlki hfd]

/-- CR 113.2c / CR 113.7a / CR 702.92a: `Game.livingWeaponCount` on an LKI snapshot reads
`o.printed.keywords`. -/
theorem livingWeaponCount_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.livingWeaponCount o = KeywordAbility.livingWeaponCount o.printed.keywords := by
  unfold livingWeaponCount currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_livingWeaponCount o o.printed.keywords false

/-- CR 113.7a / CR 702.92a: `Game.hasLivingWeapon` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasLivingWeapon_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasLivingWeapon o = KeywordAbility.hasLivingWeapon o.printed.keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold hasLivingWeapon
  rw [← KeywordAbility.livingWeaponCount_pos_iff, ← KeywordAbility.livingWeaponCount_pos_iff]
  have h := livingWeaponCount_lkiSnapshot g o hlki
  unfold livingWeaponCount at h
  rw [h]

/-- CR 113.2c / CR 113.7a / CR 702.92a: `Game.livingWeaponCount` on `lkiEventObjectAsGameObject eo`
recovers `KeywordAbility.livingWeaponCount eo.keywords`. -/
theorem livingWeaponCount_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.livingWeaponCount (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.livingWeaponCount eo.keywords := by
  rw [livingWeaponCount_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.livingWeaponCount (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.livingWeaponCount kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [livingWeaponCount_push]
      rfl
  have hch : KeywordAbility.livingWeaponCount
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords) =
      KeywordAbility.livingWeaponCount eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte, KeywordAbility.livingWeaponCount_merge]
      rfl
  change KeywordAbility.livingWeaponCount (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.livingWeaponCount eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 113.7a / CR 702.92a: `Game.hasLivingWeapon` on `lkiEventObjectAsGameObject eo` recovers
`KeywordAbility.hasLivingWeapon eo.keywords`. -/
theorem hasLivingWeapon_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasLivingWeapon (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasLivingWeapon eo.keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold hasLivingWeapon
  rw [← KeywordAbility.livingWeaponCount_pos_iff, ← KeywordAbility.livingWeaponCount_pos_iff]
  have h := livingWeaponCount_lkiEventObjectAsGameObject g eo prepared
  unfold livingWeaponCount at h
  rw [h]

/-- CR 708.2a / CR 305.7 / CR 113.2c / CR 702.92a: `mkLayer6InitState` yields
`livingWeaponCount = 0` when face down or stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_livingWeaponCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.livingWeaponCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 := by
  unfold mkLayer6InitState
  simp only [↓reduceIte]
  split <;> rfl

/-- CR 708.2a / CR 305.7 / CR 702.92a: `mkLayer6InitState` masks all base Living weapon when face
down or stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_hasLivingWeapon (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasLivingWeapon
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  (KeywordAbility.livingWeaponCount_eq_zero_iff _).mp
    (mkLayer6InitState_masked_livingWeaponCount mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 612.2 / CR 613.1a,c,f / CR 113.2c / CR 702.92a: `mkLayer6InitState` on a face-up unstripped
object preserves the exact printed `livingWeaponCount` (including multiple printed Living weapon
instances, under arbitrary Layer-3 text changes `oTcs`) whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_livingWeaponCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.livingWeaponCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.livingWeaponCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_livingWeaponCount]
  split
  · rfl
  · exact KeywordAbility.livingWeaponCount_applyTextChanges oTcs bc.keywords

/-- CR 612.2 / CR 613.1a,c,f / CR 702.92a: `mkLayer6InitState` on a face-up unstripped object
preserves base Living weapon presence under arbitrary Layer-3 text changes `oTcs` whenever keywords
are tracked. -/
theorem mkLayer6InitState_faceUp_hasLivingWeapon (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasLivingWeapon
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasLivingWeapon bc.keywords := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.livingWeaponCount_pos_iff, ← KeywordAbility.livingWeaponCount_pos_iff,
    mkLayer6InitState_faceUp_livingWeaponCount mode trackKw hnotStat o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs]

/-- CR 613.1f / CR 113.2c / CR 702.92a: `"loses all abilities"` (`AbilityRemoval.all`) reduces
`livingWeaponCount` to `0`. -/
theorem applyLayer6Removal_all_livingWeaponCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.livingWeaponCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 := by
  simp [applyLayer6Removal, KeywordAbility.livingWeaponCount]

/-- CR 613.1f / CR 702.92a: `"loses all abilities"` removes all Living weapon. -/
theorem applyLayer6Removal_all_hasLivingWeapon (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasLivingWeapon (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  (KeywordAbility.livingWeaponCount_eq_zero_iff _).mp
    (applyLayer6Removal_all_livingWeaponCount trackKw isOnBf st)

/-- CR 613.1f / CR 113.2c / CR 702.92a: `"loses indestructible"` preserves exact
`livingWeaponCount`. -/
theorem applyLayer6Removal_loseIndestructible_livingWeaponCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.livingWeaponCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.livingWeaponCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_livingWeaponCount_eq]
    rfl
  · rfl

/-- CR 613.1f / CR 702.92a: `"loses indestructible"` leaves Living weapon presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasLivingWeapon (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasLivingWeapon (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasLivingWeapon st.kw := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.livingWeaponCount_pos_iff, ← KeywordAbility.livingWeaponCount_pos_iff,
    applyLayer6Removal_loseIndestructible_livingWeaponCount]

/-- CR 613.1f / CR 113.2c / CR 702.92a: `"loses [keywords]"` zeroes `livingWeaponCount` (removing
every Living weapon instance) whenever `Keyword.livingWeapon ∈ ks`. -/
theorem applyLayer6Removal_loseLivingWeapon_livingWeaponCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.livingWeapon ∈ ks) :
    KeywordAbility.livingWeaponCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 := by
  unfold applyLayer6Removal
  dsimp only
  simp only [↓reduceIte]
  rw [array_filter_livingWeaponCount_eq]
  split
  · next htrue =>
    exfalso
    rw [Bool.not_eq_true', ← Array.any_toList, Bool.eq_false_iff] at htrue
    apply htrue
    exact List.any_eq_true.mpr ⟨.livingWeapon, Array.mem_toList_iff.mpr hmem,
      (keyword_beq_livingWeapon_iff .livingWeapon).mpr rfl⟩
  · rfl

/-- CR 613.1f / CR 702.92a: `"loses [keywords]"` removes Living weapon whenever
`Keyword.livingWeapon ∈ ks`. -/
theorem applyLayer6Removal_loseLivingWeapon_hasLivingWeapon (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.livingWeapon ∈ ks) :
    KeywordAbility.hasLivingWeapon (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  (KeywordAbility.livingWeaponCount_eq_zero_iff _).mp
    (applyLayer6Removal_loseLivingWeapon_livingWeaponCount isOnBf ks st hmem)

/-- CR 613.1f / CR 113.2c / CR 702.92a: `"loses [keywords]"` preserves exact `livingWeaponCount`
whenever `Keyword.livingWeapon ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_livingWeaponCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.livingWeapon ∉ ks) :
    KeywordAbility.livingWeaponCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.livingWeaponCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_livingWeaponCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [Bool.not_eq_true', Bool.not_eq_false, ← Array.any_toList] at hfalse
      rcases List.any_eq_true.mp hfalse with ⟨r, hr, hmatch⟩
      cases r with
      | livingWeapon => exact hnot (Array.mem_toList_iff.mp hr)
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / CR 702.92a: `"loses [keywords]"` leaves Living weapon presence untouched whenever
`Keyword.livingWeapon ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_livingWeapon (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.livingWeapon ∉ ks) :
    KeywordAbility.hasLivingWeapon (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasLivingWeapon st.kw := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.livingWeaponCount_pos_iff, ← KeywordAbility.livingWeaponCount_pos_iff,
    applyLayer6Removal_loseKeywords_preserves_livingWeaponCount trackKw isOnBf ks st hnot]

/-- CR 613.1f / CR 113.2c / CR 702.92a: Layer-6 ability removals never increase
`livingWeaponCount`. -/
theorem applyLayer6Removal_livingWeaponCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.livingWeaponCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.livingWeaponCount st.kw := by
  cases rem with
  | none => exact Nat.le_refl _
  | all => simp [applyLayer6Removal, KeywordAbility.livingWeaponCount]
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_livingWeaponCount_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_livingWeaponCount_le st.kw _
    · exact Nat.le_refl _

/-- CR 613.1f / CR 702.92a: Any Layer-6 entry whose `addKw` contains Living weapon grants
Living weapon to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes
with `trackKw = true`). -/
theorem applyLayer6Entry_hasLivingWeapon_of_addLivingWeapon (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasLivingWeapon e.addKw = true) :
    KeywordAbility.hasLivingWeapon (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode <;> simp only [↓reduceIte] <;>
    exact (KeywordAbility.merge_hasLivingWeapon_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / CR 113.2c / CR 702.92a: Applying a non-removing Layer-6 entry (`e.rem = .none`)
with `trackKw = true` adds `e.addKw`'s `livingWeaponCount` cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_livingWeaponCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.livingWeaponCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.livingWeaponCount cur.kw + KeywordAbility.livingWeaponCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.livingWeaponCount_merge cur.kw e.addKw

/-- CR 101.2 / CR 613.1f / CR 113.2c / CR 702.92a: `finalizeLayer6State` (including CR 101.2
`cantHaveKeywords` filtering on the battlefield) never increases `livingWeaponCount`. -/
theorem finalizeLayer6State_livingWeaponCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.livingWeaponCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.livingWeaponCount st.kw := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.livingWeaponCount st'.kw ≤ KeywordAbility.livingWeaponCount st.kw := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_livingWeaponCount_le true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

/-- CR 101.2 / CR 612.2 / CR 613.1f / CR 702.92a: In `.full` mode, whenever
`Keyword.livingWeapon ∈ fin.kw` (having survived Layer-6 removals and CR 101.2 `cantHaveKeywords`
filtering), `finalizeLayer6State` includes the unmodified `KeywordAbility.livingWeaponTrigger`
(creating a 0/0 black Phyrexian Germ creature token regardless of Layer-3 text changes `oTcs`) in
`fin.triggers`. -/
theorem finalizeLayer6State_full_livingWeapon_triggers (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    Keyword.livingWeapon ∈ fin.kw → KeywordAbility.livingWeaponTrigger ∈ fin.triggers := by
  intro fin hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.livingWeaponTrigger ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_livingWeapon_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hkw))))

/-- CR 113.2c / CR 612.2 / CR 613.1f / CR 702.92a: In `.full` mode, the number of
`livingWeaponTrigger` entries in the finalized `triggers` array is always at least
`KeywordAbility.livingWeaponCount fin.kw` (one separate `livingWeaponTrigger` per finalized
Living weapon instance, unaffected by Layer-3 text changes `oTcs`). -/
theorem finalizeLayer6State_full_livingWeaponTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.livingWeaponCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isLivingWeaponTrigger).size := by
  intro fin
  change KeywordAbility.livingWeaponCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isLivingWeaponTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isLivingWeaponTrigger).size =
        (u.filter KeywordAbility.isLivingWeaponTrigger).size +
          (v.filter KeywordAbility.isLivingWeaponTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isLivingWeaponTrigger =
        u.filter KeywordAbility.isLivingWeaponTrigger ++
          v.filter KeywordAbility.isLivingWeaponTrigger := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isLivingWeaponTrigger, Array.size_replicate]
  omega

/-- CR 613.1f / CR 702.92a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasLivingWeapon`. -/
theorem evalLayer6Fast_hasLivingWeapon_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasLivingWeapon (g.evalLayer6Fast o).kw =
      KeywordAbility.hasLivingWeapon (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasLivingWeapon (g.evalLayer6Fast_kw o)

/-- CR 113.2c / CR 613.1f / CR 702.92a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.livingWeaponCount` over `.kw`. -/
theorem evalLayer6Fast_livingWeaponCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.livingWeaponCount (g.evalLayer6Fast o).kw =
      KeywordAbility.livingWeaponCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.livingWeaponCount (g.evalLayer6Fast_kw o)

/-- CR 113.2c / CR 613.1f / CR 702.92a: `Game.triggeredAbilities g o` agrees with full Layer-6
evaluation `(g.evalLayer6 o).triggers` (preserving all expanded Living weapon triggers). -/
theorem triggeredAbilities_eq_evalLayer6_livingWeapon (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / CR 613.1f / CR 702.92a: `Game.snapshot g o` records the exact Layer-6
Living weapon presence of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasLivingWeapon_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasLivingWeapon (g.snapshot o).keywords =
      KeywordAbility.hasLivingWeapon (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / CR 613.1f / CR 702.92a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Living weapon presence. -/
theorem snapshot_hasLivingWeapon_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasLivingWeapon (g.snapshot o).keywords =
      KeywordAbility.hasLivingWeapon (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasLivingWeapon_eq_evalLayer6 g o

/-- CR 113.2c / CR 113.7a / CR 613.1f / CR 702.92a: `Game.snapshot g o` agrees with full Layer-6
evaluation `g.evalLayer6 o` on keyword-array `livingWeaponCount`. -/
theorem snapshot_livingWeaponCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.livingWeaponCount (g.snapshot o).keywords =
      KeywordAbility.livingWeaponCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_livingWeaponCount_eq_evalLayer6 g o

/-- CR 113.2c / CR 113.7a / CR 613.1f / CR 702.92a: `Game.snapshot g o` records the exact Layer-6
triggered abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_livingWeapon (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / CR 702.92a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its Layer-6 Living weapon presence. -/
theorem hasLivingWeapon_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.hasLivingWeapon (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.hasLivingWeapon (g.evalLayer6 o).kw := by
  rw [hasLivingWeapon_lkiEventObjectAsGameObject, snapshot_hasLivingWeapon_eq_evalLayer6]

/-- CR 113.2c / CR 113.7a / CR 702.92a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its exact Layer-6 `livingWeaponCount`. -/
theorem livingWeaponCount_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.livingWeaponCount (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.livingWeaponCount (g.evalLayer6 o).kw := by
  rw [livingWeaponCount_lkiEventObjectAsGameObject, snapshot_livingWeaponCount_eq_evalLayer6]

end Game
end Mtg.Engine
