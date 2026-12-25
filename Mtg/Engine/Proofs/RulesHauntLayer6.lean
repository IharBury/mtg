import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.55 Haunt AST, Cumulativity, Counter, Zone-Scope & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesHauntLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.55 (Haunt)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.55a** (AST, `MechanicKeyword.haunt` / `SimpleKeyword.mechanic .haunt` canonical
  Oracle name `"haunt"` and parsing across lowercase/title/uppercase forms, `KeywordTag`
  matching and `hasTag` equivalence with `KeywordAbility.hasHaunt`, exact
  `KeywordAbility.expand Keyword.haunt` producing both `hauntPermanentTrigger` (permanent
  battlefield → graveyard trigger, `activeZones = #[.battlefield]`, `usesLookBack = true`)
  and `hauntSpellTrigger` (instant/sorcery stack → graveyard during resolution trigger,
  `activeZones = #[.stack]`, `usesLookBack = true`) with zero static, activated,
  special-action, additional-cost, alternative-cost, or spell-instruction expansions,
  mandatory 1-target creature slot `TargetSpec.creature` per CR 115.1d / 603.3d,
  `grouping = .perOccurrence` per CR 603.2c, `limit = .unlimited`, `isManaAbility = false`
  per CR 605.1b, `isManaSpentCastScry = false`, Layer-3 text-change invariance across
  `Keyword.haunt`, `hasHaunt`, and `hauntCount` per CR 612.2 / 613.1c, and `EventObject` /
  `staticLkiHasKeyword` / `viewHasKeywordWith` LKI consistency)
- **CR 702.55b–c** (`TriggerPattern.hauntedCreatureDies` structural flags: `usesLookBack = true`,
  `defaultWord = .when`, `label = "haunt trigger"`, `isAttackTrigger = false`,
  `triggersOnActivatedManaAbilityOrManaAdded = false`, and Layer-3 text-change invariance;
  `ObjectChange.hauntingId` reducer and `Game.snapshot` `hauntingId` preservation)
- **CR 113.2c / 702.55a** (cumulative multiplicity of multiple haunt instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.haunt` instance additively,
  `KeywordAbility.hauntCount` exact additivity across `add`, `merge`, `Array.replicate`,
  and exact `expandedKeywordTriggers` bijections for both `hauntPermanentTrigger` and
  `hauntSpellTrigger` across arbitrary keyword arrays)
- **CR 122.1b** (absence of haunt keyword counters: `CounterKind.grantedKeyword?_ne_haunt`,
  `keywordCounterAbilities_hasHaunt_false`, and `keywordCounterAbilities_hauntCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.55a / 702.178b / 708.2a**
  (CR 113.6 / 702.55a / 702.178b battlefield-and-stack zone scope in `keywordFunctionsInZone`,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState`
  face-down/stripped masking and face-up multiplicity preservation, `applyLayer6Removal` across
  `.all`, `.loseIndestructible`, and selective `.loseKeywords`, `applyLayer6Entry` cumulative
  addition, `finalizeLayer6State` CR 101.2 `cantHaveKeywords` suppression and `.full`-mode
  trigger preservation for both permanent and spell haunt triggers, `evalLayer6Fast` vs.
  `evalLayer6` agreement, and `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesHaunt`, which adds CR 702.55a–c runtime trigger-pattern
matching (permanent dies, instant/sorcery resolving to graveyard, and exile-zone
`hauntedCreatureDies`), CR 603.2d trigger doubling, CR 800.4d departed-controller suppression,
`finishExileMove` `hauntingId` assignment, and CR 400.7 zone-change `hauntingId` reset.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- Structural recognizer for `MoveMods` having ONLY `hauntTarget? = some (.target 0)` and all other
fields at their defaults (kernel-reducible without `BEq ObjectExpr`). -/
def isHauntTargetOnlyMods (mods : MoveMods) : Bool :=
  !mods.tapped && !mods.attacking && mods.attackingPlayer?.isNone && !mods.goaded &&
  mods.attachTo?.isNone && mods.enterCounters.isEmpty && mods.enterCountersIf.isEmpty &&
  !mods.enterFaceDown && !mods.enterAsManifest && !mods.enterAsCloak && !mods.assimilateOnEnter &&
  !mods.cantBeRegenerated && !mods.mayTransformOnEnter && !mods.exileUntilSourceLeaves &&
  !mods.linkToSource && !mods.championExile && mods.delayedReturn?.isNone &&
  mods.grantPlayPerm?.isNone && mods.choice?.isNone && !mods.shuffleAfter &&
  mods.enterTypeMod?.isNone && mods.enterColorMod?.isNone && mods.enterAsPredefined?.isNone &&
  mods.enterKeywords.isEmpty && mods.enterKeywordsUntilEot.isEmpty && !mods.enterLoseAllAbilities &&
  !mods.grantSuspend && !mods.exileUntilOpponentBecomesMonarch && !mods.exileIfWouldLeaveBattlefield &&
  !mods.enterTransformed && mods.enterTappedAndAttackingIf?.isNone && !mods.sameDefenderAsCostPaid &&
  !mods.shuffleTransformed && !mods.mayEnterFaceDown && !mods.enterFaceDownAsForestLand &&
  !mods.enterFaceDownAsCyberman && !mods.controllerMayLookAt && !mods.becomesPlotted &&
  !mods.becomesForetold && mods.enterAsEnchant?.isNone && mods.blocking?.isNone &&
  (match mods.hauntTarget? with | some (.target 0) => true | _ => false) &&
  !mods.craftReturn && !mods.onlyEnchantCreatures

/-- Structural recognizer matching exclusively `KeywordAbility.hauntPermanentTrigger`. -/
def isHauntPermanentTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .when,
    .zoneChange (.sameAs .this) (.inZones fz) (.inZones tz) none none none none,
    .perOccurrence, none, [.battlefield], .unlimited,
    [{ domain := .object { zones := #[.battlefield], owner := .any } (.hasType .creature),
       count := .exact 1, division? := none, groupConstraint? := none, forEach? := none,
       onlyIf? := none, xBound? := none, atRandom := false, chooser? := none,
       altDomainIf? := none, altCountIf? := none, forEachSkipEmpty := false }],
    [],
    .moveZone .this .exile .exile mods =>
    match fz.zones.toList, fz.owner, tz.zones.toList, tz.owner with
    | [.battlefield], .any, [.graveyard], .any => isHauntTargetOnlyMods mods
    | _, _, _, _ => false
  | _, _, _, _, _, _, _, _, _ => false

/-- Structural recognizer matching exclusively `KeywordAbility.hauntSpellTrigger`. -/
def isHauntSpellTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .when,
    .zoneChange (.all ps) (.inZones fz) (.inZones tz) (some .resolve) none none none,
    .perOccurrence, none, [.stack], .unlimited,
    [{ domain := .object { zones := #[.battlefield], owner := .any } (.hasType .creature),
       count := .exact 1, division? := none, groupConstraint? := none, forEach? := none,
       onlyIf? := none, xBound? := none, atRandom := false, chooser? := none,
       altDomainIf? := none, altCountIf? := none, forEachSkipEmpty := false }],
    [],
    .moveZone .this .exile .exile mods =>
    match ps.toList, fz.zones.toList, fz.owner, tz.zones.toList, tz.owner with
    | [.sameAs .this, .any qs], [.stack], .any, [.graveyard], .any =>
      match qs.toList with
      | [.hasType .instant, .hasType .sorcery] => isHauntTargetOnlyMods mods
      | _ => false
    | _, _, _, _, _ => false
  | _, _, _, _, _, _, _, _, _ => false

theorem isHauntPermanentTrigger_perm :
    isHauntPermanentTrigger hauntPermanentTrigger = true := rfl

theorem isHauntPermanentTrigger_spell :
    isHauntPermanentTrigger hauntSpellTrigger = false := rfl

theorem isHauntSpellTrigger_spell :
    isHauntSpellTrigger hauntSpellTrigger = true := rfl

theorem isHauntSpellTrigger_perm :
    isHauntSpellTrigger hauntPermanentTrigger = false := rfl

end KeywordAbility

/-! ### Private Helpers for `Keyword.haunt` -/

private theorem array_filter_hauntCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.hauntCount (ks.filter p) =
      if p Keyword.haunt then KeywordAbility.hauntCount ks else 0 :=
  KeywordAbility.array_filter_countSimple_eq (.mechanic .haunt) ks p

private theorem foldl_hauntCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.haunt then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.haunt then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.haunt) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

/-! ### 1. CR 702.55a–c — AST, Canonical Name, Parsing, Tag Matching, Expansion & Text-Change Invariance -/

namespace MechanicKeyword

/-- CR 702.55a: Canonical Oracle text name of `MechanicKeyword.haunt`. -/
theorem haunt_oracleName : MechanicKeyword.haunt.oracleName = "haunt" := rfl

/-- CR 702.55a: `MechanicKeyword.ofName?` recognizes `"haunt"` and round-trips `oracleName`. -/
theorem haunt_ofName_oracleName :
    MechanicKeyword.ofName? MechanicKeyword.haunt.oracleName = some .haunt := rfl

/-- CR 702.55a: `MechanicKeyword.haunt` belongs to `MechanicKeyword.all`. -/
theorem haunt_mem_all : MechanicKeyword.haunt ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .haunt

/-- CR 113.2c / 702.55a: `MechanicKeyword.haunt` is cumulative (multiple instances trigger separately). -/
theorem haunt_isCumulative : MechanicKeyword.haunt.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.55a: Canonical Oracle text name of `SimpleKeyword.mechanic .haunt`. -/
theorem haunt_oracleName : (SimpleKeyword.mechanic .haunt).oracleName = "haunt" := rfl

/-- CR 702.55a: `SimpleKeyword.ofName?` parses `"haunt"`, `"Haunt"`, and `"HAUNT"`. -/
theorem haunt_ofName_cases :
    SimpleKeyword.ofName? "haunt" = some (.mechanic .haunt) ∧
    SimpleKeyword.ofName? "Haunt" = some (.mechanic .haunt) ∧
    SimpleKeyword.ofName? "HAUNT" = some (.mechanic .haunt) := by
  have htr0 : "haunt".trimAscii.copy = "haunt" :=
    trimAscii_copy_eq_self_of_ends_non_ws "haunt" (by decide) (by decide)
  have hlow0 : "haunt".map Char.toLower = "haunt" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  have h0 : SimpleKeyword.ofName? "haunt" = some (.mechanic .haunt) := by
    unfold SimpleKeyword.ofName?
    rw [htr0, hlow0]
    change (match MechanicKeyword.ofName? MechanicKeyword.haunt.oracleName with
      | some m => some (SimpleKeyword.mechanic m)
      | none => (PlaytestSimpleKeyword.ofName? "haunt").map SimpleKeyword.playtest) =
        some (SimpleKeyword.mechanic .haunt)
    rw [MechanicKeyword.haunt_ofName_oracleName]
  refine ⟨h0, ?_, ?_⟩
  · have htr : "Haunt".trimAscii.copy = "Haunt" :=
      trimAscii_copy_eq_self_of_ends_non_ws "Haunt" (by decide) (by decide)
    have hlow : "Haunt".map Char.toLower = "haunt" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    have heq : SimpleKeyword.ofName? "Haunt" = SimpleKeyword.ofName? "haunt" := by
      unfold SimpleKeyword.ofName?; rw [htr, htr0, hlow, hlow0]
    exact heq.trans h0
  · have htr : "HAUNT".trimAscii.copy = "HAUNT" :=
      trimAscii_copy_eq_self_of_ends_non_ws "HAUNT" (by decide) (by decide)
    have hlow : "HAUNT".map Char.toLower = "haunt" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    have heq : SimpleKeyword.ofName? "HAUNT" = SimpleKeyword.ofName? "haunt" := by
      unfold SimpleKeyword.ofName?; rw [htr, htr0, hlow, hlow0]
    exact heq.trans h0

/-- CR 113.2c / 702.55a: `SimpleKeyword.mechanic .haunt` is cumulative. -/
theorem haunt_isCumulative : (SimpleKeyword.mechanic .haunt).isCumulative = true := rfl

end SimpleKeyword

namespace ZoneEndpointSpec

private theorem battlefield_isBattlefieldOnly_ht :
    ZoneEndpointSpec.battlefield.isBattlefieldOnly = true := by
  simp [ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
  rfl

private theorem stack_isBattlefieldOnly_ht :
    ZoneEndpointSpec.stack.isBattlefieldOnly = false := by
  simp [ZoneEndpointSpec.stack, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
  rfl

private theorem stack_isStackOnly_ht :
    ZoneEndpointSpec.stack.isStackOnly = true := by
  simp [ZoneEndpointSpec.stack, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isStackOnly]
  rfl

private theorem graveyard_isBattlefieldOnly_ht :
    ZoneEndpointSpec.graveyard.isBattlefieldOnly = false := by
  simp [ZoneEndpointSpec.graveyard, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
  rfl

private theorem graveyard_isGraveyardOnly_ht :
    ZoneEndpointSpec.graveyard.isGraveyardOnly = true := by
  simp [ZoneEndpointSpec.graveyard, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isGraveyardOnly]
  rfl

end ZoneEndpointSpec

namespace TriggerPattern

/-- CR 702.55a / 608.2n / 113.6: Structural properties of `TriggerPattern.thisSpellResolvedToGraveyard`. -/
theorem thisSpellResolvedToGraveyard_flags :
    TriggerPattern.thisSpellResolvedToGraveyard.usesLookBack = true ∧
    TriggerPattern.thisSpellResolvedToGraveyard.defaultWord = .when ∧
    TriggerPattern.thisSpellResolvedToGraveyard.isAttackTrigger = false ∧
    TriggerPattern.thisSpellResolvedToGraveyard.triggersOnActivatedManaAbilityOrManaAdded = false := by
  have hlb : TriggerPattern.thisSpellResolvedToGraveyard.usesLookBack = true := by
    unfold TriggerPattern.thisSpellResolvedToGraveyard TriggerPattern.usesLookBack
    rw [ZoneEndpointSpec.stack_isStackOnly_ht, ZoneEndpointSpec.graveyard_isGraveyardOnly_ht]
    have hres : (some ZoneVerb.resolve == some ZoneVerb.resolve) = true := rfl
    rw [hres]
    simp only [Bool.true_and, Bool.or_true]
  exact ⟨hlb, rfl, rfl, rfl⟩

/-- CR 702.55b–c / 603.10a: Structural properties of `TriggerPattern.hauntedCreatureDies`. -/
theorem hauntedCreatureDies_flags :
    TriggerPattern.hauntedCreatureDies.usesLookBack = true ∧
    TriggerPattern.hauntedCreatureDies.defaultWord = .when ∧
    TriggerPattern.hauntedCreatureDies.label = "haunt trigger" ∧
    TriggerPattern.hauntedCreatureDies.isAttackTrigger = false ∧
    TriggerPattern.hauntedCreatureDies.triggersOnActivatedManaAbilityOrManaAdded = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CR 612.2 / 702.55c: Empty text changes leave `TriggerPattern.hauntedCreatureDies` unchanged. -/
theorem applyTextChanges_empty_hauntedCreatureDies :
    HasTextChange.applyTextChanges #[] TriggerPattern.hauntedCreatureDies =
      TriggerPattern.hauntedCreatureDies := rfl

end TriggerPattern

namespace KeywordAbility

/-- CR 702.55a: `KeywordAbility.ofSimpleName?` parses `"haunt"`, `"Haunt"`, and `"HAUNT"`. -/
theorem ofSimpleName?_haunt :
    KeywordAbility.ofSimpleName? "haunt" = some Keyword.haunt ∧
    KeywordAbility.ofSimpleName? "Haunt" = some Keyword.haunt ∧
    KeywordAbility.ofSimpleName? "HAUNT" = some Keyword.haunt := by
  have htr0 : "haunt".trimAscii.copy = "haunt" :=
    trimAscii_copy_eq_self_of_ends_non_ws "haunt" (by decide) (by decide)
  have hlow0 : "haunt".map Char.toLower = "haunt" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  have h0 : KeywordAbility.ofSimpleName? "haunt" = some Keyword.haunt := by
    unfold KeywordAbility.ofSimpleName?
    rw [htr0, hlow0]; dsimp only; rw [SimpleKeyword.haunt_ofName_cases.1]; rfl
  refine ⟨h0, ?_, ?_⟩
  · have htr : "Haunt".trimAscii.copy = "Haunt" :=
      trimAscii_copy_eq_self_of_ends_non_ws "Haunt" (by decide) (by decide)
    have hlow : "Haunt".map Char.toLower = "haunt" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    have heq : KeywordAbility.ofSimpleName? "Haunt" = KeywordAbility.ofSimpleName? "haunt" := by
      unfold KeywordAbility.ofSimpleName?; rw [htr, htr0, hlow, hlow0]
    exact heq.trans h0
  · have htr : "HAUNT".trimAscii.copy = "HAUNT" :=
      trimAscii_copy_eq_self_of_ends_non_ws "HAUNT" (by decide) (by decide)
    have hlow : "HAUNT".map Char.toLower = "haunt" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    have heq : KeywordAbility.ofSimpleName? "HAUNT" = KeywordAbility.ofSimpleName? "haunt" := by
      unfold KeywordAbility.ofSimpleName?; rw [htr, htr0, hlow, hlow0]
    exact heq.trans h0

/-- CR 702.55a: `KeywordAbility.hasHaunt ks = true` iff `Keyword.haunt ∈ ks`. -/
theorem hasHaunt_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasHaunt ks = true ↔ Keyword.haunt ∈ ks :=
  hasSimple_iff_mem (.mechanic .haunt) ks

/-- CR 702.55a: A `KeywordAbility` matches `KeywordTag.simple (.mechanic .haunt)` iff it is
`Keyword.haunt`. -/
theorem matchesTag_haunt_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .haunt)) = true ↔ kw = Keyword.haunt :=
  matchesTag_eq_simple_iff (.mechanic .haunt) kw

/-- CR 702.55a: `KeywordAbility.hasTag ks (.simple (.mechanic .haunt))` equals
`KeywordAbility.hasHaunt ks`. -/
theorem hasTag_haunt_eq_hasHaunt (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .haunt)) = KeywordAbility.hasHaunt ks :=
  hasTag_simple_eq_hasSimple (.mechanic .haunt) ks

/-- CR 702.55a: Exact expansion of `Keyword.haunt` into `#[hauntPermanentTrigger, hauntSpellTrigger]`
with zero static, activated, special-action, cost, or spell-instruction components. -/
theorem expand_haunt :
    KeywordAbility.expand Keyword.haunt =
      { triggeredAbilities := #[hauntPermanentTrigger, hauntSpellTrigger] } := rfl

/-- CR 702.55a / 113.6 / 115.1d / 603.2c / 603.4 / 603.10a / 605.1b: Structural flags of
`KeywordAbility.hauntPermanentTrigger`. -/
theorem hauntPermanentTrigger_flags :
    hauntPermanentTrigger.word = .when ∧
    hauntPermanentTrigger.pattern = TriggerPattern.thisDies ∧
    hauntPermanentTrigger.pattern.usesLookBack = true ∧
    hauntPermanentTrigger.pattern.isAttackTrigger = false ∧
    hauntPermanentTrigger.activeZones = #[.battlefield] ∧
    hauntPermanentTrigger.interveningIf? = none ∧
    hauntPermanentTrigger.effect.targets = TargetSpec.creature ∧
    hauntPermanentTrigger.effect.targets.slots.size = 1 ∧
    hauntPermanentTrigger.grouping = .perOccurrence ∧
    hauntPermanentTrigger.limit = .unlimited ∧
    hauntPermanentTrigger.isManaAbility = false ∧
    hauntPermanentTrigger.isManaSpentCastScry = false := by
  have hlb : hauntPermanentTrigger.pattern.usesLookBack = true := by
    unfold hauntPermanentTrigger TriggerPattern.thisDies TriggerPattern.permanentDies
      TriggerPattern.usesLookBack
    rw [ZoneEndpointSpec.battlefield_isBattlefieldOnly_ht,
      ZoneEndpointSpec.graveyard_isBattlefieldOnly_ht]
    simp only [Bool.not_false, Bool.true_and, Bool.or_true, Bool.true_or]
  have hmana : hauntPermanentTrigger.isManaAbility = false := by
    unfold TriggeredAbility.isManaAbility
    simp only [hauntPermanentTrigger, TriggerPattern.thisDies, TriggerPattern.permanentDies,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded, Bool.and_false, Bool.false_and]
  exact ⟨rfl, rfl, hlb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- CR 702.55a / 113.6 / 115.1d / 603.2c / 603.4 / 605.1b / 608.2n: Structural flags of
`KeywordAbility.hauntSpellTrigger`. -/
theorem hauntSpellTrigger_flags :
    hauntSpellTrigger.word = .when ∧
    hauntSpellTrigger.pattern = TriggerPattern.thisSpellResolvedToGraveyard ∧
    hauntSpellTrigger.pattern.usesLookBack = true ∧
    hauntSpellTrigger.pattern.isAttackTrigger = false ∧
    hauntSpellTrigger.activeZones = #[.stack] ∧
    hauntSpellTrigger.interveningIf? = none ∧
    hauntSpellTrigger.effect.targets = TargetSpec.creature ∧
    hauntSpellTrigger.effect.targets.slots.size = 1 ∧
    hauntSpellTrigger.grouping = .perOccurrence ∧
    hauntSpellTrigger.limit = .unlimited ∧
    hauntSpellTrigger.isManaAbility = false ∧
    hauntSpellTrigger.isManaSpentCastScry = false := by
  have hmana : hauntSpellTrigger.isManaAbility = false := by
    unfold TriggeredAbility.isManaAbility
    simp only [hauntSpellTrigger, TriggerPattern.thisSpellResolvedToGraveyard,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded, Bool.and_false, Bool.false_and]
  exact ⟨rfl, rfl, TriggerPattern.thisSpellResolvedToGraveyard_flags.1, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, hmana, rfl⟩

/-- CR 612.2 / 613.1c / 702.55a: Text-changing effects leave `Keyword.haunt` unchanged. -/
theorem applyTextChanges_haunt (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.haunt = Keyword.haunt := by
  change (if tcs.isEmpty then Keyword.haunt else Keyword.haunt) = Keyword.haunt
  split <;> rfl

/-- CR 612.2 / 613.1c / 702.55a: Text-changing effects preserve `KeywordAbility.hasHaunt`. -/
theorem hasHaunt_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasHaunt (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasHaunt ks :=
  hasSimple_applyTextChanges (.mechanic .haunt) tcs ks

/-- CR 612.2 / 613.1c / 113.2c / 702.55a: Text-changing effects preserve exact `hauntCount`. -/
theorem hauntCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hauntCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hauntCount ks :=
  countSimple_applyTextChanges (.mechanic .haunt) tcs ks

/-! ### 2. CR 113.2c / 702.55a — Cumulative Multiplicity Across `add`, `merge` & `Array.replicate` -/

theorem hauntCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.hauntCount ks ↔ KeywordAbility.hasHaunt ks = true :=
  countSimple_pos_iff (.mechanic .haunt) ks

theorem hauntCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.hauntCount ks = 0 ↔ KeywordAbility.hasHaunt ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasHaunt ks with
    | false => rfl
    | true =>
      have hpos := (hauntCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple (.mechanic .haunt)

/-- CR 113.2c / 702.55a: Adding `Keyword.haunt` always appends a new instance. -/
theorem add_haunt (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.haunt = ks.push Keyword.haunt := rfl

/-- CR 113.2c / 702.55a: `KeywordAbility.add` increments `hauntCount` by 1 when adding `Keyword.haunt`
and preserves it when adding any other keyword. -/
theorem hauntCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hauntCount (KeywordAbility.add ks k) =
      KeywordAbility.hauntCount ks + (if k == Keyword.haunt then 1 else 0) := by
  by_cases hk : k = Keyword.haunt
  · subst hk
    rw [add_haunt]
    change KeywordAbility.countSimple (ks.push Keyword.haunt) (.mechanic .haunt) = _
    rw [countSimple_push]
    rfl
  · have hbeq : (k == KeywordAbility.simple (.mechanic .haunt)) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .haunt)).mp h)
    have hbeq' : (k == Keyword.haunt) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · change KeywordAbility.countSimple (ks.push k) (.mechanic .haunt) = _
      rw [countSimple_push, hbeq]; rfl
    · rfl

/-- CR 113.2c / 702.55a: `KeywordAbility.merge` sums `hauntCount` additively across both arrays. -/
theorem hauntCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.hauntCount (KeywordAbility.merge a b) =
      KeywordAbility.hauntCount a + KeywordAbility.hauntCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.hauntCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.hauntCount acc +
          xs.foldl (fun n k => if k == Keyword.haunt then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), hauntCount_add]
      rw [foldl_hauntCount_add_init rest (if k == Keyword.haunt then 1 else 0)]
      cases (k == Keyword.haunt) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.hauntCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 113.2c / 702.55a: `KeywordAbility.merge` has haunt iff either input has haunt. -/
theorem merge_hasHaunt_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasHaunt (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasHaunt a = true ∨ KeywordAbility.hasHaunt b = true :=
  merge_hasSimple_iff (.mechanic .haunt) a b

/-- CR 113.2c / 702.55a: `KeywordAbility.hauntCount (Array.replicate k Keyword.haunt) = k`. -/
theorem hauntCount_replicate (k : Nat) :
    KeywordAbility.hauntCount (Array.replicate k Keyword.haunt) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.haunt =
        (Array.replicate n Keyword.haunt).push Keyword.haunt := by
      apply Array.ext'; simp [List.replicate_succ']
    rw [hrep]
    change KeywordAbility.countSimple ((Array.replicate n Keyword.haunt).push Keyword.haunt) (.mechanic .haunt) = n + 1
    rw [countSimple_push]
    change KeywordAbility.hauntCount (Array.replicate n Keyword.haunt) + 1 = n + 1
    rw [ih]

end KeywordAbility

namespace EventObject

theorem hasSimpleKeyword_haunt_eq_hasHaunt (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .haunt) = KeywordAbility.hasHaunt eo.keywords := rfl

theorem hasSimpleKeyword_haunt_iff (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .haunt) = true ↔ Keyword.haunt ∈ eo.keywords :=
  KeywordAbility.hasHaunt_iff_mem eo.keywords

end EventObject

namespace Game

theorem staticLkiHasKeyword_haunt (target : GameObject) :
    staticLkiHasKeyword target (.simple (.mechanic .haunt)) =
      KeywordAbility.hasHaunt target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_haunt_eq_hasHaunt]
  cases KeywordAbility.hasHaunt target.printed.keywords <;> rfl

end Game

namespace EvalExpr

theorem viewHasKeywordWith_lki_haunt (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple (.mechanic .haunt)) =
      KeywordAbility.hasHaunt eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_haunt_eq_hasHaunt]
  cases KeywordAbility.hasHaunt eo.keywords <;> rfl

theorem viewHasKeywordWith_live_lkiSnapshot_haunt (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple (.mechanic .haunt)) =
      KeywordAbility.hasHaunt o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_haunt o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of Haunt Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants haunt. -/
theorem grantedKeyword?_ne_haunt (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.haunt :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.haunt rfl

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant haunt. -/
theorem keywordCounterAbilities_hasHaunt_false (o : GameObject) :
    KeywordAbility.hasHaunt (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .haunt)
    CounterKind.grantedKeyword?_ne_haunt o

/-- CR 122.1b: Keyword counters contribute `0` haunt instances. -/
theorem keywordCounterAbilities_hauntCount_zero (o : GameObject) :
    KeywordAbility.hauntCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .haunt)
    CounterKind.grantedKeyword?_ne_haunt o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.55a–c / 702.178b / 708.2a — Zone Scope, Trigger Bijection, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / 702.55a / 702.178b: Haunt functions on the battlefield (permanent haunt) and on the
stack (instant/sorcery spell haunt), and not in any other zone. -/
theorem keywordFunctionsInZone_haunt (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.haunt = (zk == .battlefield || zk == .stack) := by
  cases zk <;> rfl

/-- CR 702.55a: `expandedKeywordTriggers` expands a single `Keyword.haunt` instance into
`#[hauntPermanentTrigger, hauntSpellTrigger]`. -/
theorem expandedKeywordTriggers_haunt_singleton :
    expandedKeywordTriggers #[Keyword.haunt] =
      #[KeywordAbility.hauntPermanentTrigger, KeywordAbility.hauntSpellTrigger] := rfl

private theorem expandKwTrigStep_filter_nonHaunt_perm_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.haunt) :
    (expandKwTrigStep #[] k).filter KeywordAbility.isHauntPermanentTrigger = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk with
      | haunt => exact absurd rfl hnon
      | _ => rfl
    | _ => rfl
  | counted ck n =>
    cases ck with
    | hideaway | vanishing | firebending | annihilator | graft | modular | afterlife
    | bushido | poisonous | frenzy | afflict | rampage | soulshift | fading | fabricate
    | renown | mobilize => rfl
    | _ => rfl
  | squad c | suspend _ c | replicate c | cumulativeUpkeep c | evoke c | echo c
  | recover c | firebendingX c | annihilatorX c | mobilizeX c => rfl
  | champion f => rfl
  | partnerWith nm => rfl
  | gift gk => cases gk <;> rfl
  | demonstrate | livingWeapon => rfl
  | _ => rfl

private theorem expandKwTrigStep_filter_nonHaunt_spell_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.haunt) :
    (expandKwTrigStep #[] k).filter KeywordAbility.isHauntSpellTrigger = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk with
      | haunt => exact absurd rfl hnon
      | _ => rfl
    | _ => rfl
  | counted ck n =>
    cases ck with
    | hideaway | vanishing | firebending | annihilator | graft | modular | afterlife
    | bushido | poisonous | frenzy | afflict | rampage | soulshift | fading | fabricate
    | renown | mobilize => rfl
    | _ => rfl
  | squad c | suspend _ c | replicate c | cumulativeUpkeep c | evoke c | echo c
  | recover c | firebendingX c | annihilatorX c | mobilizeX c => rfl
  | champion f => rfl
  | partnerWith nm => rfl
  | gift gk => cases gk <;> rfl
  | demonstrate | livingWeapon => rfl
  | _ => rfl

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_ht (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_shared a b

/-- CR 113.2c / 702.55a: Across ANY keyword array `ks`, filtering `expandedKeywordTriggers ks` by
`isHauntPermanentTrigger` yields `Array.replicate (KeywordAbility.hauntCount ks)
KeywordAbility.hauntPermanentTrigger`. -/
theorem expandedKeywordTriggers_filter_isHauntPermanentTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isHauntPermanentTrigger =
      Array.replicate (KeywordAbility.hauntCount ks) KeywordAbility.hauntPermanentTrigger := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filter KeywordAbility.isHauntPermanentTrigger =
        Array.replicate (KeywordAbility.hauntCount xs.toArray) KeywordAbility.hauntPermanentTrigger by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_shared]
    change (expandedKeywordTriggers #[k] ++ expandedKeywordTriggers rest.toArray).filter
        KeywordAbility.isHauntPermanentTrigger =
      Array.replicate (KeywordAbility.countSimple (#[k] ++ rest.toArray) (.mechanic .haunt))
        KeywordAbility.hauntPermanentTrigger
    rw [KeywordAbility.countSimple_append]
    have hfApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filter KeywordAbility.isHauntPermanentTrigger =
          u.filter KeywordAbility.isHauntPermanentTrigger ++
            v.filter KeywordAbility.isHauntPermanentTrigger := fun u v => by
      apply Array.ext'; simp
    rw [hfApp, ih]
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStep #[] k := by
      rw [expandedKeywordTriggers_eq_foldl]; rfl
    rw [hsingle]
    by_cases hht : k = Keyword.haunt
    · subst hht
      have hc1 : KeywordAbility.countSimple #[Keyword.haunt] (.mechanic .haunt) = 1 := rfl
      have hf1 : (expandKwTrigStep #[] Keyword.haunt).filter KeywordAbility.isHauntPermanentTrigger =
          #[KeywordAbility.hauntPermanentTrigger] := by
        change (#[KeywordAbility.hauntPermanentTrigger, KeywordAbility.hauntSpellTrigger]).filter
            KeywordAbility.isHauntPermanentTrigger = #[KeywordAbility.hauntPermanentTrigger]
        apply Array.ext'
        rw [Array.toList_filter]
        change List.filter KeywordAbility.isHauntPermanentTrigger
            [KeywordAbility.hauntPermanentTrigger, KeywordAbility.hauntSpellTrigger] =
          [KeywordAbility.hauntPermanentTrigger]
        simp only [List.filter_cons, List.filter_nil,
          KeywordAbility.isHauntPermanentTrigger_perm,
          KeywordAbility.isHauntPermanentTrigger_spell, ↓reduceIte, Bool.false_eq_true]
      rw [hc1, hf1]
      apply Array.ext'
      rw [Array.toList_append, Array.toList_replicate, Array.toList_replicate,
        Nat.add_comm 1, List.replicate_succ]
      rfl
    · have h0 := expandKwTrigStep_filter_nonHaunt_perm_empty k hht
      have hc0 : KeywordAbility.countSimple #[k] (.mechanic .haunt) = 0 := by
        apply KeywordAbility.countSimple_eq_zero_of_not_hasSimple (.mechanic .haunt)
        apply Bool.eq_false_iff.mpr
        intro hhas
        have hmem : KeywordAbility.simple (.mechanic .haunt) ∈ [k] :=
          Array.mem_def.mp ((KeywordAbility.hasSimple_iff_mem (.mechanic .haunt) #[k]).mp hhas)
        exact hht (List.mem_singleton.mp hmem).symm
      rw [h0, hc0, Array.empty_append, Nat.zero_add]
      rfl

/-- CR 113.2c / 702.55a: Across ANY keyword array `ks`, filtering `expandedKeywordTriggers ks` by
`isHauntSpellTrigger` yields `Array.replicate (KeywordAbility.hauntCount ks)
KeywordAbility.hauntSpellTrigger`. -/
theorem expandedKeywordTriggers_filter_isHauntSpellTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isHauntSpellTrigger =
      Array.replicate (KeywordAbility.hauntCount ks) KeywordAbility.hauntSpellTrigger := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filter KeywordAbility.isHauntSpellTrigger =
        Array.replicate (KeywordAbility.hauntCount xs.toArray) KeywordAbility.hauntSpellTrigger by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_shared]
    change (expandedKeywordTriggers #[k] ++ expandedKeywordTriggers rest.toArray).filter
        KeywordAbility.isHauntSpellTrigger =
      Array.replicate (KeywordAbility.countSimple (#[k] ++ rest.toArray) (.mechanic .haunt))
        KeywordAbility.hauntSpellTrigger
    rw [KeywordAbility.countSimple_append]
    have hfApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filter KeywordAbility.isHauntSpellTrigger =
          u.filter KeywordAbility.isHauntSpellTrigger ++
            v.filter KeywordAbility.isHauntSpellTrigger := fun u v => by
      apply Array.ext'; simp
    rw [hfApp, ih]
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStep #[] k := by
      rw [expandedKeywordTriggers_eq_foldl]; rfl
    rw [hsingle]
    by_cases hht : k = Keyword.haunt
    · subst hht
      have hc1 : KeywordAbility.countSimple #[Keyword.haunt] (.mechanic .haunt) = 1 := rfl
      have hf1 : (expandKwTrigStep #[] Keyword.haunt).filter KeywordAbility.isHauntSpellTrigger =
          #[KeywordAbility.hauntSpellTrigger] := by
        change (#[KeywordAbility.hauntPermanentTrigger, KeywordAbility.hauntSpellTrigger]).filter
            KeywordAbility.isHauntSpellTrigger = #[KeywordAbility.hauntSpellTrigger]
        apply Array.ext'
        rw [Array.toList_filter]
        change List.filter KeywordAbility.isHauntSpellTrigger
            [KeywordAbility.hauntPermanentTrigger, KeywordAbility.hauntSpellTrigger] =
          [KeywordAbility.hauntSpellTrigger]
        simp only [List.filter_cons, List.filter_nil,
          KeywordAbility.isHauntSpellTrigger_perm,
          KeywordAbility.isHauntSpellTrigger_spell, ↓reduceIte, Bool.false_eq_true]
      rw [hc1, hf1]
      apply Array.ext'
      rw [Array.toList_append, Array.toList_replicate, Array.toList_replicate,
        Nat.add_comm 1, List.replicate_succ]
      rfl
    · have h0 := expandKwTrigStep_filter_nonHaunt_spell_empty k hht
      have hc0 : KeywordAbility.countSimple #[k] (.mechanic .haunt) = 0 := by
        apply KeywordAbility.countSimple_eq_zero_of_not_hasSimple (.mechanic .haunt)
        apply Bool.eq_false_iff.mpr
        intro hhas
        have hmem : KeywordAbility.simple (.mechanic .haunt) ∈ [k] :=
          Array.mem_def.mp ((KeywordAbility.hasSimple_iff_mem (.mechanic .haunt) #[k]).mp hhas)
        exact hht (List.mem_singleton.mp hmem).symm
      rw [h0, hc0, Array.empty_append, Nat.zero_add]
      rfl

theorem resolveProtectionKeywords_hasHaunt (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasHaunt (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasHaunt ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .haunt) src ks isLki

theorem resolveProtectionKeywords_hauntCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hauntCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hauntCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .haunt) src ks isLki

theorem baseKeywordsWithCounters_lki_hasHaunt (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasHaunt (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasHaunt o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .haunt) g o hlki

theorem baseKeywordsWithCounters_faceDown_hasHaunt_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasHaunt (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .haunt)
    CounterKind.grantedKeyword?_ne_haunt g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_hasHaunt (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasHaunt (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasHaunt (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .haunt)
    CounterKind.grantedKeyword?_ne_haunt g o hlki hfd

theorem hasHaunt_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasHaunt o = KeywordAbility.hasHaunt o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .haunt) g o hlki

theorem mkLayer6InitState_masked_hasHaunt (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasHaunt
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .haunt) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

theorem mkLayer6InitState_faceUp_hauntCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hauntCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hauntCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_hauntCount]
  split
  · rfl
  · exact KeywordAbility.hauntCount_applyTextChanges oTcs bc.keywords

theorem applyLayer6Removal_all_hasHaunt (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasHaunt (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .haunt) trackKw isOnBf st

theorem applyLayer6Removal_loseIndestructible_hauntCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hauntCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hauntCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_hauntCount_eq]; rfl
  · rfl

theorem applyLayer6Removal_loseHaunt_hasHaunt (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.haunt ∈ ks) :
    KeywordAbility.hasHaunt (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .haunt) isOnBf ks st hmem

theorem applyLayer6Removal_loseKeywords_preserves_haunt (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.haunt ∉ ks) :
    KeywordAbility.hasHaunt (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasHaunt st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .haunt) trackKw isOnBf ks st hnot

theorem applyLayer6Removal_hauntCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.hauntCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.hauntCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .haunt) trackKw isOnBf rem st

theorem applyLayer6Entry_hasHaunt_of_addHaunt (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasHaunt e.addKw = true) :
    KeywordAbility.hasHaunt (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .haunt) mode isOnBf tsOf cur e hadd

theorem applyLayer6Entry_hauntCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.hauntCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.hauntCount cur.kw + KeywordAbility.hauntCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.hauntCount_merge cur.kw e.addKw

theorem finalizeLayer6State_hauntCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.hauntCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.hauntCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .haunt) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 702.55a / 113.2c / 613.1f: In `.full` mode, the finalized `triggers` array contains at least
`hauntCount fin.kw` copies of `hauntPermanentTrigger` AND at least `hauntCount fin.kw` copies of
`hauntSpellTrigger`. -/
theorem finalizeLayer6State_full_hauntTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.hauntCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isHauntPermanentTrigger).size ∧
    KeywordAbility.hauntCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isHauntSpellTrigger).size := by
  intro fin
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  have hfApp : ∀ (p : TriggeredAbility → Bool) (u v : Array TriggeredAbility),
      ((u ++ v).filter p).size = (u.filter p).size + (v.filter p).size := fun p u v => by
    have h : (u ++ v).filter p = u.filter p ++ v.filter p := by
      apply Array.ext'; simp
    rw [h, Array.size_append]
  constructor
  · change KeywordAbility.hauntCount
        (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
        KeywordAbility.isHauntPermanentTrigger).size
    unfold finalizeLayer6State
    simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
    repeat rw [hfApp KeywordAbility.isHauntPermanentTrigger]
    rw [expandedKeywordTriggers_filter_isHauntPermanentTrigger, Array.size_replicate]
    omega
  · change KeywordAbility.hauntCount
        (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
        KeywordAbility.isHauntSpellTrigger).size
    unfold finalizeLayer6State
    simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
    repeat rw [hfApp KeywordAbility.isHauntSpellTrigger]
    rw [expandedKeywordTriggers_filter_isHauntSpellTrigger, Array.size_replicate]
    omega

theorem evalLayer6Fast_hasHaunt_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasHaunt (g.evalLayer6Fast o).kw =
      KeywordAbility.hasHaunt (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasHaunt (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_hauntCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hauntCount (g.evalLayer6Fast o).kw =
      KeywordAbility.hauntCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hauntCount (g.evalLayer6Fast_kw o)

theorem snapshot_hasHaunt_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasHaunt (g.snapshot o).keywords =
      KeywordAbility.hasHaunt (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasHaunt_eq_evalLayer6 g o

theorem snapshot_hauntCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hauntCount (g.snapshot o).keywords =
      KeywordAbility.hauntCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_hauntCount_eq_evalLayer6 g o

/-- CR 702.55b: `Game.snapshot` preserves `o.status.hauntingId`. -/
theorem snapshot_hauntingId (g : Game) (o : GameObject) :
    (g.snapshot o).hauntingId = o.status.hauntingId := by
  unfold Game.snapshot
  split <;> rfl

end Game
end Mtg.Engine
