import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.46 Soulshift AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesSoulshiftLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.46 (Soulshift)** (`Card/AstTransform.lean` + `Game/Layers/Snapshot.lean` +
`Proofs/RulesCountedKeywordLayer6.lean`, completely off `Mtg.Engine.Game`, `Mtg.Engine.OracleParser`,
and `Mtg.Engine.CardPrint`). Generic cumulative `CountedKeyword` Layer-6 lemmas delegate to
`Mtg.Engine.Proofs.RulesCountedKeywordLayer6`:

- **CR 702.46a / CR 113.6 / CR 115.1d / CR 603.2c / CR 603.4 / CR 603.6c / CR 603.10a / CR 605.1b /
  CR 612.2 / CR 613.1c** (AST / `CountedKeyword.soulshift` & `ParamKeywordTag.counted .soulshift`
  metadata and parsing / `KeywordTag` matching & `hasTag` equivalence / pure `AstTransform`
  invariance / `KeywordAbility.expand` producing the sole look-back dies trigger
  `soulshiftTrigger n` targeting a Spirit card with mana value `n` or less in your graveyard and
  optionally returning it to its owner's hand, with `usesLookBack = true`,
  `isAttackTrigger = false`, `grouping = .perOccurrence`, `interveningIf? = none`,
  `activeZones = #[.battlefield]`, `limit = .unlimited`, `isManaAbility = false`, and exact
  `soulshiftTriggerVal?` injectivity / Layer-3 text-change invariance of
  `KeywordAbility.counted .soulshift n`, including color-word and creature-type immunity because
  `"Spirit"` appears only in the CR 702.46a keyword definition and not in the keyword text)
- **CR 702.46b** (cumulative keyword multiplicity across identical and distinct values, including
  `Soulshift 0`, `add`/`merge`/`mergeAll`/`expandAll` preservation, and exact
  `expandedKeywordTriggers` bijection with `soulshiftValues`)
- **CR 122.1b** (absence of soulshift keyword counters)
- **CR 101.2 / CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 708.2a**
  (battlefield-only zone scope in `keywordFunctionsInZone` per CR 113.6 / CR 702.46a, `expandedKeywordTriggers`,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots, face-down masking,
  `mkLayer6InitState`, `applyLayer6Removal`, `applyLayer6Entry`, `finalizeLayer6State`,
  `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.snapshot` consistency).
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Soulshift n` keyword ability (CR 702.46a). -/
def soulshift (n : Nat) : KeywordAbility := .counted .soulshift n

end Keyword

namespace KeywordAbility

/-- Exact `ObjectPred` used by CR 702.46a Soulshift `maxMv` to filter Spirit cards with mana value
`maxMv` or less in your graveyard. -/
def soulshiftTargetPred (maxMv : Nat) : ObjectPred :=
  .all #[
    .hasSubtype (.literal .spirit),
    .stat .manaValue .le (.const (Int.ofNat maxMv))]

/-- Exact `TargetDomain` used by CR 702.46a Soulshift `maxMv`:
`"target Spirit card with mana value N or less from your graveyard"`. -/
def soulshiftTargetDomain (maxMv : Nat) : TargetDomain :=
  .object .yourGraveyard (soulshiftTargetPred maxMv)

/-- Exact `TargetSpec` used by CR 702.46a Soulshift `maxMv`. -/
def soulshiftTargetSpec (maxMv : Nat) : TargetSpec :=
  TargetSpec.ofDomain (soulshiftTargetDomain maxMv)

/-- Exact inner return-to-hand instruction executed when the player accepts Soulshift's optional
`"you may"` choice (CR 702.46a). -/
def soulshiftReturnInstr : Instruction :=
  .moveZone (.target 0) (.hand .owner) .returnToHand {}

/-- Exact optional resolution body of CR 702.46a Soulshift:
`"you may return target Spirit card ... to your hand"`. -/
def soulshiftBody : Instruction :=
  .optional .you none soulshiftReturnInstr .noop

/-- The CR 702.46a triggered ability expanded from `Soulshift maxMv`:
`"When this permanent is put into a graveyard from the battlefield, you may return target Spirit
card with mana value N or less from your graveyard to your hand."` -/
def soulshiftTrigger (maxMv : Nat) : TriggeredAbility :=
  { word := .when
    pattern := TriggerPattern.thisDies
    effect := {
      targets := soulshiftTargetSpec maxMv
      body := soulshiftBody } }

/-- True when `ks` contains any `Soulshift N` keyword ability (CR 702.46a). -/
def hasSoulshift (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasCounted .soulshift ks

/-- Individual soulshift values `n` for each `.counted .soulshift n` instance in `ks`, preserving
order and multiplicity (CR 702.46a–b). -/
def soulshiftValues (ks : Array KeywordAbility) : Array Nat :=
  KeywordAbility.countedValues .soulshift ks

/-- Total number of `Soulshift N` instances in `ks` (CR 702.46b: each triggers separately). -/
def soulshiftCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .soulshift ks

/-- Structural matcher checking whether `mods` is literally the default empty `MoveMods` (`{}`). -/
private def isEmptyMoveMods (mods : MoveMods) : Bool :=
  match mods.tapped, mods.attacking, mods.attackingPlayer?, mods.goaded, mods.attachTo?, mods.attachToPlayer?,
      mods.enterCounters.toList, mods.enterCountersIf.toList, mods.enterFaceDown,
      mods.enterAsManifest, mods.enterAsCloak, mods.assimilateOnEnter, mods.cantBeRegenerated,
      mods.mayTransformOnEnter, mods.exileUntilSourceLeaves, mods.exileUntilLeaves?, mods.linkToSource,
      mods.championExile, mods.delayedReturn?, mods.grantPlayPerm?, mods.choice?,
      mods.shuffleAfter, mods.enterTypeMod?, mods.enterColorMod?, mods.enterAsPredefined?,
      mods.enterKeywords.toList, mods.enterKeywordsUntilEot.toList, mods.enterLoseAllAbilities, mods.grantSuspend,
      mods.exileUntilOpponentBecomesMonarch, mods.exileIfWouldLeaveBattlefield,
      mods.enterTransformed, mods.enterTappedAndAttackingIf?, mods.sameDefenderAsCostPaid,
      mods.shuffleTransformed, mods.mayEnterFaceDown, mods.enterFaceDownAsForestLand,
      mods.enterFaceDownAsCyberman,
      mods.controllerMayLookAt, mods.becomesPlotted, mods.becomesForetold,
      mods.enterAsEnchant?, mods.blocking?, mods.hauntTarget?,
      mods.craftReturn, mods.onlyEnchantCreatures with
  | false, false, none, false, none, none,
    [], [], false,
    false, false, false, false,
    false, false, none, false,
    false, none, none, none,
    false, none, none, none,
    [], [], false, false,
    false, false,
    false, none, false,
    false, false, false, false,
    false, false, false, none, none, none,
    false, false => true
  | _, _, _, _, _, _,
    _, _, _,
    _, _, _, _,
    _, _, _, _,
    _, _, _, _,
    _, _, _, _,
    _, _, _, _,
    _, _,
    _, _, _,
    _, _, _, _,
    _, _, _, _, _, _,
    _, _ => false

/-- Extract `maxMv` when `slot` is literally the sole CR 702.46a Soulshift `TargetSlot`. -/
private def soulshiftTargetSlotVal? (slot : TargetSlot) : Option Nat :=
  match slot.domain, slot.count, slot.division?, slot.groupConstraint?, slot.forEach?,
      slot.forEachSkipEmpty,
      slot.altDomainIf?, slot.altCountIf?, slot.onlyIf?, slot.xBound?, slot.atRandom,
      slot.chooser? with
  | .object zs (.all ps), .exact 1, none, none, none, false, none, none, none, none, false, none =>
    match zs.zones.toList, zs.owner, ps.toList with
    | [.graveyard], .matching .you,
      [.hasSubtype (.literal sub), .stat .manaValue .le (.const (Int.ofNat n)) false] =>
      if decide (sub = .spirit) then some n else none
    | _, _, _ => none
  | _, _, _, _, _, _, _, _, _, _, _, _ => none

/-- Extract `maxMv` when `tr` is the exact CR 702.46a Soulshift trigger `soulshiftTrigger maxMv`. -/
def soulshiftTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body, tr.isBackup with
  | .when,
    .zoneChange (.sameAs .this) (.inZones fz) (.inZones tz) none none none,
    .perOccurrence, none, [.battlefield], .unlimited, [slot], [],
    .optional .you none (.moveZone (.target 0) (.hand .owner) .returnToHand mods) .noop 1, false =>
    match fz.zones.toList, fz.owner, tz.zones.toList, tz.owner with
    | [.battlefield], .any, [.graveyard], .any =>
      if isEmptyMoveMods mods then soulshiftTargetSlotVal? slot else none
    | _, _, _, _ => none
  | _, _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Soulshift N` keyword ability in Layer 6 (CR 702.46a). -/
def hasSoulshift (g : Game) (o : GameObject) : Bool :=
  g.hasCounted .soulshift o

/-- Individual soulshift values for each `.counted .soulshift n` instance currently on `o` in
Layer 6, preserving order and multiplicity (CR 702.46a–b). -/
def soulshiftValues (g : Game) (o : GameObject) : Array Nat :=
  g.countedValues .soulshift o

/-- Number of `Soulshift N` instances currently on `o` in Layer 6 (CR 702.46b). -/
def soulshiftCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .soulshift o

end Game

/-! ### 1. CR 702.46a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

/-- CR 702.46a: Canonical Oracle text name of `CountedKeyword.soulshift`. -/
theorem soulshift_oracleName : CountedKeyword.soulshift.oracleName = "soulshift" := rfl

/-- CR 702.46a: `CountedKeyword.soulshift` belongs to `CountedKeyword.all`. -/
theorem soulshift_mem_all : CountedKeyword.soulshift ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .soulshift

/-- CR 702.46a: `CountedKeyword.ofOracle?` parses `"soulshift"` to `some .soulshift`. -/
theorem soulshift_ofOracle? : CountedKeyword.ofOracle? "soulshift" = some .soulshift := rfl

/-- CR 702.46b: Multiple instances of soulshift are cumulative (`isCumulative = true`). -/
theorem soulshift_isCumulative : CountedKeyword.soulshift.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.46a: Canonical Oracle text name of `ParamKeywordTag.counted .soulshift`. -/
theorem counted_soulshift_oracleName :
    (ParamKeywordTag.counted .soulshift).oracleName = "soulshift" := rfl

/-- CR 702.46a: `ParamKeywordTag.ofOracle?` parses lowercase `"soulshift"`. -/
theorem counted_soulshift_ofOracle? :
    ParamKeywordTag.ofOracle? "soulshift" = some (.counted .soulshift) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "soulshift".trimAscii.copy = "soulshift" :=
    trimAscii_copy_eq_self_of_no_ws "soulshift" (by decide)
  have hlow : "soulshift".map Char.toLower = "soulshift" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.46a: `ParamKeywordTag.ofOracle?` parses title-case `"Soulshift"`. -/
theorem counted_soulshift_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Soulshift" = some (.counted .soulshift) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Soulshift".trimAscii.copy = "Soulshift" :=
    trimAscii_copy_eq_self_of_no_ws "Soulshift" (by decide)
  have hlow : "Soulshift".map Char.toLower = "soulshift" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.46a: `ParamKeywordTag.ofOracle?` parses uppercase `"SOULSHIFT"`. -/
theorem counted_soulshift_ofOracle?_upper :
    ParamKeywordTag.ofOracle? "SOULSHIFT" = some (.counted .soulshift) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "SOULSHIFT".trimAscii.copy = "SOULSHIFT" :=
    trimAscii_copy_eq_self_of_no_ws "SOULSHIFT" (by decide)
  have hlow : "SOULSHIFT".map Char.toLower = "soulshift" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / CR 613.1c / CR 702.46a: `CountedKeyword.soulshift` is invariant under Layer-3
text-changing effects. -/
theorem applyTextChanges_countedKeyword_soulshift (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.soulshift = CountedKeyword.soulshift := rfl

/-- CR 612.2 / CR 613.1c / CR 702.46a: `KeywordAbility.counted .soulshift n` is invariant under
Layer-3 text-changing effects (because `"Spirit"` is part of the CR 702.46a keyword definition,
not text on the keyword ability itself). -/
theorem applyTextChanges_soulshift (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .soulshift n) =
      KeywordAbility.counted .soulshift n :=
  applyTextChanges_counted .soulshift tcs n

/-- CR 612.2 / CR 613.1c / CR 702.46a: Specifically, color-word and creature-type text-changing
effects (such as replacing `Spirit` with `Goblin`) leave `Keyword.soulshift n` unchanged. -/
theorem applyTextChanges_soulshift_colorAndSubtype (c1 c2 : Color) (s1 s2 : CardSubtype) (n : Nat) :
    HasTextChange.applyTextChanges #[.replaceColorWord c1 c2] (Keyword.soulshift n) =
      Keyword.soulshift n ∧
    HasTextChange.applyTextChanges #[.replaceCreatureType s1 s2] (Keyword.soulshift n) =
      Keyword.soulshift n :=
  ⟨applyTextChanges_soulshift _ n, applyTextChanges_soulshift _ n⟩

/-- Empty Layer-3 text changes leave `soulshiftTrigger n` unchanged. -/
theorem applyTextChanges_empty_soulshiftTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.soulshiftTrigger n) =
      KeywordAbility.soulshiftTrigger n := rfl

end HasTextChange

namespace AstTransform

/-- Pure `AstTransform.mapKeywordAbility` leaves `Keyword.soulshift n` unchanged. -/
theorem mapKeywordAbility_soulshift (tr : AstTransform) (n : Nat) :
    tr.mapKeywordAbility (Keyword.soulshift n) = Keyword.soulshift n := rfl

end AstTransform

namespace KeywordAbility

private theorem isEmptyMoveMods_eq_true_iff (mods : MoveMods) :
    isEmptyMoveMods mods = true ↔ mods = {} := by
  constructor
  · intro h
    rcases mods with ⟨tapped, attacking, attackingPlayer?, goaded, attachTo?, attachToPlayer?,
      enterCounters, enterCountersIf, enterFaceDown,
      enterAsManifest, enterAsCloak, assimilateOnEnter, cantBeRegenerated,
      mayTransformOnEnter, exileUntilSourceLeaves, exileUntilLeaves?, linkToSource,
      championExile, delayedReturn?, grantPlayPerm?, choice?,
      shuffleAfter, enterTypeMod?, enterColorMod?, enterAsPredefined?,
      enterKeywords, enterKeywordsUntilEot, enterLoseAllAbilities, grantSuspend,
      exileUntilOpponentBecomesMonarch, exileIfWouldLeaveBattlefield,
      enterTransformed, enterTappedAndAttackingIf?, sameDefenderAsCostPaid,
      shuffleTransformed, mayEnterFaceDown, enterFaceDownAsForestLand,
      enterFaceDownAsCyberman,
      controllerMayLookAt, becomesPlotted, becomesForetold,
      enterAsEnchant?, blocking?, hauntTarget?,
      craftReturn, onlyEnchantCreatures⟩
    unfold isEmptyMoveMods at h
    dsimp only at h
    split at h
    · rename_i hec hecif hek hekeot
      have h1 : enterCounters = #[] := Array.ext' hec
      have h2 : enterCountersIf = #[] := Array.ext' hecif
      have h3 : enterKeywords = #[] := Array.ext' hek
      have h4 : enterKeywordsUntilEot = #[] := Array.ext' hekeot
      rw [h1, h2, h3, h4]
    · exact Bool.noConfusion h
  · rintro rfl
    rfl

private theorem soulshiftTargetSlotVal?_eq_some_iff (slot : TargetSlot) (n : Nat) :
    soulshiftTargetSlotVal? slot = some n ↔
      slot = { domain := soulshiftTargetDomain n, count := .exact 1 } := by
  constructor
  · intro h
    rcases slot with ⟨dom, cnt, div?, grp?, fe?, feSkip, altD?, altC?, oi?, xb?, atR, ch?⟩
    unfold soulshiftTargetSlotVal? at h
    dsimp only at h
    split at h
    · rename_i zs ps
      rcases zs with ⟨zsArr, zOwn⟩
      dsimp only at h
      split at h
      · rename_i sub m hzs hps
        split at h
        · rename_i hsub
          injection h with hmn
          have hsp : sub = .spirit := of_decide_eq_true hsub
          subst hsp
          subst hmn
          have hzArr : zsArr = #[.graveyard] := Array.ext' hzs
          have hpArr : ps = #[.hasSubtype (.literal .spirit),
              .stat .manaValue .le (.const (Int.ofNat m))] := Array.ext' hps
          rw [hzArr, hpArr]
          rfl
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · rintro rfl
    simp [soulshiftTargetSlotVal?, soulshiftTargetDomain, soulshiftTargetPred,
      ZoneSetSpec.yourGraveyard, PlayerFilter.you]

/-- CR 702.46b: Multiple instances of soulshift are cumulative (`isCumulative = true`). -/
theorem isCumulative_soulshift (n : Nat) :
    (KeywordAbility.counted .soulshift n).isCumulative = true := rfl

/-- CR 702.46a: `Soulshift n` matches `.param (.counted .soulshift)`. -/
theorem matchesTag_soulshift_self (n : Nat) :
    (KeywordAbility.counted .soulshift n).matchesTag (.param (.counted .soulshift)) = true := rfl

/-- CR 702.46a: `Soulshift n` never matches any `SimpleKeyword` tag. -/
theorem matchesTag_soulshift_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .soulshift n).matchesTag (.simple sk) = false := rfl

/-- CR 702.46a: `Soulshift n` matches `.param pt` iff `pt = .counted .soulshift`. -/
theorem matchesTag_soulshift_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .soulshift n).matchesTag (.param pt) = true ↔
      pt = .counted .soulshift :=
  matchesTag_counted_param_iff .soulshift n pt

/-- CR 702.46a: Any keyword `kw` matches `.param (.counted .soulshift)` iff
`∃ n, kw = .counted .soulshift n`. -/
theorem matchesTag_eq_param_soulshift_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .soulshift)) = true ↔ ∃ n, kw = .counted .soulshift n :=
  matchesTag_eq_param_counted_iff .soulshift rfl kw

/-- CR 702.46a: `KeywordAbility.hasTag ks (.param (.counted .soulshift))` equals `hasSoulshift ks`. -/
theorem hasTag_soulshift_eq_hasSoulshift (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .soulshift)) = KeywordAbility.hasSoulshift ks :=
  hasTag_counted_eq_hasCounted .soulshift rfl ks

/-- CR 702.46a: `KeywordAbility.expand (Keyword.soulshift n)` equals the singleton triggered
expansion `#[soulshiftTrigger n]`. -/
theorem expand_soulshift (n : Nat) :
    KeywordAbility.expand (Keyword.soulshift n) =
      { triggeredAbilities := #[soulshiftTrigger n] } := rfl

/-- CR 702.46a: `KeywordAbility.expand (.counted .soulshift n)` produces solely
`#[soulshiftTrigger n]` with empty static, activated, special-action, cost, and spell fields. -/
theorem expand_soulshift_components (n : Nat) :
    (KeywordAbility.expand (.counted .soulshift n)).triggeredAbilities = #[soulshiftTrigger n] ∧
    (KeywordAbility.expand (.counted .soulshift n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .soulshift n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .soulshift n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .soulshift n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .soulshift n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .soulshift n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.46a / CR 603.6c / CR 603.10a: `soulshiftTrigger n` uses look-back in time
(`usesLookBack = true`) and is not an attack trigger (`isAttackTrigger = false`). -/
theorem soulshiftTrigger_pattern_flags (n : Nat) :
    (soulshiftTrigger n).pattern.usesLookBack = true ∧
    (soulshiftTrigger n).pattern.isAttackTrigger = false := by
  constructor
  · simp [soulshiftTrigger, TriggerPattern.thisDies, TriggerPattern.permanentDies,
      TriggerPattern.usesLookBack, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.graveyard,
      ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
    decide
  · rfl

/-- CR 702.46a / CR 113.6 / CR 115.1d / CR 603.2c / CR 603.4 / CR 605.1b: Exact structural fields
of `soulshiftTrigger n`. -/
theorem soulshiftTrigger_fields (n : Nat) :
    (soulshiftTrigger n).word = .when ∧
    (soulshiftTrigger n).pattern = .zoneChange (.sameAs .this) .battlefield .graveyard ∧
    (soulshiftTrigger n).grouping = .perOccurrence ∧
    (soulshiftTrigger n).interveningIf? = none ∧
    (soulshiftTrigger n).activeZones = #[.battlefield] ∧
    (soulshiftTrigger n).limit = .unlimited ∧
    (soulshiftTrigger n).effect.targets = soulshiftTargetSpec n ∧
    (soulshiftTrigger n).effect.body = soulshiftBody ∧
    (soulshiftTrigger n).onceEachTurn = false ∧
    (soulshiftTrigger n).onceEver = false ∧
    (soulshiftTrigger n).optionalOnceEachTurn = false ∧
    (soulshiftTrigger n).isManaAbility = false ∧
    (soulshiftTrigger n).isManaSpentCastScry = false := by
  have hmana : (soulshiftTrigger n).isManaAbility = false := by
    simp [soulshiftTrigger, TriggerPattern.thisDies, TriggerPattern.permanentDies,
      TriggeredAbility.isManaAbility, TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- CR 702.46a / CR 115.1d / CR 603.3d: `soulshiftTargetSpec n` is a mandatory single-target
specification (non-empty, single slot, `allowsZero = false`, `requiresTarget = true`, zero
cross-slot constraints). -/
theorem soulshiftTargetSpec_properties (n : Nat) :
    (soulshiftTargetSpec n).isEmpty = false ∧
    (soulshiftTargetSpec n).isSingleSlot = true ∧
    (soulshiftTargetSpec n).isMultiSlot = false ∧
    (soulshiftTargetSpec n).allowsZero = false ∧
    (soulshiftTargetSpec n).crossSlotConstraints = #[] ∧
    (soulshiftTrigger n).effect.requiresTarget = true ∧
    (soulshiftTrigger n).effect.allowsZeroTargets = false := by
  have hall : (soulshiftTargetSpec n).allowsZero = false := by
    simp [soulshiftTargetSpec, TargetSpec.ofDomain, TargetSpec.single, TargetSpec.allowsZero,
      TargetSlot.allowsZero, CountRange.allowsZero, CountRange.minCount]
  exact ⟨rfl, rfl, rfl, hall, rfl, rfl, hall⟩

/-- `soulshiftTriggerVal?` recovers `some n` from `soulshiftTrigger n`. -/
theorem soulshiftTriggerVal?_soulshiftTrigger (n : Nat) :
    soulshiftTriggerVal? (soulshiftTrigger n) = some n := by
  unfold soulshiftTriggerVal? soulshiftTrigger soulshiftTargetSpec TargetSpec.ofDomain
    TargetSpec.single soulshiftBody soulshiftReturnInstr
  dsimp only [TriggerPattern.thisDies, TriggerPattern.permanentDies,
    ZoneEndpointSpec.battlefield, ZoneEndpointSpec.graveyard, ZoneEndpointSpec.ofZone]
  change (if isEmptyMoveMods {} = true then
      soulshiftTargetSlotVal? { domain := soulshiftTargetDomain n, count := .exact 1 }
    else none) = some n
  rw [(isEmptyMoveMods_eq_true_iff _).mpr rfl,
    (soulshiftTargetSlotVal?_eq_some_iff _ n).mpr rfl]
  rfl

/-- `soulshiftTriggerVal? tr = some n` iff `tr = soulshiftTrigger n`. -/
theorem soulshiftTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    soulshiftTriggerVal? tr = some n ↔ tr = soulshiftTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩, isBak⟩
    unfold soulshiftTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i fz tz slot mods hzones hslots hcross
      rcases fz with ⟨fzs, fown⟩
      rcases tz with ⟨tzs, town⟩
      dsimp only at h
      split at h
      · rename_i hfzs htzs
        split at h
        · rename_i hmods
          have hm : mods = {} := (isEmptyMoveMods_eq_true_iff mods).mp hmods
          have hsl : slot = { domain := soulshiftTargetDomain n, count := .exact 1 } :=
            (soulshiftTargetSlotVal?_eq_some_iff slot n).mp h
          have hz : zones = #[.battlefield] := Array.ext' hzones
          have hs : slots = #[slot] := Array.ext' hslots
          have hc : cross = #[] := Array.ext' hcross
          have hf : fzs = #[.battlefield] := Array.ext' hfzs
          have ht : tzs = #[.graveyard] := Array.ext' htzs
          rw [hm, hs, hsl, hz, hc, hf, ht]
          rfl
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · rintro rfl
    exact soulshiftTriggerVal?_soulshiftTrigger n

/-- `soulshiftTrigger` is injective in `n`. -/
theorem soulshiftTrigger_injective {n m : Nat}
    (h : soulshiftTrigger n = soulshiftTrigger m) : n = m := by
  have h1 := congrArg soulshiftTriggerVal? h
  simp [soulshiftTriggerVal?_soulshiftTrigger] at h1
  exact h1

/-- CR 612.2 / CR 613.1c / CR 702.46a: Layer-3 text changes preserve `soulshiftValues`. -/
theorem soulshiftValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.soulshiftValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.soulshiftValues ks :=
  countedValues_applyTextChanges .soulshift tcs ks

/-- CR 612.2 / CR 613.1c / CR 702.46a: Layer-3 text changes preserve `soulshiftCount`. -/
theorem soulshiftCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.soulshiftCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.soulshiftCount ks :=
  countedCount_applyTextChanges .soulshift tcs ks

/-- CR 612.2 / CR 613.1c / CR 702.46a: Layer-3 text changes preserve `hasSoulshift`. -/
theorem hasSoulshift_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasSoulshift (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasSoulshift ks :=
  hasCounted_applyTextChanges .soulshift tcs ks

/-! ### 2. CR 702.46b — Cumulativity & Multiplicity Preservation -/

theorem soulshiftCount_eq_soulshiftValues_size (ks : Array KeywordAbility) :
    KeywordAbility.soulshiftCount ks = (KeywordAbility.soulshiftValues ks).size :=
  countedCount_eq_countedValues_size .soulshift ks

theorem hasSoulshift_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasSoulshift ks = true ↔ ∃ n, KeywordAbility.counted .soulshift n ∈ ks :=
  hasCounted_iff_exists_mem .soulshift ks

theorem soulshiftCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.soulshiftCount ks ↔ KeywordAbility.hasSoulshift ks = true :=
  countedCount_pos_iff .soulshift ks

theorem add_soulshift (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .soulshift n) = ks.push (.counted .soulshift n) :=
  add_counted .soulshift rfl ks n

theorem soulshiftValues_add_soulshift (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.soulshiftValues (KeywordAbility.add ks (.counted .soulshift n)) =
      (KeywordAbility.soulshiftValues ks).push n :=
  countedValues_add_counted .soulshift rfl ks n

theorem soulshiftValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.soulshiftValues (KeywordAbility.add ks k) =
      match k with
      | .counted .soulshift n => (KeywordAbility.soulshiftValues ks).push n
      | _ => KeywordAbility.soulshiftValues ks := by
  change KeywordAbility.countedValues .soulshift (KeywordAbility.add ks k) = _
  rw [countedValues_add .soulshift rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem soulshiftCount_add_soulshift (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.soulshiftCount (KeywordAbility.add ks (.counted .soulshift n)) =
      KeywordAbility.soulshiftCount ks + 1 :=
  countedCount_add_counted .soulshift rfl ks n

theorem soulshiftCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.soulshiftCount (KeywordAbility.add ks k) =
      KeywordAbility.soulshiftCount ks + match k with | .counted .soulshift _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .soulshift (KeywordAbility.add ks k) = _
  rw [countedCount_add .soulshift rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

/-- CR 702.46b: Merging two Soulshift instances retains both instances separately (including
identical values and `Soulshift 0`). -/
theorem merge_soulshift_pair (n m : Nat) :
    KeywordAbility.merge #[.counted .soulshift n] #[.counted .soulshift m] =
      #[.counted .soulshift n, .counted .soulshift m] :=
  merge_counted_preserves_multiplicity .soulshift rfl n m

theorem soulshiftValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.soulshiftValues (KeywordAbility.merge a b) =
      KeywordAbility.soulshiftValues a ++ KeywordAbility.soulshiftValues b :=
  countedValues_merge .soulshift rfl a b

theorem merge_hasSoulshift_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasSoulshift (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasSoulshift a = true ∨ KeywordAbility.hasSoulshift b = true :=
  merge_hasCounted_iff .soulshift rfl a b

theorem soulshiftCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.soulshiftCount (KeywordAbility.merge a b) =
      KeywordAbility.soulshiftCount a + KeywordAbility.soulshiftCount b :=
  countedCount_merge .soulshift rfl a b

theorem soulshiftCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.soulshiftCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.soulshiftCount ks) 0 :=
  countedCount_mergeAll .soulshift rfl kss

theorem expandAll_append_triggeredAbilities_ss (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities :=
  expandAll_append_triggeredAbilities a b

theorem expandAll_push_soulshift_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .soulshift n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (soulshiftTrigger n) :=
  expandAll_push_counted_triggeredAbilities .soulshift soulshiftTrigger (fun _ => rfl) ks n

theorem expandAll_replicate_soulshift_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .soulshift n))).triggeredAbilities =
      Array.replicate k (soulshiftTrigger n) :=
  expandAll_replicate_counted_triggeredAbilities .soulshift soulshiftTrigger (fun _ => rfl) k n

theorem expandAll_map_soulshift_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .soulshift))).triggeredAbilities =
      ns.map soulshiftTrigger :=
  expandAll_map_counted_triggeredAbilities .soulshift soulshiftTrigger (fun _ => rfl) ns

end KeywordAbility

namespace EventObject

theorem hasSoulshift_iff_mem (eo : EventObject) :
    KeywordAbility.hasSoulshift eo.keywords = true ↔
      ∃ n, KeywordAbility.counted .soulshift n ∈ eo.keywords :=
  KeywordAbility.hasSoulshift_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Soulshift Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants Soulshift. -/
theorem grantedKeyword?_ne_soulshift (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .soulshift n) :=
  CounterKind.grantedKeyword?_ne_counted ck .soulshift n

end CounterKind

namespace Game

theorem keywordCounterAbilities_soulshiftValues_empty (o : GameObject) :
    KeywordAbility.soulshiftValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_countedValues_empty .soulshift rfl o

theorem keywordCounterAbilities_hasSoulshift_false (o : GameObject) :
    KeywordAbility.hasSoulshift (Game.keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasCounted_false .soulshift rfl o

theorem keywordCounterAbilities_soulshiftCount_zero (o : GameObject) :
    KeywordAbility.soulshiftCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .soulshift rfl o

/-! ### 4. CR 101.2 / CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6 / CR 702.46a: Soulshift functions exclusively on the battlefield
(`zk == .battlefield`). -/
theorem keywordFunctionsInZone_soulshift_eq (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .soulshift n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 113.6 / CR 702.46a: `keywordFunctionsInZone zk (.counted .soulshift n) = true`
iff `zk = .battlefield`. -/
theorem keywordFunctionsInZone_soulshift_iff (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .soulshift n) = true ↔ zk = .battlefield := by
  rw [keywordFunctionsInZone_soulshift_eq]
  cases zk <;> decide

theorem expandedKeywordTriggers_soulshift_single (n : Nat) :
    expandedKeywordTriggers #[.counted .soulshift n] =
      (KeywordAbility.expand (.counted .soulshift n)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_soulshift_two (n m : Nat) :
    expandedKeywordTriggers #[.counted .soulshift n, .counted .soulshift m] =
      (KeywordAbility.expand (.counted .soulshift n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .soulshift m)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_append_ss (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

theorem expandedKeywordTriggers_push_soulshift (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .soulshift n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.soulshiftTrigger n) :=
  expandedKeywordTriggers_push_counted .soulshift KeywordAbility.soulshiftTrigger (fun _ => rfl) ks n

theorem expandedKeywordTriggers_soulshift_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .soulshift n)) =
      Array.replicate k (KeywordAbility.soulshiftTrigger n) :=
  expandedKeywordTriggers_counted_replicate .soulshift KeywordAbility.soulshiftTrigger
    (fun _ => rfl) k n

theorem expandedKeywordTriggers_soulshift_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .soulshift)) =
      ns.map KeywordAbility.soulshiftTrigger :=
  expandedKeywordTriggers_counted_map .soulshift KeywordAbility.soulshiftTrigger (fun _ => rfl) ns

private theorem expand_nonSoulshift_soulshiftTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .soulshift n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.soulshiftTriggerVal? = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | playtest pk => cases pk <;> rfl
    | _ => rfl
  | playtest pk => cases pk <;> rfl
  | counted ck n =>
    cases ck with
    | soulshift => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

/-- CR 702.46a–b: `expandedKeywordTriggers ks` contains an exact order- and multiplicity-preserving
bijection between `soulshiftTrigger n` entries and `KeywordAbility.soulshiftValues ks`. -/
theorem expandedKeywordTriggers_filterMap_soulshiftTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.soulshiftTriggerVal? =
      KeywordAbility.soulshiftValues ks :=
  expandedKeywordTriggers_filterMap_countedTriggerVal? .soulshift KeywordAbility.soulshiftTrigger
    KeywordAbility.soulshiftTriggerVal? (fun _ => rfl)
    KeywordAbility.soulshiftTriggerVal?_soulshiftTrigger
    expand_nonSoulshift_soulshiftTriggerVal?_empty ks

theorem mem_expandedKeywordTriggers_soulshift_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .soulshift n ∈ ks) :
    KeywordAbility.soulshiftTrigger n ∈ expandedKeywordTriggers ks :=
  mem_expandedKeywordTriggers_counted_of_mem .soulshift KeywordAbility.soulshiftTrigger
    KeywordAbility.soulshiftTriggerVal? (fun _ => rfl)
    KeywordAbility.soulshiftTriggerVal?_soulshiftTrigger
    KeywordAbility.soulshiftTriggerVal?_eq_some_iff
    expand_nonSoulshift_soulshiftTriggerVal?_empty hmem

theorem resolveProtectionKeywords_soulshiftValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.soulshiftValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.soulshiftValues ks :=
  resolveProtectionKeywords_countedValues .soulshift src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_soulshiftCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.soulshiftCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.soulshiftCount ks :=
  resolveProtectionKeywords_countedCount .soulshift src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_hasSoulshift (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasSoulshift (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasSoulshift ks :=
  resolveProtectionKeywords_hasCounted .soulshift src ks dropUnchosen cmdId?

theorem baseKeywordsWithCounters_lki_soulshiftValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.soulshiftValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.soulshiftValues o.printed.keywords :=
  baseKeywordsWithCounters_lki_countedValues .soulshift g o hlki

/-- CR 708.2a: Face-down permanents have no printed Soulshift abilities. -/
theorem baseKeywordsWithCounters_faceDown_soulshiftValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.soulshiftValues (g.baseKeywordsWithCounters o) = #[] :=
  baseKeywordsWithCounters_faceDown_countedValues_empty .soulshift rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceDown_no_soulshift (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasSoulshift (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.soulshiftCount (g.baseKeywordsWithCounters o) = 0 :=
  baseKeywordsWithCounters_faceDown_no_counted .soulshift rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_soulshiftValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.soulshiftValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.soulshiftValues (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedValues .soulshift rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_soulshiftCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.soulshiftCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.soulshiftCount (g.baseCard o).keywords ∧
    KeywordAbility.hasSoulshift (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasSoulshift (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedCount_and_has .soulshift rfl g o hlki hfd

/-- CR 113.7a / CR 603.10a: Layer-6 `soulshiftValues` on an LKI snapshot reflects its recorded
`printed.keywords` directly. -/
theorem soulshiftValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.soulshiftValues o = KeywordAbility.soulshiftValues o.printed.keywords :=
  countedValues_lkiSnapshot .soulshift g o hlki

theorem hasSoulshift_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasSoulshift o = KeywordAbility.hasSoulshift o.printed.keywords ∧
    g.soulshiftCount o = KeywordAbility.soulshiftCount o.printed.keywords :=
  hasCounted_and_count_lkiSnapshot .soulshift g o hlki

theorem soulshiftValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.soulshiftValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.soulshiftValues eo.keywords :=
  countedValues_lkiEventObjectAsGameObject .soulshift rfl g eo

theorem hasSoulshift_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasSoulshift (lkiEventObjectAsGameObject eo) = KeywordAbility.hasSoulshift eo.keywords ∧
    g.soulshiftCount (lkiEventObjectAsGameObject eo) = KeywordAbility.soulshiftCount eo.keywords :=
  hasCounted_and_count_lkiEventObjectAsGameObject .soulshift rfl g eo

/-- CR 708.2a / CR 305.7: Masked Layer-6 initialization clears Soulshift values, count, and
`retainsBase`. -/
theorem mkLayer6InitState_masked_no_soulshift (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.soulshiftValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasSoulshift
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.soulshiftCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false :=
  mkLayer6InitState_masked_no_counted .soulshift mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem mkLayer6InitState_faceUp_soulshift (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.soulshiftValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.soulshiftValues bc.keywords ∧
    KeywordAbility.soulshiftCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.soulshiftCount bc.keywords ∧
    KeywordAbility.hasSoulshift
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasSoulshift bc.keywords :=
  mkLayer6InitState_faceUp_counted .soulshift mode trackKw hnotStat o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

/-- CR 613.1f / CR 305.7: Full ability removal (`.all`) strips all Soulshift keywords and
triggers. -/
theorem applyLayer6Removal_all_no_soulshift (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.soulshiftValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasSoulshift (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.soulshiftCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false :=
  applyLayer6Removal_all_no_counted .soulshift trackKw isOnBf st

theorem applyLayer6Removal_loseIndestructible_preserves_soulshift (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.soulshiftValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.soulshiftValues st.kw :=
  applyLayer6Removal_loseIndestructible_preserves_counted .soulshift trackKw isOnBf st

theorem applyLayer6Removal_loseKeywords_soulshiftValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.soulshiftValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.soulshiftValues st.kw).filter
        (fun n => !ks.contains (.counted .soulshift n)) :=
  applyLayer6Removal_loseKeywords_countedValues .soulshift isOnBf ks st

theorem applyLayer6Removal_loseKeywords_preserves_soulshift (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasSoulshift ks = false) :
    KeywordAbility.soulshiftValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.soulshiftValues st.kw :=
  applyLayer6Removal_loseKeywords_preserves_counted .soulshift trackKw isOnBf ks st hno

theorem applyLayer6Removal_soulshiftCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.soulshiftCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.soulshiftCount st.kw :=
  applyLayer6Removal_countedCount_le .soulshift trackKw isOnBf rem st

theorem applyLayer6Entry_hasSoulshift_of_addSoulshift (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasSoulshift e.addKw = true) :
    KeywordAbility.hasSoulshift (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasCounted_of_addCounted .soulshift rfl mode isOnBf tsOf cur e hadd

/-- CR 613.1f / CR 702.46b: A Layer-6 entry with no ability removal appends its granted
Soulshift values and adds its Soulshift count cumulatively. -/
theorem applyLayer6Entry_soulshift_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.soulshiftValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.soulshiftValues cur.kw ++ KeywordAbility.soulshiftValues e.addKw ∧
    KeywordAbility.soulshiftCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.soulshiftCount cur.kw + KeywordAbility.soulshiftCount e.addKw :=
  applyLayer6Entry_counted_of_no_removal .soulshift rfl mode isOnBf tsOf cur e hrem

theorem finalizeLayer6State_soulshiftCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.soulshiftCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.soulshiftCount st.kw :=
  finalizeLayer6State_countedCount_le .soulshift g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

/-- CR 613.1f / CR 702.46a–b: Every finalized `Soulshift n` keyword in `fin.kw` yields its
corresponding `soulshiftTrigger n` in `fin.triggers`. -/
theorem finalizeLayer6State_full_soulshift_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .soulshift n ∈ fin.kw →
      KeywordAbility.soulshiftTrigger n ∈ fin.triggers :=
  finalizeLayer6State_full_counted_triggers .soulshift KeywordAbility.soulshiftTrigger
    KeywordAbility.soulshiftTriggerVal? (fun _ => rfl)
    KeywordAbility.soulshiftTriggerVal?_soulshiftTrigger
    KeywordAbility.soulshiftTriggerVal?_eq_some_iff
    expand_nonSoulshift_soulshiftTriggerVal?_empty
    g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem finalizeLayer6State_full_soulshiftTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.soulshiftCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.soulshiftTriggerVal?).size :=
  finalizeLayer6State_full_countedTriggerVals_ge .soulshift KeywordAbility.soulshiftTrigger
    KeywordAbility.soulshiftTriggerVal? (fun _ => rfl)
    KeywordAbility.soulshiftTriggerVal?_soulshiftTrigger
    expand_nonSoulshift_soulshiftTriggerVal?_empty g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem evalLayer6Fast_hasSoulshift_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasSoulshift (g.evalLayer6Fast o).kw =
      KeywordAbility.hasSoulshift (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasSoulshift (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_soulshiftValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.soulshiftValues (g.evalLayer6Fast o).kw =
      KeywordAbility.soulshiftValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.soulshiftValues (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_soulshiftCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.soulshiftCount (g.evalLayer6Fast o).kw =
      KeywordAbility.soulshiftCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.soulshiftCount (g.evalLayer6Fast_kw o)

theorem triggeredAbilities_eq_evalLayer6_soulshift (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

theorem snapshot_hasSoulshift_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasSoulshift (g.snapshot o).keywords =
      KeywordAbility.hasSoulshift (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasSoulshift_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasSoulshift (g.snapshot o).keywords =
      KeywordAbility.hasSoulshift (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasSoulshift_eq_evalLayer6 g o

theorem snapshot_soulshiftValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.soulshiftValues (g.snapshot o).keywords =
      KeywordAbility.soulshiftValues (g.evalLayer6Fast o).kw := rfl

theorem snapshot_soulshiftValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.soulshiftValues (g.snapshot o).keywords =
      KeywordAbility.soulshiftValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_soulshiftValues_eq_evalLayer6 g o

theorem snapshot_soulshiftCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.soulshiftCount (g.snapshot o).keywords =
      KeywordAbility.soulshiftCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_soulshiftCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.soulshiftCount (g.snapshot o).keywords =
      KeywordAbility.soulshiftCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_soulshiftCount_eq_evalLayer6 g o

theorem snapshot_triggeredAbilities_eq_evalLayer6_soulshift (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
