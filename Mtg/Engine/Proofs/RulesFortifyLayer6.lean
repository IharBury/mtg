import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 301.6 / CR 702.67 Fortify & Fortification AST, Scope, & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesFortifyLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 301.6 (Fortifications)** and **CR 702.67 (Fortify)** (`Card/AstFold.lean` +
`Card/AstTransform.lean` + `Game/Layers/Snapshot.lean` + `Proofs/RulesSimpleKeywordLayer6.lean`,
completely off `Mtg.Engine.Game`, `Mtg.Engine.OracleParser`, and `Mtg.Engine.CardPrint`):

- **CR 205.3g / CR 301.6** (`CardSubtype.fortification`, `CardDef.isFortification`,
  `Game.isFortification`): exact artifact-subtype characterization.
- **CR 612.2 / CR 613.1c** (`HasTextChange.applyTextChanges`, `AstFold`, `AstTransform`):
  functoriality of text changes, folds, and transforms on `KeywordAbility.fortify` and
  `ActivationMechanicTag.fortify`.
- **CR 702.67a–c / CR 301.6 / CR 602.1–602.2 / CR 605.1a** (`ActivatedAbility.fortifyAbility`,
  `KeywordAbility.expand`, `KeywordAbility.expandAll`):
  - Exact sorcery-speed activated ability targeting a land you control and executing
    `PermanentOp.attach .this (.target 0)`
  - Distinctness from Equip (`isFortify = true`, `isEquip = false` per CR 301.6), non-mana
    ability status (CR 605.1a), battlefield-only `activeZones`, injectivity in `CostSpec`
  - CR 702.67c multiple-instance expansion (`expandAll #[.fortify c₁, .fortify c₂]`)
  - Query helpers (`isFortify`, `fortifyCosts`, `hasFortify`, `matchesTag`, `ParamKeywordTag.fortify`,
    `displayOrder`, and CR 122.1b counter absence)
- **CR 301.5f / CR 301.6 / CR 604.4 / CR 613.1d / CR 613.1f** (`StaticAbility.scopeFortifiedLand`,
  `Game.matchesStaticScopeCore`, `Game.keywordFunctionsInZone`, `Game.applyLayer6Removal`,
  `Game.layer6KwFieldsHasExtraKeyword`, and `evalLayer6Fast` agreement):
  - `scopeFortifiedLand` matches whatever phased-in land `src` is attached to—even when `src`
    itself is not a Fortification (CR 301.5f via CR 301.6)
  - Battlefield-only `keywordFunctionsInZone` (CR 113.6 / 702.178b)
  - Wildcard, exact, selective non-matching, and `.all` Layer-6 removals.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdFortL6 : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

/-! ### 1. CR 205.3g / CR 301.6 Fortification Subtype & Characteristic Predicates -/

theorem CardSubtype.fortification_valid :
    CardSubtype.fortification.Valid :=
  CardSubtype.ofName_valid "Fortification" (by decide)

theorem CardSubtype.fortification_englishName :
    CardSubtype.fortification.englishName = "Fortification" :=
  CardSubtype.ofName_englishName "Fortification" (by decide)

theorem CardSubtype.fortification_ne_equipment :
    CardSubtype.fortification ≠ CardSubtype.equipment := by
  intro h
  have hname := congrArg CardSubtype.englishName h
  have heqName : CardSubtype.equipment.englishName = "Equipment" :=
    CardSubtype.ofName_englishName "Equipment" (by decide)
  rw [CardSubtype.fortification_englishName, heqName] at hname
  exact absurd hname (by decide)

theorem CardDef.isFortification_iff (c : CardDef) :
    c.isFortification = true ↔ c.isArtifact = true ∧ c.hasSubtype .fortification = true := by
  simp [CardDef.isFortification]

theorem Game.isFortification_iff (g : Game) (o : GameObject) :
    g.isFortification o = true ↔ g.isArtifact o = true ∧ g.hasSubtype o .fortification = true := by
  simp [Game.isFortification]

/-! ### 2. AST, `AstFold`, `AstTransform`, & Layer-3 `HasTextChange` Functoriality -/

theorem fortify_applyTextChanges (tcs : Array TextChange) (c : CostSpec) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.fortify c) =
      KeywordAbility.fortify (HasTextChange.applyTextChanges tcs c) := by
  change (if tcs.isEmpty then KeywordAbility.fortify c
          else KeywordAbility.fortify (HasTextChange.applyTextChanges tcs c)) = _
  split
  · rename_i hemp
    have hc : HasTextChange.applyTextChanges tcs c = c := by
      change (if tcs.isEmpty then c else _) = c
      simp [hemp]
    simp [hc]
  · rfl

theorem fortify_applyTextChanges_empty (c : CostSpec) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.fortify c) =
      KeywordAbility.fortify c := rfl

theorem mapKeywordAbility_fortify (tr : AstTransform) (c : CostSpec) :
    tr.mapKeywordAbility (.fortify c) = .fortify (tr.mapCostSpec c) := rfl

theorem mapActivationMechanicTag_fortify (tr : AstTransform) :
    tr.mapActivationMechanicTag .fortify = .fortify := rfl

theorem foldKeywordAbility_fortify {α : Type} (f : AstFold α) (acc : α) (c : CostSpec) :
    f.foldKeywordAbility acc (.fortify c) =
      let acc1 := f.onKeyword (.fortify c) acc
      if f.expr.shortCircuit acc1 then acc1 else f.foldCostSpec acc1 c := rfl

theorem foldActivationMechanicTag_fortify {α : Type} (f : AstFold α) (acc : α) :
    f.foldActivationMechanicTag acc .fortify = acc := rfl

/-! ### 3. CR 702.67a–c / CR 301.6 / CR 605.1a Activated-Ability Structure & Expansion -/

/-- CR 702.67a / CR 301.6 / CR 602.1 / CR 605.1a: Structural properties of
`ActivatedAbility.fortifyAbility c`: exact cost, sorcery-speed timing, battlefield-only zone,
targeting a land you control (`TargetSpec.landYouControl`), body `.permanent (.attach .this (.target 0))`,
tagged `.fortify`, distinct from Equip (`isEquip = false`), and not a mana or loyalty ability. -/
theorem ActivatedAbility.fortifyAbility_properties (c : CostSpec) :
    (ActivatedAbility.fortifyAbility c).cost = c ∧
    (ActivatedAbility.fortifyAbility c).timing = .sorcery ∧
    (ActivatedAbility.fortifyAbility c).tag? = some .fortify ∧
    (ActivatedAbility.fortifyAbility c).activeZones = #[.battlefield] ∧
    (ActivatedAbility.fortifyAbility c).effect.targets = TargetSpec.landYouControl ∧
    (ActivatedAbility.fortifyAbility c).effect.body = .permanent (.attach .this (.target 0)) ∧
    (ActivatedAbility.fortifyAbility c).isFortify = true ∧
    (ActivatedAbility.fortifyAbility c).isEquip = false ∧
    (ActivatedAbility.fortifyAbility c).isManaAbility = false ∧
    (ActivatedAbility.fortifyAbility c).turnLimit? = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  let eff : Effect := { targets := TargetSpec.landYouControl, body := .permanent (.attach .this (.target 0)) }
  have hmodes : (ActivatedAbility.fortifyAbility c).allModes = #[eff] := rfl
  have htar : (!((ActivatedAbility.fortifyAbility c).allModes.any fun m => !m.targetSpec.isEmpty)) = false := by
    rw [hmodes]
    have h1 : (#[eff].any fun m => !m.targetSpec.isEmpty) = true := by
      rw [Array.any_eq_true]
      exact ⟨0, by decide, rfl⟩
    rw [h1]
    rfl
  unfold ActivatedAbility.isManaAbility
  dsimp only
  rw [htar]
  simp

/-- `ActivatedAbility.fortifyAbility` is injective in its `CostSpec` parameter. -/
theorem ActivatedAbility.fortifyAbility_injective {c₁ c₂ : CostSpec}
    (h : ActivatedAbility.fortifyAbility c₁ = ActivatedAbility.fortifyAbility c₂) : c₁ = c₂ :=
  congrArg ActivatedAbility.cost h

/-- CR 702.67a: `KeywordAbility.expand (.fortify c)` lowers exclusively to the single
`ActivatedAbility.fortifyAbility c`. -/
theorem KeywordAbility.expand_fortify (c : CostSpec) :
    (KeywordAbility.expand (.fortify c)).activatedAbilities = #[ActivatedAbility.fortifyAbility c] ∧
    (KeywordAbility.expand (.fortify c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.fortify c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.fortify c)).specialActions = #[] ∧
    (KeywordAbility.expand (.fortify c)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.fortify c)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.fortify c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.67c: Multiple instances of fortify on a single permanent expand to independent
activated abilities so any of its fortify abilities may be used. -/
theorem KeywordAbility.expandAll_fortify_pair (c₁ c₂ : CostSpec) :
    (KeywordAbility.expandAll #[.fortify c₁, .fortify c₂]).activatedAbilities =
      #[ActivatedAbility.fortifyAbility c₁, ActivatedAbility.fortifyAbility c₂] := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map]
  rfl

theorem KeywordAbility.isFortify_fortify (c : CostSpec) :
    KeywordAbility.isFortify (.fortify c) = true := rfl

theorem KeywordAbility.isFortify_iff (k : KeywordAbility) :
    KeywordAbility.isFortify k = true ↔ ∃ c, k = .fortify c := by
  cases k <;> simp [KeywordAbility.isFortify]

theorem KeywordAbility.fortifyCosts_singleton (c : CostSpec) :
    KeywordAbility.fortifyCosts #[.fortify c] = #[c] := rfl

theorem KeywordAbility.fortifyCosts_pair (c₁ c₂ : CostSpec) :
    KeywordAbility.fortifyCosts #[.fortify c₁, .fortify c₂] = #[c₁, c₂] := rfl

theorem KeywordAbility.hasFortify_singleton (c : CostSpec) :
    KeywordAbility.hasFortify #[.fortify c] = true := by
  simp [KeywordAbility.hasFortify, KeywordAbility.isFortify]

theorem KeywordAbility.matchesTag_fortify (c : CostSpec) :
    (Keyword.fortify c).matchesTag (.param .fortify) = true ∧
    ParamKeywordTag.fortify.oracleName = "fortify" :=
  ⟨rfl, rfl⟩

theorem KeywordAbility.displayOrder_fortify (c : CostSpec) :
    (Keyword.fortify c).displayOrder = 182 := rfl

theorem CardDef.fortifyCosts_eq (c : CardDef) :
    c.fortifyCosts = KeywordAbility.fortifyCosts c.keywords := rfl

theorem CardDef.hasFortify_eq (c : CardDef) :
    c.hasFortify = KeywordAbility.hasFortify c.keywords := rfl

theorem Game.hasFortify_eq (g : Game) (o : GameObject) :
    g.hasFortify o = KeywordAbility.hasFortify (g.currentKeywords o) := rfl

theorem Game.fortifyCosts_eq (g : Game) (o : GameObject) :
    g.fortifyCosts o = KeywordAbility.fortifyCosts (g.currentKeywords o) := rfl

/-- CR 122.1b: No keyword counter grants Fortify. -/
theorem CounterKind.grantedKeyword?_ne_fortify (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (Keyword.fortify c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (Keyword.fortify c) rfl

/-! ### 4. CR 301.5f / CR 301.6 / CR 604.4 / CR 113.6 / CR 613.1f Scope & Layer-6 Contracts -/

theorem StaticAbility.isScopeFortifiedLand_self :
    StaticAbility.isScopeFortifiedLand StaticAbility.scopeFortifiedLand = true := by
  change (CardSubtype.fortification.id == CardSubtype.fortification.id) = true
  exact beq_self_eq_true CardSubtype.fortification.id

theorem StaticAbility.isAttachedHostScope_fortifiedLand :
    StaticAbility.isAttachedHostScope StaticAbility.scopeFortifiedLand = true := by
  unfold StaticAbility.isAttachedHostScope
  rw [StaticAbility.isScopeFortifiedLand_self]
  simp

/-- CR 301.5f / CR 301.6 / CR 604.4: `matchesStaticScopeCore` for `StaticAbility.scopeFortifiedLand`
matches `target` if and only if `target` is phased in on the battlefield, `src` is attached to
`target.id`, and `target` is a land—completely independent of whether `src` itself is currently a
Fortification (so a non-Fortification permanent with an ability referring to `"fortified land"`
still affects whatever land it is attached to, and never affects an attached non-land). -/
theorem Game.matchesStaticScopeCore_scopeFortifiedLand_iff (g : Game)
    (src : GameObject) (srcCtrl : PlayerId) (target : GameObject)
    (colorOf : GameObject → ColorSet)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) :
    g.matchesStaticScopeCore src srcCtrl target StaticAbility.scopeFortifiedLand
      colorOf ptOf? kwOf? hasKwExtra? hasNoAbilities? hasManaAbility? = true ↔
      target.isOnBattlefield = true ∧
      src.attachedTo = some target.id ∧
      g.isLand target = true := by
  unfold Game.matchesStaticScopeCore
  have hSelf : StaticAbility.isScopeSelf StaticAbility.scopeFortifiedLand = false := rfl
  have hEq : StaticAbility.isScopeEquippedCreature StaticAbility.scopeFortifiedLand = false := rfl
  have hEnchCr : StaticAbility.isScopeEnchantedCreature StaticAbility.scopeFortifiedLand = false := rfl
  have hFort : StaticAbility.isScopeFortifiedLand StaticAbility.scopeFortifiedLand = true :=
    StaticAbility.isScopeFortifiedLand_self
  simp only [hSelf, hEq, hEnchCr, hFort, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- CR 113.6 / CR 702.67a / CR 702.178b: Fortify functions exclusively on the battlefield
(`keywordFunctionsInZone zk (.fortify c) = (zk == .battlefield)`). -/
theorem keywordFunctionsInZone_fortify_iff (zk : ZoneKind) (c : CostSpec) :
    Game.keywordFunctionsInZone zk (.fortify c) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 613.1f / CR 702.67a: Layer-6 wildcard `.loseKeywords #[.fortify {}]` strips any
`Fortify [cost]` from `st.kw`. -/
theorem applyLayer6Removal_loseKeywords_fortify_wildcard (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.fortify {}])
      { st with kw := #[.fortify c] }).kw = #[] := by
  simp [Game.applyLayer6Removal]

/-- CR 613.1f / CR 702.67a: Layer-6 exact `.loseKeywords #[.fortify c]` strips a matching
fortify instance when `(c == c) = true`. -/
theorem applyLayer6Removal_loseKeywords_fortify_exact (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) (hc : (c == c) = true) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.fortify c])
      { st with kw := #[.fortify c] }).kw = #[] := by
  simp [Game.applyLayer6Removal, hc]

/-- CR 613.1f / CR 702.67a: Layer-6 `.loseKeywords #[.fortify c₁]` with non-empty `c₁`
preserves a distinct `Fortify c₂` instance when `(c₁ == c₂) = false`. -/
theorem applyLayer6Removal_loseKeywords_fortify_other_cost_preserves (isOnBf : Bool)
    (c₁ c₂ : CostSpec) (st : Game.Layer6State)
    (hne : c₁.items.isEmpty = false) (hdiff : (c₁ == c₂) = false) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.fortify c₁])
      { st with kw := #[.fortify c₂] }).kw = #[.fortify c₂] := by
  simp [Game.applyLayer6Removal, hne, hdiff]

/-- CR 613.1f: Layer-6 `.all` (`loseAllAbilities`, e.g. *Dress Down* / *Humility*) strips Fortify
keywords and clears expanded activated abilities. -/
theorem applyLayer6Removal_all_strips_fortify (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) :
    (Game.applyLayer6Removal true isOnBf .all { st with kw := #[.fortify c] }).kw = #[] ∧
    (Game.applyLayer6Removal true isOnBf .all { st with kw := #[.fortify c] }).activated = #[] ∧
    (Game.applyLayer6Removal true isOnBf .all { st with kw := #[.fortify c] }).strippedAllAbilities = true :=
  ⟨rfl, rfl, rfl⟩

/-- CR 613.1f / CR 702.67a: `layer6KwFieldsHasExtraKeyword` recognizes Fortify from either
`st.kw` (`KeywordAbility.fortify`) or a bare `isFortify` activated ability. -/
theorem layer6KwFieldsHasExtraKeyword_fortify_of_kw (g : Game) (x : GameObject)
    (c : CostSpec) (retainsBase : Bool) (activated : Array ActivatedAbility)
    (wards : Array CostSpec) :
    g.layer6KwFieldsHasExtraKeyword x #[.fortify c] retainsBase activated wards (.param .fortify) = true := by
  simp [Game.layer6KwFieldsHasExtraKeyword]

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `currentKeywords` for every object. -/
theorem evalLayer6Fast_eq_evalLayer6_fortify (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).kw = (g.evalLayer6 o).kw :=
  Game.evalLayer6Fast_kw g o

end Mtg.Engine
