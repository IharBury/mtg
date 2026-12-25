import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.65 Aura Swap AST, Expansion, & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesAuraSwapLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.65 (Aura Swap)** (`Card/AstFold.lean` + `Card/AstTransform.lean` +
`Game/Layers/Snapshot.lean` + `Proofs/RulesSimpleKeywordLayer6.lean`, completely off
`Mtg.Engine.Game`, `Mtg.Engine.OracleParser`, and `Mtg.Engine.CardPrint`):

- **CR 612.2 / CR 613.1c** (`HasTextChange.applyTextChanges`, `AstFold`, `AstTransform`):
  functoriality of text changes, folds, and transforms on `KeywordAbility.auraSwap`,
  `ActivationMechanicTag.auraSwap`, and `PermanentOp.swapAuraWithHand`.
- **CR 702.65a / CR 113.6 / CR 115.10a / CR 602.1–602.2 / CR 605.1a**
  (`ActivatedAbility.auraSwapAbility`, `KeywordAbility.expand`, `KeywordAbility.expandAll`):
  - Exact instant-speed, untargeted, battlefield-only activated ability executing
    `PermanentOp.swapAuraWithHand .this`
  - Distinctness from Equip and Fortify (`isAuraSwap = true`, `isEquip = false`, `isFortify = false`),
    non-mana ability status (CR 605.1a), injectivity in `CostSpec`
  - Multiple-instance expansion (`expandAll #[.auraSwap c₁, .auraSwap c₂]`)
  - Query helpers (`isAuraSwap`, `auraSwapCosts`, `hasAuraSwap`, `matchesTag`,
    `ParamKeywordTag.auraSwap`, `displayOrder`, zero expanded triggers, and CR 122.1b counter absence)
- **CR 113.6 / CR 613.1f / CR 702.178b** (`Game.keywordFunctionsInZone`,
  `Game.applyLayer6Removal`, `Game.layer6KwFieldsHasExtraKeyword`, and `evalLayer6Fast` agreement):
  - Battlefield-only `keywordFunctionsInZone`
  - Wildcard, exact, selective non-matching, and `.all` Layer-6 removals.
-/

namespace Mtg.Engine

/-! ### 1. AST, `AstFold`, `AstTransform`, & Layer-3 `HasTextChange` Functoriality -/

theorem auraSwap_applyTextChanges (tcs : Array TextChange) (c : CostSpec) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.auraSwap c) =
      KeywordAbility.auraSwap (HasTextChange.applyTextChanges tcs c) := by
  change (if tcs.isEmpty then KeywordAbility.auraSwap c
          else KeywordAbility.auraSwap (HasTextChange.applyTextChanges tcs c)) = _
  split
  · rename_i hemp
    have hc : HasTextChange.applyTextChanges tcs c = c := by
      change (if tcs.isEmpty then c else _) = c
      simp [hemp]
    simp [hc]
  · rfl

theorem auraSwap_applyTextChanges_empty (c : CostSpec) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.auraSwap c) =
      KeywordAbility.auraSwap c := rfl

theorem swapAuraWithHand_applyTextChanges (tcs : Array TextChange) (o : ObjectExpr) :
    HasTextChange.applyTextChanges tcs (PermanentOp.swapAuraWithHand o) =
      PermanentOp.swapAuraWithHand (HasTextChange.applyTextChanges tcs o) := by
  change (if tcs.isEmpty then PermanentOp.swapAuraWithHand o
          else PermanentOp.swapAuraWithHand (HasTextChange.applyTextChanges tcs o)) = _
  split
  · rename_i hemp
    have ho : HasTextChange.applyTextChanges tcs o = o := by
      change (if tcs.isEmpty then o else _) = o
      simp [hemp]
    simp [ho]
  · rfl

theorem swapAuraWithHand_applyTextChanges_empty (o : ObjectExpr) :
    HasTextChange.applyTextChanges #[] (PermanentOp.swapAuraWithHand o) =
      PermanentOp.swapAuraWithHand o := rfl

theorem mapKeywordAbility_auraSwap (tr : AstTransform) (c : CostSpec) :
    tr.mapKeywordAbility (.auraSwap c) = .auraSwap (tr.mapCostSpec c) := rfl

theorem mapActivationMechanicTag_auraSwap (tr : AstTransform) :
    tr.mapActivationMechanicTag .auraSwap = .auraSwap := rfl

theorem mapPermanentOp_swapAuraWithHand (tr : AstTransform) (o : ObjectExpr) :
    tr.mapPermanentOp (.swapAuraWithHand o) = .swapAuraWithHand (tr.expr.mapObjectExpr o) := rfl

theorem foldKeywordAbility_auraSwap {α : Type} (f : AstFold α) (acc : α) (c : CostSpec) :
    f.foldKeywordAbility acc (.auraSwap c) =
      let acc1 := f.onKeyword (.auraSwap c) acc
      if f.expr.shortCircuit acc1 then acc1 else f.foldCostSpec acc1 c := rfl

theorem foldActivationMechanicTag_auraSwap {α : Type} (f : AstFold α) (acc : α) :
    f.foldActivationMechanicTag acc .auraSwap = acc := rfl

theorem foldPermanentOp_swapAuraWithHand {α : Type} (f : AstFold α) (acc : α) (o : ObjectExpr) :
    f.foldPermanentOp acc (.swapAuraWithHand o) = f.expr.foldObjectExpr acc o := rfl

/-! ### 2. CR 702.65a / CR 113.6 / CR 115.10a / CR 605.1a Activated-Ability Structure & Expansion -/

/-- CR 702.65a / CR 113.6 / CR 115.10a / CR 602.1 / CR 605.1a: Structural properties of
`ActivatedAbility.auraSwapAbility c`: exact cost, instant-speed timing, battlefield-only zone,
untargeted (`TargetSpec.none`), body `.permanent (.swapAuraWithHand .this)`, tagged `.auraSwap`,
distinct from Equip and Fortify, not a mana ability, and no per-turn activation cap. -/
theorem ActivatedAbility.auraSwapAbility_properties (c : CostSpec) :
    (ActivatedAbility.auraSwapAbility c).cost = c ∧
    (ActivatedAbility.auraSwapAbility c).timing = .instant ∧
    (ActivatedAbility.auraSwapAbility c).tag? = some .auraSwap ∧
    (ActivatedAbility.auraSwapAbility c).activeZones = #[.battlefield] ∧
    (ActivatedAbility.auraSwapAbility c).effect.targets = TargetSpec.none ∧
    (ActivatedAbility.auraSwapAbility c).effect.body = .permanent (.swapAuraWithHand .this) ∧
    (ActivatedAbility.auraSwapAbility c).isAuraSwap = true ∧
    (ActivatedAbility.auraSwapAbility c).isEquip = false ∧
    (ActivatedAbility.auraSwapAbility c).isFortify = false ∧
    (ActivatedAbility.auraSwapAbility c).isManaAbility = false ∧
    (ActivatedAbility.auraSwapAbility c).turnLimit? = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  let eff : Effect := { body := .permanent (.swapAuraWithHand .this) }
  have hmodes : (ActivatedAbility.auraSwapAbility c).allModes = #[eff] := rfl
  have heff : eff.couldAddMana = false := by
    simp [eff, Effect.couldAddMana, Instruction.couldAddMana, Instruction.couldAddManaFold,
      AstFold.foldInstruction, AstFold.foldInstructionLeaf, AstFold.foldPermanentOp,
      ExprFold.foldObjectExpr, ExprFold.foldObjectExprLeaf]
  have hcm : (ActivatedAbility.auraSwapAbility c).couldAddMana = false := by
    unfold ActivatedAbility.couldAddMana
    rw [hmodes]
    simp only [List.any_toArray, List.any_cons, List.any_nil, Bool.or_false]
    exact heff
  unfold ActivatedAbility.isManaAbility
  dsimp only
  rw [hcm]
  simp

/-- `ActivatedAbility.auraSwapAbility` is injective in its `CostSpec` parameter. -/
theorem ActivatedAbility.auraSwapAbility_injective {c₁ c₂ : CostSpec}
    (h : ActivatedAbility.auraSwapAbility c₁ = ActivatedAbility.auraSwapAbility c₂) : c₁ = c₂ :=
  congrArg ActivatedAbility.cost h

/-- CR 702.65a: `KeywordAbility.expand (.auraSwap c)` lowers exclusively to the single
`ActivatedAbility.auraSwapAbility c`. -/
theorem KeywordAbility.expand_auraSwap (c : CostSpec) :
    (KeywordAbility.expand (.auraSwap c)).activatedAbilities = #[ActivatedAbility.auraSwapAbility c] ∧
    (KeywordAbility.expand (.auraSwap c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.auraSwap c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.auraSwap c)).specialActions = #[] ∧
    (KeywordAbility.expand (.auraSwap c)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.auraSwap c)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.auraSwap c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Multiple instances of Aura swap on a single permanent expand to independent activated
abilities so any of its Aura swap abilities may be activated. -/
theorem KeywordAbility.expandAll_auraSwap_pair (c₁ c₂ : CostSpec) :
    (KeywordAbility.expandAll #[.auraSwap c₁, .auraSwap c₂]).activatedAbilities =
      #[ActivatedAbility.auraSwapAbility c₁, ActivatedAbility.auraSwapAbility c₂] := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map]
  rfl

theorem KeywordAbility.isAuraSwap_auraSwap (c : CostSpec) :
    KeywordAbility.isAuraSwap (.auraSwap c) = true := rfl

theorem KeywordAbility.isAuraSwap_iff (k : KeywordAbility) :
    KeywordAbility.isAuraSwap k = true ↔ ∃ c, k = .auraSwap c := by
  cases k <;> simp [KeywordAbility.isAuraSwap]

theorem KeywordAbility.auraSwapCosts_singleton (c : CostSpec) :
    KeywordAbility.auraSwapCosts #[.auraSwap c] = #[c] := rfl

theorem KeywordAbility.auraSwapCosts_pair (c₁ c₂ : CostSpec) :
    KeywordAbility.auraSwapCosts #[.auraSwap c₁, .auraSwap c₂] = #[c₁, c₂] := rfl

theorem KeywordAbility.hasAuraSwap_singleton (c : CostSpec) :
    KeywordAbility.hasAuraSwap #[.auraSwap c] = true := by
  simp [KeywordAbility.hasAuraSwap, KeywordAbility.isAuraSwap]

theorem KeywordAbility.matchesTag_auraSwap (c : CostSpec) :
    (Keyword.auraSwap c).matchesTag (.param .auraSwap) = true ∧
    ParamKeywordTag.auraSwap.oracleName = "aura swap" :=
  ⟨rfl, rfl⟩

theorem KeywordAbility.displayOrder_auraSwap (c : CostSpec) :
    (Keyword.auraSwap c).displayOrder = 185 := rfl

theorem CardDef.auraSwapCosts_eq (c : CardDef) :
    c.auraSwapCosts = KeywordAbility.auraSwapCosts c.keywords := rfl

theorem CardDef.hasAuraSwap_eq (c : CardDef) :
    c.hasAuraSwap = KeywordAbility.hasAuraSwap c.keywords := rfl

theorem Game.hasAuraSwap_eq (g : Game) (o : GameObject) :
    g.hasAuraSwap o = KeywordAbility.hasAuraSwap (g.currentKeywords o) := rfl

theorem Game.auraSwapCosts_eq (g : Game) (o : GameObject) :
    g.auraSwapCosts o = KeywordAbility.auraSwapCosts (g.currentKeywords o) := rfl

/-- CR 122.1b: No keyword counter grants Aura swap. -/
theorem CounterKind.grantedKeyword?_ne_auraSwap (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (Keyword.auraSwap c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (Keyword.auraSwap c) rfl

/-- Aura swap is purely an activated ability and contributes zero expanded keyword triggers. -/
theorem Game.expandedKeywordTriggers_auraSwap_empty (c : CostSpec) :
    Game.expandedKeywordTriggers #[.auraSwap c] = #[] := rfl

/-! ### 3. CR 113.6 / CR 613.1f / CR 702.178b Zone Scope & Layer-6 Contracts -/

/-- CR 113.6 / CR 702.65a / CR 702.178b: Aura swap functions exclusively on the battlefield
(`keywordFunctionsInZone zk (.auraSwap c) = (zk == .battlefield)`). -/
theorem keywordFunctionsInZone_auraSwap_iff (zk : ZoneKind) (c : CostSpec) :
    Game.keywordFunctionsInZone zk (.auraSwap c) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 613.1f / CR 702.65a: Layer-6 wildcard `.loseKeywords #[.auraSwap {}]` strips any
`Aura swap [cost]` from `st.kw`. -/
theorem applyLayer6Removal_loseKeywords_auraSwap_wildcard (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.auraSwap {}])
      { st with kw := #[.auraSwap c] }).kw = #[] := by
  simp [Game.applyLayer6Removal]

/-- CR 613.1f / CR 702.65a: Layer-6 exact `.loseKeywords #[.auraSwap c]` strips a matching
Aura swap instance when `(c == c) = true`. -/
theorem applyLayer6Removal_loseKeywords_auraSwap_exact (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) (hc : (c == c) = true) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.auraSwap c])
      { st with kw := #[.auraSwap c] }).kw = #[] := by
  simp [Game.applyLayer6Removal, hc]

/-- CR 613.1f / CR 702.65a: Layer-6 `.loseKeywords #[.auraSwap c₁]` with non-empty `c₁`
preserves a distinct `Aura swap c₂` instance when `(c₁ == c₂) = false`. -/
theorem applyLayer6Removal_loseKeywords_auraSwap_other_cost_preserves (isOnBf : Bool)
    (c₁ c₂ : CostSpec) (st : Game.Layer6State)
    (hne : c₁.items.isEmpty = false) (hdiff : (c₁ == c₂) = false) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.auraSwap c₁])
      { st with kw := #[.auraSwap c₂] }).kw = #[.auraSwap c₂] := by
  simp [Game.applyLayer6Removal, hne, hdiff]

/-- CR 613.1f: Layer-6 `.all` (`loseAllAbilities`, e.g. *Dress Down* / *Humility*) strips
Aura swap keywords and clears expanded activated abilities. -/
theorem applyLayer6Removal_all_strips_auraSwap (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) :
    (Game.applyLayer6Removal true isOnBf .all { st with kw := #[.auraSwap c] }).kw = #[] ∧
    (Game.applyLayer6Removal true isOnBf .all { st with kw := #[.auraSwap c] }).activated = #[] ∧
    (Game.applyLayer6Removal true isOnBf .all { st with kw := #[.auraSwap c] }).strippedAllAbilities = true :=
  ⟨rfl, rfl, rfl⟩

/-- CR 613.1f / CR 702.65a: `layer6KwFieldsHasExtraKeyword` recognizes Aura swap from `st.kw`. -/
theorem layer6KwFieldsHasExtraKeyword_auraSwap_of_kw (g : Game) (x : GameObject)
    (c : CostSpec) (retainsBase : Bool) (activated : Array ActivatedAbility)
    (wards : Array CostSpec) :
    g.layer6KwFieldsHasExtraKeyword x #[.auraSwap c] retainsBase activated wards (.param .auraSwap) = true := by
  simp [Game.layer6KwFieldsHasExtraKeyword]

/-- CR 613.1f / CR 702.65a: `layer6KwFieldsHasExtraKeyword` recognizes Aura swap from a granted
`isAuraSwap` activated ability even when `st.kw` is empty. -/
theorem layer6KwFieldsHasExtraKeyword_auraSwap_of_activated (g : Game) (x : GameObject)
    (c : CostSpec) (retainsBase : Bool) (wards : Array CostSpec) :
    g.layer6KwFieldsHasExtraKeyword x #[] retainsBase #[ActivatedAbility.auraSwapAbility c] wards (.param .auraSwap) = true := by
  simp [Game.layer6KwFieldsHasExtraKeyword, ActivatedAbility.isAuraSwap, ActivatedAbility.auraSwapAbility]
  right
  decide

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `currentKeywords` for every object. -/
theorem evalLayer6Fast_eq_evalLayer6_auraSwap (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).kw = (g.evalLayer6 o).kw :=
  Game.evalLayer6Fast_kw g o

end Mtg.Engine
