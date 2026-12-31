import Mtg.Engine.Proofs.RulesHistoricCore
import Mtg.Engine.Game.Interpreter.Common
import Mtg.Engine.Game.Timing
import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.Targeting
import Mtg.Engine.Game.TriggerMatch.Patterns

/-!
# CR 700.6 Historic Cast-Filter, Face-Down, Targeting & Trigger Proofs (`Mtg.Engine.Proofs.RulesHistoric`)

Non-precompiled `Mtg.Engine.Game`-tier Tier-B formal proof suite (re-exporting
`Mtg.Engine.Proofs.RulesHistoricCore`) covering **CR 700.6 ("Historic")** across the
runtime casting, face-down Morph/Disguise permission, targeting, and trigger-matching
subsystems:

> **CR 700.6.** The term historic refers to an object that has the legendary supertype,
> the artifact card type, or the Saga subtype.

1. **Cast/Play Filter Relaxation (`Mtg/Engine/Game/Interpreter/Common.lean`, CR 700.6 / 601.2 / 305.1)**:
   - `Game.relaxSpellKindForCastFilterTransform_historic`,
     `Game.relaxSpellKindForCastFilterTransform_not_historic`,
     `Game.relaxSpellKindForCastFilterTransform_historic_spell`:
     `relaxSpellKindForCastFilterTransform` fixes `ObjectPred.historic` and
     `.not ObjectPred.historic` identically and relaxes `.all #[ObjectPred.historic, .isKind .spell]`
     to `.all #[ObjectPred.historic, .not (.hasType .land)]`.
   - `Game.evalCastFilter_historic`, `Game.evalCastFilter_not_historic`,
     `Game.evalCastFilter_historic_spell`, `Game.evalCastFilter_historic_spell_land_false`:
     exact CR 700.6 evaluation of `Game.evalCastFilter` on historic filters, including that
     a land (even a legendary artifact land) never satisfies a historic-spell cast filter.

2. **Face-Down Morph/Disguise Probes & Top-of-Library Permissions (`Timing.lean`, `Casting.lean`,
   CR 700.6 / 702.37a / 702.168a / 708.2a)**:
   - `Game.morphCharacteristicFace_not_historic`,
     `Game.morphCharacteristicFace_manaCost_not_containsX`,
     `Game.morphSpellFace_not_historic`: face-down Morph/Disguise characteristic and spell faces
     are never artifacts, never legendary, and never Sagas, and carry no `{X}` in their mana cost.
   - `Game.baseCard_morphFaceDownProbe_nonBattlefield`,
     `Game.evalLayer4NonBattlefield_morphFaceDownProbe_not_historic`,
     `Game.morphFaceDownProbe_nonBattlefield_not_historic`,
     `Game.evalObjectPred_morphFaceDownProbe_historic_false`: a face-down Morph/Disguise probe
     of any non-battlefield, non-stack card (even a legendary artifact Saga) evaluates as
     non-historic under `EvalExpr.evalObjectPred`.
   - `Game.staticAbilityLibraryPlayOnlyHistoric`,
     `Game.controlsStaticPlayFromZone_library_morphFaceDownProbe_historic_false`,
     `Game.canPlayFaceDownFromOrigin_library_historic_only_false`,
     `Game.canCastMorphFaceDown_library_historic_only_false`,
     `Game.canCastMorphFaceDown_library_crystalSkull_false`:
     formalizes the official Gatherer ruling (*Crystal Skull, Isu Spyglass*): a top-of-library
     permission restricted to historic cards/spells cannot cast a historic card face down via
     Morph or Disguise because the resulting face-down spell is not historic.

3. **Targeting Legality (`Mtg/Engine/Game/Targeting.lean`, CR 115.1 / 115.5 / 700.6)**:
   - `Game.legalPermanentTargets_historic_mem`,
     `Game.legalGraveyardCardTargets_historic_mem`,
     `Game.legalStackSpellTargets_historic_mem`: exact membership characterizations across
     battlefield permanents, graveyard cards, and spells on the stack.
   - `Game.legalTargetsForDomainLeaf_historic_battlefield_mem`,
     `Game.legalTargetsForDomainLeaf_historic_stack_mem`,
     `Game.legalTargetsForDomain_historic_battlefield_mem`: end-to-end `TargetDomain` target
     enumeration for `"target historic permanent"` and `"target historic spell"`.

4. **Trigger Event Masks & Historic-Spell Trigger Matching (`TriggerMatch/Patterns.lean`,
   CR 603.2 / 305.1 / 700.6)**:
   - `Game.BatchEventMask.addZoneChange_hasCast`,
     `Game.BatchEventMask.addRuleChange_zone_hasCast`,
     `Game.BatchEventMask.ofBatch_no_spellCast_hasCast_false`,
     `Game.BatchEventMask.ofBatch_singleton_playLand_hasCast_false`,
     `Game.patternCouldMatchMask_castHistoricSpell_playLand_false`: playing a land (even a
     legendary artifact land) never sets `hasCast` and never passes `patternCouldMatchMask`
     for a `"Whenever you cast a historic spell"` trigger.
   - `Game.matchCastAndTargetPattern_castHistoricSpell_no_spellCast_empty`,
     `Game.matchCastAndTargetPattern_castHistoricSpell_playLand_empty`,
     `Game.matchCastAndTargetPattern_castHistoricSpell_singleton_nonHistoric_empty`,
     `Game.matchCastAndTargetPattern_castHistoricSpell_singleton_hit_implies_historic`,
     `Game.matchCastAndTargetPattern_copyHistoricSpell_singleton_nonHistoric_empty`,
     `Game.matchCastAndTargetPattern_copyHistoricSpell_singleton_hit_implies_historic`:
     exact CR 700.6 soundness and non-triggering theorems for cast-historic-spell and
     copy-historic-spell triggers (including the official ruling that playing a historic land
     never triggers a cast-historic-spell ability).
-/

namespace Mtg.Engine
namespace Game

/-! ### 1. Cast/Play Filter Relaxation (`Interpreter/Common.lean`, CR 700.6 / 601.2 / 305.1) -/

/-- CR 700.6: `relaxSpellKindForCastFilterTransform` leaves `ObjectPred.historic` unchanged. -/
theorem relaxSpellKindForCastFilterTransform_historic :
    relaxSpellKindForCastFilterTransform.mapObjectPred ObjectPred.historic = ObjectPred.historic := by
  unfold ObjectPred.historic
  rw [ExprTransform.mapObjectPred.eq_def]
  have h1 :
      relaxSpellKindForCastFilterTransform.mapObjectPred (.hasType .artifact) =
        .hasType .artifact := by
    rw [ExprTransform.mapObjectPred.eq_def]; rfl
  have h2 :
      relaxSpellKindForCastFilterTransform.mapObjectPred (.hasSupertype .legendary) =
        .hasSupertype .legendary := by
    rw [ExprTransform.mapObjectPred.eq_def]; rfl
  have h3 :
      relaxSpellKindForCastFilterTransform.mapObjectPred (.hasSubtype (.literal .saga)) =
        .hasSubtype (.literal .saga) := by
    rw [ExprTransform.mapObjectPred.eq_def]; rfl
  have hmap :
      (#[ObjectPred.hasType .artifact, .hasSupertype .legendary, .hasSubtype (.literal .saga)].attach.map
        fun ⟨p, _⟩ => relaxSpellKindForCastFilterTransform.mapObjectPred p) =
      #[.hasType .artifact, .hasSupertype .legendary, .hasSubtype (.literal .saga)] := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_map, Array.getElem_attach]
      have hi3 : i < 3 := hi2
      match i with
      | 0 => exact h1
      | 1 => exact h2
      | 2 => exact h3
  dsimp only
  rw [hmap]
  rfl

/-- CR 700.6: `relaxSpellKindForCastFilterTransform` leaves `.not ObjectPred.historic` unchanged. -/
theorem relaxSpellKindForCastFilterTransform_not_historic :
    relaxSpellKindForCastFilterTransform.mapObjectPred (.not ObjectPred.historic) =
      .not ObjectPred.historic := by
  rw [ExprTransform.mapObjectPred.eq_def]
  dsimp only
  rw [relaxSpellKindForCastFilterTransform_historic]
  rfl

/-- CR 700.6 / 601.2: `relaxSpellKindForCastFilterTransform` preserves `ObjectPred.historic`
while relaxing `.isKind .spell` to `.not (.hasType .land)`. -/
theorem relaxSpellKindForCastFilterTransform_historic_spell :
    relaxSpellKindForCastFilterTransform.mapObjectPred
        (.all #[ObjectPred.historic, .isKind .spell]) =
      .all #[ObjectPred.historic, .not (.hasType .land)] := by
  rw [ExprTransform.mapObjectPred.eq_def]
  have hsp :
      relaxSpellKindForCastFilterTransform.mapObjectPred (.isKind .spell) =
        .not (.hasType .land) := by
    rw [ExprTransform.mapObjectPred.eq_def]; rfl
  have hmap :
      (#[ObjectPred.historic, ObjectPred.isKind .spell].attach.map
        fun ⟨p, _⟩ => relaxSpellKindForCastFilterTransform.mapObjectPred p) =
      #[ObjectPred.historic, .not (.hasType .land)] := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_map, Array.getElem_attach]
      have hi2' : i < 2 := hi2
      match i with
      | 0 => exact relaxSpellKindForCastFilterTransform_historic
      | 1 => exact hsp
  dsimp only
  rw [hmap]
  rfl

/-- CR 700.6: `Game.evalCastFilter` on `ObjectPred.historic` evaluates the exact CR 700.6
three-way disjunction (`isArtifact || isLegendary || hasSubtype .saga`). -/
theorem evalCastFilter_historic (g : Game) (env : EvalEnv) (o : GameObject) :
    g.evalCastFilter env o ObjectPred.historic =
      ((EvalExpr.boardState g env).isArtifact o ||
        (EvalExpr.boardState g env).isLegendary o ||
        (EvalExpr.boardState g env).hasSubtype o .saga) := by
  unfold evalCastFilter
  rw [relaxSpellKindForCastFilterTransform_historic]
  exact EvalExpr.evalObjectPredWith_live_historic EvalExpr.fullOps g env o {}

/-- CR 700.6: `Game.evalCastFilter` on `.not ObjectPred.historic`. -/
theorem evalCastFilter_not_historic (g : Game) (env : EvalEnv) (o : GameObject) :
    g.evalCastFilter env o (.not ObjectPred.historic) =
      !((EvalExpr.boardState g env).isArtifact o ||
        (EvalExpr.boardState g env).isLegendary o ||
        (EvalExpr.boardState g env).hasSubtype o .saga) := by
  unfold evalCastFilter
  rw [relaxSpellKindForCastFilterTransform_not_historic]
  exact EvalExpr.evalObjectPredWith_live_not_historic EvalExpr.fullOps g env o {}

/-- CR 700.6 / 305.1 / 601.2: `Game.evalCastFilter` on `"historic spell"` matches iff `o`
is historic and is not a land card. -/
theorem evalCastFilter_historic_spell (g : Game) (env : EvalEnv) (o : GameObject) :
    g.evalCastFilter env o (.all #[ObjectPred.historic, .isKind .spell]) =
      (((EvalExpr.boardState g env).isArtifact o ||
        (EvalExpr.boardState g env).isLegendary o ||
        (EvalExpr.boardState g env).hasSubtype o .saga) &&
        !(EvalExpr.boardState g env).isLand o) := by
  unfold evalCastFilter
  rw [relaxSpellKindForCastFilterTransform_historic_spell]
  unfold EvalExpr.evalObjectPred EvalExpr.evalObjectPredWith
  have hfuel : EvalExpr.defaultEvalFuel = (EvalExpr.defaultEvalFuel - 3) + 3 := rfl
  rw [hfuel, EvalExpr.evalObjectPredFuel.eq_def]
  change (#[ObjectPred.historic, .not (.hasType .land)] : Array ObjectPred).all
      (fun q => EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) q {}
        ((EvalExpr.defaultEvalFuel - 3) + 2)) = _
  rw [← Array.all_toList]
  change ([ObjectPred.historic, .not (.hasType .land)] : List ObjectPred).all
      (fun q => EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) q {}
        ((EvalExpr.defaultEvalFuel - 3) + 2)) = _
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [EvalExpr.evalObjectPredFuel_historic]
  have hland :
      EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) (.not (.hasType .land)) {}
          ((EvalExpr.defaultEvalFuel - 3) + 2) =
        !(EvalExpr.boardState g env).isLand o := by
    rw [EvalExpr.evalObjectPredFuel.eq_def]
    dsimp only
    rw [EvalExpr.evalObjectPredFuel.eq_def]
    rfl
  rw [hland]
  rfl

/-- CR 305.1 / 700.6: A land card—even a legendary artifact land—never matches a
historic-spell cast filter. -/
theorem evalCastFilter_historic_spell_land_false (g : Game) (env : EvalEnv) (o : GameObject)
    (hland : (EvalExpr.boardState g env).isLand o = true) :
    g.evalCastFilter env o (.all #[ObjectPred.historic, .isKind .spell]) = false := by
  rw [evalCastFilter_historic_spell, hland]
  simp

/-! ### 2. Face-Down Morph/Disguise Probes & Crystal Skull Rule (`Timing.lean`, `Casting.lean`) -/

private theorem creature_not_contains_artifact :
    (#[CardType.creature] : Array CardType).contains .artifact = false := by
  simp [Array.contains]; rfl

private theorem creature_not_contains_land :
    (#[CardType.creature] : Array CardType).contains .land = false := by
  simp [Array.contains]; rfl

/-- CR 700.6 / 702.37a / 702.168a / 708.2a: `morphCharacteristicFace` is a nameless, colorless
2/2 creature with no artifact type, no legendary supertype, and no Saga subtype. -/
theorem morphCharacteristicFace_not_historic (isDisguise : Bool) :
    (morphCharacteristicFace isDisguise).types.contains .artifact = false ∧
    (morphCharacteristicFace isDisguise).supertypes.contains .legendary = false ∧
    (morphCharacteristicFace isDisguise).subtypes.contains .saga = false := by
  unfold morphCharacteristicFace
  exact ⟨creature_not_contains_artifact, by simp, by simp⟩

/-- CR 708.2a: `morphCharacteristicFace` has no mana cost, hence no `{X}` symbol. -/
theorem morphCharacteristicFace_manaCost_not_containsX (isDisguise : Bool) :
    (morphCharacteristicFace isDisguise).manaCost.containsX = false := by
  dsimp only [morphCharacteristicFace, ManaCost.containsX, ManaCost.empty]
  simp

/-- CR 700.6 / 702.37a / 708.2a: `morphSpellFace` is neither an artifact, nor legendary,
nor a Saga. -/
theorem morphSpellFace_not_historic :
    morphSpellFace.types.contains .artifact = false ∧
    morphSpellFace.supertypes.contains .legendary = false ∧
    morphSpellFace.subtypes.contains .saga = false := by
  unfold morphSpellFace
  exact ⟨creature_not_contains_artifact, by simp, by simp⟩

private theorem morphCharacteristicFace_not_changeling (isDisguise : Bool) :
    (morphCharacteristicFace isDisguise).hasSimpleKeyword .changeling = false := by
  cases isDisguise
  · simp [morphCharacteristicFace, CardDef.hasSimpleKeyword, KeywordAbility.hasSimple]
  · simp [morphCharacteristicFace, CardDef.hasSimpleKeyword, KeywordAbility.hasSimple]
    rfl

/-- CR 708.2a: For a non-battlefield, non-stack object `orig` when `g.layerSummary.hasCopy = false`,
`g.baseCard (g.morphFaceDownProbe orig)` is the `morphCharacteristicFace`. -/
theorem baseCard_morphFaceDownProbe_nonBattlefield (g : Game) (orig : GameObject)
    (hzoneBf : orig.zone ≠ .battlefield) (hzoneSt : orig.zone ≠ .stack)
    (hnoCopy : g.layerSummary.hasCopy = false) :
    g.baseCard (g.morphFaceDownProbe orig) =
      morphCharacteristicFace
        { g.playBaseCard orig with keywords := g.currentKeywords (unmaskExiledForPlay orig) }.disguiseCost?.isSome := by
  unfold morphFaceDownProbe baseCard copiableValues unmaskedCopiableValues isFaceDownMasked isFaceDownExiled
  have hbfBeq : (orig.zone == .battlefield) = false := by
    cases hoz : orig.zone with
    | battlefield => exact absurd hoz hzoneBf
    | _ => rfl
  have hstBeq : (orig.zone == .stack) = false := by
    cases hoz : orig.zone with
    | stack => exact absurd hoz hzoneSt
    | _ => rfl
  simp [hbfBeq, hstBeq, hnoCopy]

/-- CR 700.6 / 708.2a: `evalLayer4NonBattlefield` on `g.morphFaceDownProbe orig` produces a
non-artifact, non-legendary, non-Saga creature for any non-battlefield, non-stack card `orig`
(regardless of `orig.printed` being legendary, an artifact, or a Saga). -/
theorem evalLayer4NonBattlefield_morphFaceDownProbe_not_historic (g : Game) (orig : GameObject)
    (hzoneBf : orig.zone ≠ .battlefield) (hzoneSt : orig.zone ≠ .stack)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnb : isBestowAura orig = false) :
    (g.evalLayer4NonBattlefield (g.morphFaceDownProbe orig)).types.contains .artifact = false ∧
    (g.evalLayer4NonBattlefield (g.morphFaceDownProbe orig)).supertypes.contains .legendary = false ∧
    (g.evalLayer4NonBattlefield (g.morphFaceDownProbe orig)).subtypes.contains .saga = false := by
  have hbc := g.baseCard_morphFaceDownProbe_nonBattlefield orig hzoneBf hzoneSt hnoCopy
  have hnbProbe : isBestowAura (g.morphFaceDownProbe orig) = false := hnb
  have hfdProbe : isFaceDownMasked (g.morphFaceDownProbe orig) = false := by
    unfold isFaceDownMasked morphFaceDownProbe
    rfl
  unfold evalLayer4NonBattlefield
  rw [hbc, hnbProbe, hfdProbe]
  generalize { g.playBaseCard orig with keywords := g.currentKeywords (unmaskExiledForPlay orig) }.disguiseCost?.isSome = isD
  have hch : (morphCharacteristicFace isD).hasSimpleKeyword .changeling = false :=
    morphCharacteristicFace_not_changeling isD
  have hsubsEmpty :
      (if (g.evalLayer3 (g.morphFaceDownProbe orig)).isEmpty then
        (morphCharacteristicFace isD).subtypes
       else
        (morphCharacteristicFace isD).subtypes.map
          (TextChange.applySubtype (g.evalLayer3 (g.morphFaceDownProbe orig)))) = #[] := by
    unfold morphCharacteristicFace
    cases (g.evalLayer3 (g.morphFaceDownProbe orig)).isEmpty <;> simp
  have hAnyEmpty : ∀ (f : StaticAbility → Bool), (#[] : Array StaticAbility).any f = false :=
    fun _ => by simp
  dsimp only
  rw [hsubsEmpty, hch]
  simp only [morphCharacteristicFace, Array.isEmpty_empty, Bool.or_true,
    ↓reduceIte, Array.foldl_empty, Bool.false_eq_true, Bool.not_false, hAnyEmpty,
    Bool.false_or]
  exact ⟨creature_not_contains_artifact, by simp, by simp⟩

/-- CR 700.6 / 702.37a / 702.168a / 708.2a: Under clean Layer-1/Layer-4 non-battlefield
conditions, `g.morphFaceDownProbe orig` is neither an artifact, nor legendary, nor a Saga. -/
theorem morphFaceDownProbe_nonBattlefield_not_historic (g : Game) (orig : GameObject)
    (hzoneBf : orig.zone ≠ .battlefield) (hzoneSt : orig.zone ≠ .stack)
    (hlki : orig.isLkiSnapshot = false)
    (hnb : isBestowAura orig = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries (g.morphFaceDownProbe orig)).isEmpty = true)
    (hnoPeerTypes : (g.nonBfPeerAddedNonCreatureTypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true)
    (hnoPeerSups : (g.nonBfPeerAddedSupertypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true) :
    g.isArtifact (g.morphFaceDownProbe orig) = false ∧
    g.isLegendary (g.morphFaceDownProbe orig) = false ∧
    g.hasSubtype (g.morphFaceDownProbe orig) .saga = false := by
  have hbc := g.baseCard_morphFaceDownProbe_nonBattlefield orig hzoneBf hzoneSt hnoCopy
  have hbfProbe : (g.morphFaceDownProbe orig).isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield morphFaceDownProbe
    dsimp only
    cases hoz : orig.zone with
    | battlefield => exact absurd hoz hzoneBf
    | _ => rfl
  have hstProbe : ((g.morphFaceDownProbe orig).zone == .stack) = false := by
    unfold morphFaceDownProbe
    dsimp only
    cases hoz : orig.zone with
    | stack => exact absurd hoz hzoneSt
    | _ => rfl
  have hlkiProbe : (g.morphFaceDownProbe orig).isLkiSnapshot = false := hlki
  have hnbProbe : isBestowAura (g.morphFaceDownProbe orig) = false := hnb
  have hfbc : g.fastBaseCard g.layerSummary.hasCopy (g.morphFaceDownProbe orig) =
      morphCharacteristicFace
        { g.playBaseCard orig with keywords := g.currentKeywords (unmaskExiledForPlay orig) }.disguiseCost?.isSome := by
    unfold fastBaseCard
    have hbfBeq : ((g.morphFaceDownProbe orig).zone == .battlefield) = false := by
      unfold morphFaceDownProbe
      dsimp only
      cases hoz : orig.zone with
      | battlefield => exact absurd hoz hzoneBf
      | _ => rfl
    simp only [hnoCopy, hbfBeq, Bool.false_and, Bool.false_or, Bool.or_false]
    split
    · exact hbc
    · rfl
  have hAnyEmpty : ∀ (f : StaticAbility → Bool), (#[] : Array StaticAbility).any f = false :=
    fun _ => by simp
  refine ⟨?_, ?_, ?_⟩
  · unfold isArtifact hasType types
    simp only [hlkiProbe, hnbProbe, hbfProbe, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      hbc, morphCharacteristicFace, hnoPeerTypes, Bool.not_true, Bool.or_false]
    simp only [hAnyEmpty, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact creature_not_contains_artifact
  · unfold isLegendary hasSupertype supertypes
    simp only [hlkiProbe, hbfProbe, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hbc,
      morphCharacteristicFace, hnoPeerSups, Bool.not_true, Bool.or_false,
      hAnyEmpty, Bool.and_false]
    simp
  · unfold hasSubtype hasActiveStackSubtypeAddEffect
    simp only [hlkiProbe, hnbProbe, hbfProbe, hstProbe, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      hfbc, hnoPeer, Bool.not_true, Bool.and_false, Bool.false_and]
    have hch : (morphCharacteristicFace
        { g.playBaseCard orig with keywords := g.currentKeywords (unmaskExiledForPlay orig) }.disguiseCost?.isSome).hasSimpleKeyword .changeling = false :=
      morphCharacteristicFace_not_changeling _
    simp only [hch, Bool.not_false]
    simp only [morphCharacteristicFace, Array.isEmpty_empty, hAnyEmpty, Bool.and_false,
      Bool.not_false, Bool.true_and]
    rw [creature_not_contains_land]
    simp

/-- CR 700.6 / 702.37a / 702.168a / 708.2a: Evaluating `ObjectPred.historic` on a face-down
Morph/Disguise probe of any non-battlefield, non-stack card returns `false`. -/
theorem evalObjectPred_morphFaceDownProbe_historic_false (g : Game) (env : EvalEnv)
    (orig : GameObject)
    (hnoLb : env.lookBackState? = none)
    (hzoneBf : orig.zone ≠ .battlefield) (hzoneSt : orig.zone ≠ .stack)
    (hlki : orig.isLkiSnapshot = false)
    (hnb : isBestowAura orig = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries (g.morphFaceDownProbe orig)).isEmpty = true)
    (hnoPeerTypes : (g.nonBfPeerAddedNonCreatureTypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true)
    (hnoPeerSups : (g.nonBfPeerAddedSupertypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true) :
    EvalExpr.evalObjectPred g env (.live (g.morphFaceDownProbe orig)) ObjectPred.historic = false := by
  unfold EvalExpr.evalObjectPred
  rw [EvalExpr.evalObjectPredWith_live_historic_no_lookBack EvalExpr.fullOps g env
    (g.morphFaceDownProbe orig) hnoLb {}]
  have ⟨hA, hL, hS⟩ :=
    g.morphFaceDownProbe_nonBattlefield_not_historic orig hzoneBf hzoneSt hlki hnb hnoCopy hnoPeer hnoPeerTypes hnoPeerSups
  rw [hA, hL, hS]
  rfl

/-- Predicate holding when every active static `.play (.mayPlayFrom ...)` rule in `ab`
that permits playing or casting from `.library` filters strictly by `ObjectPred.historic`
(e.g. *Crystal Skull, Isu Spyglass*). -/
def staticAbilityLibraryPlayOnlyHistoric (g : Game) (p : PlayerId) (src : GameObject)
    (ab : StaticAbility) : Prop :=
  let checkRule (cond? : Option Condition) (r : RuleModification) : Prop :=
    cond?.all (EvalExpr.evalCondition g { controller := p, sourceId := some src.id }) = true →
    match r with
    | .play (.mayPlayFrom (fromZone := z) (pred := pred) (linkedExile := false)
        (secondZone? := z2?) (asBeamMeUp := false) (extraCost? := none)
        (altCost? := none) (thisCardOnly := false) (asSneak := false)
        (payLifeInsteadOfMana := false) ..) =>
      (z == .library || z2? == some .library) = true → pred = ObjectPred.historic
    | _ => True
  match ab with
  | .ruleModifying cond? rule => ∀ r ∈ rule.flatten, checkRule cond? r
  | .continuous cond? _ mod =>
    ∀ m ∈ mod.flatten, match m with
      | .applyRule rule => ∀ r ∈ rule.flatten, checkRule cond? r
      | _ => True
  | _ => True

/-- CR 700.6 / 702.37a / 702.168a / 708.2a (*Crystal Skull, Isu Spyglass* Gatherer ruling):
If every static `.play` rule controlled by `p` that permits `.library` play is a `.mayPlayFrom`
rule filtered by `ObjectPred.historic` (such as *Crystal Skull, Isu Spyglass*'s `"You may play
historic lands and cast historic spells from the top of your library"`), then
`controlsStaticPlayFromZone` returns `false` on `g.morphFaceDownProbe orig` for a top-of-library
card `orig`—even when `orig` itself is a historic card. -/
theorem controlsStaticPlayFromZone_library_morphFaceDownProbe_historic_false (g : Game)
    (p : PlayerId) (orig : GameObject)
    (hlib : orig.zone = .library p)
    (hlki : orig.isLkiSnapshot = false)
    (hnb : isBestowAura orig = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries (g.morphFaceDownProbe orig)).isEmpty = true)
    (hnoPeerTypes : (g.nonBfPeerAddedNonCreatureTypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true)
    (hnoPeerSups : (g.nonBfPeerAddedSupertypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true)
    (honlyHist :
      ∀ src ∈ g.permanentsOf p, ∀ ab ∈ g.staticAbilities src,
        g.staticAbilityLibraryPlayOnlyHistoric p src ab) :
    g.controlsStaticPlayFromZone p (g.morphFaceDownProbe orig) .library = false := by
  have hzoneBf : orig.zone ≠ .battlefield := by rw [hlib]; intro h; cases h
  have hzoneSt : orig.zone ≠ .stack := by rw [hlib]; intro h; cases h
  have hbc := g.baseCard_morphFaceDownProbe_nonBattlefield orig hzoneBf hzoneSt hnoCopy
  have hnoX : (g.baseCard (g.morphFaceDownProbe orig)).manaCost.containsX = false := by
    rw [hbc]
    exact morphCharacteristicFace_manaCost_not_containsX _
  have hnotHist :
      ∀ (env : EvalEnv), env.lookBackState? = none →
        EvalExpr.evalObjectPred g env (.live (g.morphFaceDownProbe orig)) ObjectPred.historic = false :=
    fun env hlb =>
      g.evalObjectPred_morphFaceDownProbe_historic_false env orig hlb hzoneBf hzoneSt hlki hnb
        hnoCopy hnoPeer hnoPeerTypes hnoPeerSups
  unfold controlsStaticPlayFromZone controlsNonOneShotStaticPlayFromZone anyControlledPlayRule
  have hlibNeGy : (ZoneKind.library == .graveyard) = false := rfl
  simp only [hlibNeGy, Bool.false_and, Bool.false_or, Bool.or_false]
  rw [Array.any_eq_false]
  intro i hi
  by_cases hbfC : (g.boardStaticsCandidates staticHasAnyPlayRule)[i].isOnBattlefield = true
  · by_cases hctrlC : g.controlledBy (g.boardStaticsCandidates staticHasAnyPlayRule)[i] p = true
    · simp only [hbfC, hctrlC, Bool.true_and, Bool.not_eq_true]
      rw [Array.any_eq_false]
      intro j hj
      rw [Bool.not_eq_true]
      have hmemP := mem_permanentsOf_of_mem_boardStaticsCandidates (Array.getElem_mem hi) hbfC hctrlC
      have hsrcRule := honlyHist _ hmemP _ (Array.getElem_mem hj)
      have hImpl :
          ∀ (ab : StaticAbility) (f : Option Condition → RuleModification → Bool),
            (∀ cond? r,
              (cond?.all (EvalExpr.evalCondition g
                  { controller := p, sourceId := some (g.boardStaticsCandidates staticHasAnyPlayRule)[i].id }) = true →
                match r with
                | .play (.mayPlayFrom (fromZone := z) (pred := pred) (linkedExile := false)
                    (secondZone? := z2?) (asBeamMeUp := false) (extraCost? := none)
                    (altCost? := none) (thisCardOnly := false) (asSneak := false)
                    (payLifeInsteadOfMana := false) ..) =>
                  (z == .library || z2? == some .library) = true → pred = ObjectPred.historic
                | _ => True) →
              f cond? r = false) →
            g.staticAbilityLibraryPlayOnlyHistoric p (g.boardStaticsCandidates staticHasAnyPlayRule)[i] ab →
            ab.anyRule f = false := by
        intro ab f hrule hab
        cases ab with
        | ruleModifying cond? rule =>
          unfold StaticAbility.anyRule StaticAbility.anyRuleWithScope
          dsimp only
          rw [Array.any_eq_false]
          intro k hk
          rw [Bool.not_eq_true]
          exact hrule cond? rule.flatten[k] (hab _ (Array.getElem_mem hk))
        | continuous cond? sc mod =>
          unfold StaticAbility.anyRule StaticAbility.anyRuleWithScope
          dsimp only
          rw [Array.any_eq_false]
          intro k hk
          rw [Bool.not_eq_true]
          have hmod := hab _ (Array.getElem_mem hk)
          cases hm : mod.flatten[k] with
          | applyRule r =>
            simp only [hm] at hmod ⊢
            rw [Array.any_eq_false]
            intro l hl
            rw [Bool.not_eq_true]
            exact hrule cond? r.flatten[l] (hmod _ (Array.getElem_mem hl))
          | _ => rfl
        | _ => rfl
      refine hImpl _ _ (fun cond? r hcheck => ?_) hsrcRule
      apply Bool.eq_false_iff.mpr
      intro hr
      simp only [Bool.and_eq_true] at hr
      rcases hr with ⟨hcond, hr2⟩
      have hcheck' := hcheck hcond
      cases r with
      | play pr =>
        cases pr with
        | mayPlayFrom who z pred landsAllowed linkedExile castAnyColorMana freeCast onceEachTurn
            z2? enterCounter? asBeamMeUp cantReturnSource zo? extraCost? altCost? thisCardOnly
            grantDieExileGainLife? asSneak enterCounterCreaturesOnly exiledThisTurnOnly perPermType
            asFlash duringYourTurn castAnyTypeMana payLifeInsteadOfMana asWarp asBlitz
            entersTapped grantHaste onlyLifeLossMana onceLandAndSpell asBestow enterAddSubtype? notOwnedByCaster =>
          cases linkedExile with
          | true => exact Bool.noConfusion hr2
          | false =>
          cases asBeamMeUp with
          | true => exact Bool.noConfusion hr2
          | false =>
          cases extraCost? with
          | some _ => exact Bool.noConfusion hr2
          | none =>
          cases altCost? with
          | some _ => exact Bool.noConfusion hr2
          | none =>
          cases thisCardOnly with
          | true => exact Bool.noConfusion hr2
          | false =>
          cases asSneak with
          | true => exact Bool.noConfusion hr2
          | false =>
          cases payLifeInsteadOfMana with
          | true => exact Bool.noConfusion hr2
          | false =>
            simp only [Bool.and_eq_true] at hr2
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hpredOrX⟩ := hr2
            have hpeq : pred = ObjectPred.historic := hcheck' hz
            subst hpeq
            have hf1 := hnotHist { controller := p, sourceId := some (g.boardStaticsCandidates staticHasAnyPlayRule)[i].id } rfl
            simp only [hf1, hnoX, Bool.and_false, Bool.false_and, Bool.false_or] at hpredOrX
            exact Bool.noConfusion hpredOrX
        | _ => exact Bool.noConfusion hr2
      | _ => exact Bool.noConfusion hr2
    · rw [Bool.not_eq_true] at hctrlC
      simp only [hctrlC, Bool.and_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  · rw [Bool.not_eq_true] at hbfC
    simp only [hbfC, Bool.false_and, Bool.false_eq_true, not_false_eq_true]

/-- CR 700.6 / 702.37a / 702.168a / 708.2a (official *Crystal Skull, Isu Spyglass* Gatherer
ruling): A historic card on top of `p`'s library cannot be cast face down via Morph/Disguise
when the only library-top play permissions are restricted to `ObjectPred.historic`. -/
theorem canPlayFaceDownFromOrigin_library_historic_only_false (g : Game) (p : PlayerId)
    (orig : GameObject)
    (hlib : orig.zone = .library p)
    (hlki : orig.isLkiSnapshot = false)
    (hnb : isBestowAura orig = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries (g.morphFaceDownProbe orig)).isEmpty = true)
    (hnoPeerTypes : (g.nonBfPeerAddedNonCreatureTypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true)
    (hnoPeerSups : (g.nonBfPeerAddedSupertypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true)
    (hnoCreatTop : g.controlsCastCreaturesFromTop p = false)
    (hpermsHist :
      ∀ pm ∈ g.libraryTopPlayPermissionsFor p orig,
        pm.isCleanAlt = true → pm.filter? = some ObjectPred.historic)
    (hnoStatic : g.controlsStaticPlayFromZone p (g.morphFaceDownProbe orig) .library = false) :
    g.canPlayFaceDownFromOrigin p orig false = false := by
  have hzoneBf : orig.zone ≠ .battlefield := by rw [hlib]; intro h; cases h
  have hzoneSt : orig.zone ≠ .stack := by rw [hlib]; intro h; cases h
  have hprobeNotHist :
      EvalExpr.evalObjectPred g { controller := p } (.live (g.morphFaceDownProbe orig))
        ObjectPred.historic = false :=
    g.evalObjectPred_morphFaceDownProbe_historic_false { controller := p } orig rfl
      hzoneBf hzoneSt hlki hnb hnoCopy hnoPeer hnoPeerTypes hnoPeerSups
  unfold canPlayFaceDownFromOrigin
  have hlibEq : (orig.zone == .library p) = true := by
    rw [hlib]
    cases p with
    | mk n => exact Nat.beq_refl n
  simp only [hlibEq, ↓reduceIte, Bool.false_or, hnoCreatTop, hnoStatic, Bool.or_false]
  rw [Array.any_eq_false]
  intro i hi
  rw [Bool.not_eq_true]
  cases hclean : (g.libraryTopPlayPermissionsFor p orig)[i].isCleanAlt with
  | false => rfl
  | true =>
    have hf := hpermsHist _ (Array.getElem_mem hi) hclean
    simp [hf, hprobeNotHist]

/-- CR 700.6 / 702.37a / 702.168a / 708.2a: Corollary for `Game.canCastMorphFaceDown` —
whenever `canPlayFaceDownFromOrigin p orig false = false` (in particular under
`canPlayFaceDownFromOrigin_library_historic_only_false`), `canCastMorphFaceDown p orig = false`. -/
theorem canCastMorphFaceDown_library_historic_only_false (g : Game) (p : PlayerId)
    (orig : GameObject)
    (hlib : orig.zone = .library p)
    (hlki : orig.isLkiSnapshot = false)
    (hnb : isBestowAura orig = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries (g.morphFaceDownProbe orig)).isEmpty = true)
    (hnoPeerTypes : (g.nonBfPeerAddedNonCreatureTypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true)
    (hnoPeerSups : (g.nonBfPeerAddedSupertypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true)
    (hnoCreatTop : g.controlsCastCreaturesFromTop p = false)
    (hpermsHist :
      ∀ pm ∈ g.libraryTopPlayPermissionsFor p orig,
        pm.isCleanAlt = true → pm.filter? = some ObjectPred.historic)
    (hnoStatic : g.controlsStaticPlayFromZone p (g.morphFaceDownProbe orig) .library = false) :
    g.canCastMorphFaceDown p orig = false := by
  unfold canCastMorphFaceDown
  have hfd :=
    g.canPlayFaceDownFromOrigin_library_historic_only_false p orig hlib hlki hnb hnoCopy
      hnoPeer hnoPeerTypes hnoPeerSups hnoCreatTop hpermsHist hnoStatic
  simp [hfd]

/-- CR 700.6 / 702.37a / 702.168a / 708.2a (end-to-end *Crystal Skull, Isu Spyglass* Gatherer
ruling): When `p`'s only library-top static play rules and clean play permissions filter by
`ObjectPred.historic` (and `p` does not control a creature-from-top static ability), a historic
card on top of `p`'s library cannot be cast face down via Morph or Disguise. -/
theorem canCastMorphFaceDown_library_crystalSkull_false (g : Game) (p : PlayerId)
    (orig : GameObject)
    (hlib : orig.zone = .library p)
    (hlki : orig.isLkiSnapshot = false)
    (hnb : isBestowAura orig = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries (g.morphFaceDownProbe orig)).isEmpty = true)
    (hnoPeerTypes : (g.nonBfPeerAddedNonCreatureTypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true)
    (hnoPeerSups : (g.nonBfPeerAddedSupertypes (g.morphFaceDownProbe orig) #[.creature]).isEmpty = true)
    (hnoCreatTop : g.controlsCastCreaturesFromTop p = false)
    (hpermsHist :
      ∀ pm ∈ g.libraryTopPlayPermissionsFor p orig,
        pm.isCleanAlt = true → pm.filter? = some ObjectPred.historic)
    (honlyHist :
      ∀ src ∈ g.permanentsOf p, ∀ ab ∈ g.staticAbilities src,
        g.staticAbilityLibraryPlayOnlyHistoric p src ab) :
    g.canCastMorphFaceDown p orig = false :=
  g.canCastMorphFaceDown_library_historic_only_false p orig hlib hlki hnb hnoCopy hnoPeer hnoPeerTypes
    hnoPeerSups hnoCreatTop hpermsHist
    (g.controlsStaticPlayFromZone_library_morphFaceDownProbe_historic_false p orig hlib hlki hnb
      hnoCopy hnoPeer hnoPeerTypes hnoPeerSups honlyHist)

/-! ### 3. Targeting Legality (`Targeting.lean`, CR 115.1 / 115.5 / 700.6) -/

private theorem target_beq_iff (a b : Target) : (a == b) = true ↔ a = b := by
  cases a with
  | player p1 =>
    cases b with
    | player p2 =>
      cases p1 with | mk n1 =>
      cases p2 with | mk n2 =>
      exact ⟨fun h => congrArg (fun k => Target.player ⟨k⟩) (beq_iff_eq.mp h),
        fun h => by cases h; exact Nat.beq_refl n1⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | permanent o1 =>
    cases b with
    | permanent o2 =>
      cases o1 with | mk n1 =>
      cases o2 with | mk n2 =>
      exact ⟨fun h => congrArg (fun k => Target.permanent ⟨k⟩) (beq_iff_eq.mp h),
        fun h => by cases h; exact Nat.beq_refl n1⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | card o1 =>
    cases b with
    | card o2 =>
      cases o1 with | mk n1 =>
      cases o2 with | mk n2 =>
      exact ⟨fun h => congrArg (fun k => Target.card ⟨k⟩) (beq_iff_eq.mp h),
        fun h => by cases h; exact Nat.beq_refl n1⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem mem_pushUniqueTarget (acc : Array Target) (x t : Target) :
    t ∈ pushUniqueTarget acc x ↔ t ∈ acc ∨ t = x := by
  unfold pushUniqueTarget
  by_cases h : acc.contains x = true
  · simp only [h, ↓reduceIte]
    have hx : x ∈ acc := by
      have h1 := Array.any_eq_true.mp h
      rcases h1 with ⟨i, hi, hxy⟩
      have heq := (target_beq_iff x acc[i]).mp hxy
      rw [heq]
      exact Array.getElem_mem hi
    exact ⟨Or.inl, fun h' => h'.elim id (fun heq => heq ▸ hx)⟩
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, Array.mem_push]

private theorem mem_foldl_pushUniqueTarget (xs acc : Array Target) (t : Target) :
    t ∈ xs.foldl pushUniqueTarget acc ↔ t ∈ acc ∨ t ∈ xs := by
  rw [← Array.foldl_toList]
  have hlist : ∀ (l : List Target) (a : Array Target),
      t ∈ l.foldl pushUniqueTarget a ↔ t ∈ a ∨ t ∈ l := by
    intro l
    induction l with
    | nil =>
      intro a
      simp
    | cons x rest ih =>
      intro a
      simp only [List.foldl_cons, ih, mem_pushUniqueTarget, List.mem_cons]
      constructor
      · rintro ((ha | rfl) | hr)
        · exact Or.inl ha
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hr)
      · rintro (ha | rfl | hr)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hr
  simpa using hlist xs.toList acc

/-- CR 115.1 / 700.6: Exact membership characterization of `Game.legalPermanentTargets`
filtered by `ObjectPred.historic`. -/
theorem legalPermanentTargets_historic_mem (g : Game) (caster : PlayerId) (env : EvalEnv)
    (sourceId : Option ObjectId) (t : Target) :
    t ∈ g.legalPermanentTargets caster
        (fun o => EvalExpr.evalObjectPred g env (.live o) ObjectPred.historic) sourceId ↔
      ∃ o ∈ g.battlefield,
        (((EvalExpr.boardState g env).isArtifact o ||
          (EvalExpr.boardState g env).isLegendary o ||
          (EvalExpr.boardState g env).hasSubtype o .saga) = true) ∧
        g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  unfold legalPermanentTargets
  simp only [Array.mem_map, Array.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨o, ⟨hbf, hpred, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_historic] at hpred
    exact ⟨o, hbf, hpred, hcan, rfl⟩
  · rintro ⟨o, hbf, hhist, hcan, rfl⟩
    refine ⟨o, ⟨hbf, ?_, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_historic]
    exact hhist

/-- CR 115.1 / 404 / 700.6: Exact membership characterization of `Game.legalGraveyardCardTargets`
filtered by `ObjectPred.historic` (e.g. `"target historic card in your graveyard"`). -/
theorem legalGraveyardCardTargets_historic_mem (g : Game) (p : PlayerId) (env : EvalEnv)
    (t : Target) :
    t ∈ g.legalGraveyardCardTargets p
        (fun o => EvalExpr.evalObjectPred g env (.live o) ObjectPred.historic) ↔
      ∃ pl, g.findPlayer? p = some pl ∧
        ∃ id ∈ pl.graveyard, ∃ o, g.findObject? id = some o ∧
          isDiscardableCard o = true ∧
          (((EvalExpr.boardState g env).isArtifact o ||
            (EvalExpr.boardState g env).isLegendary o ||
            (EvalExpr.boardState g env).hasSubtype o .saga) = true) ∧
          t = Target.card o.id := by
  unfold legalGraveyardCardTargets
  cases hpl : g.findPlayer? p with
  | none =>
    simp
  | some pl =>
    simp only [Option.map_some, Option.getD_some, Array.mem_filterMap]
    constructor
    · rintro ⟨id, hid, hres⟩
      cases ho : g.findObject? id with
      | none => simp [ho] at hres
      | some o =>
        simp only [ho] at hres
        split at hres
        · rename_i hcond
          have ⟨hdisc, hpred⟩ := Bool.and_eq_true _ _ |>.mp hcond
          rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_historic] at hpred
          cases hres
          exact ⟨pl, rfl, id, hid, o, ho, hdisc, hpred, rfl⟩
        · cases hres
    · rintro ⟨pl', hpl', id, hid, o, ho, hdisc, hhist, rfl⟩
      cases hpl'
      refine ⟨id, hid, ?_⟩
      have hpred : EvalExpr.evalObjectPred g env (.live o) ObjectPred.historic = true := by
        rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_historic]
        exact hhist
      simp [ho, hdisc, hpred]

/-- CR 115.1 / 115.5 / 700.6: Exact membership characterization of `Game.legalStackSpellTargets`
filtered by `ObjectPred.historic` (e.g. `"target historic spell"`). -/
theorem legalStackSpellTargets_historic_mem (g : Game) (env : EvalEnv)
    (excludeId : Option ObjectId) (t : Target) :
    t ∈ g.legalStackSpellTargets
        (fun o => EvalExpr.evalObjectPred g env (.live o) ObjectPred.historic) excludeId ↔
      ∃ e ∈ g.stack, ∃ o, g.findObject? e.objectId = some o ∧
        o.abilityEffect.isNone = true ∧
        o.triggeredAbility.isNone = true ∧
        (some o.id != excludeId.orElse (fun _ => g.proposedSpell.map (·.spellId))) = true ∧
        (((EvalExpr.boardState g env).isArtifact o ||
          (EvalExpr.boardState g env).isLegendary o ||
          (EvalExpr.boardState g env).hasSubtype o .saga) = true) ∧
        t = Target.card o.id := by
  unfold legalStackSpellTargets stackSpells
  simp only [Array.mem_map, Array.mem_filterMap]
  constructor
  · rintro ⟨o, ⟨e, he, hres⟩, rfl⟩
    cases ho : g.findObject? e.objectId with
    | none => simp [ho] at hres
    | some o' =>
      simp only [ho] at hres
      split at hres
      · rename_i hcond
        have hoEq : o' = o := Option.some.inj hres
        subst hoEq
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨hab, htr⟩, ⟨hne, hpred⟩⟩ := hcond
        rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_historic] at hpred
        exact ⟨e, he, o', ho, hab, htr, hne, hpred, rfl⟩
      · cases hres
  · rintro ⟨e, he, o, ho, hab, htr, hne, hhist, rfl⟩
    refine ⟨o, ⟨e, he, ?_⟩, rfl⟩
    have hpred : EvalExpr.evalObjectPred g env (.live o) ObjectPred.historic = true := by
      rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_historic]
      exact hhist
    simp only [ho, hab, htr, hne, hpred, Bool.and_self, ↓reduceIte]

/-- CR 115.1 / 700.6: `legalTargetsForDomainLeaf` for a battlefield historic target domain
enumerates exactly the targetable on-battlefield permanents satisfying CR 700.6. -/
theorem legalTargetsForDomainLeaf_historic_battlefield_mem (g : Game) (caster : PlayerId)
    (sourceId selfStackId : Option ObjectId) (env : EvalEnv) (t : Target) :
    t ∈ g.legalTargetsForDomainLeaf caster
        (.object { zones := #[.battlefield], owner := .any } ObjectPred.historic)
        sourceId selfStackId env ↔
      ∃ o ∈ g.battlefield,
        o.isOnBattlefield = true ∧
        (((EvalExpr.boardState g env).isArtifact o ||
          (EvalExpr.boardState g env).isLegendary o ||
          (EvalExpr.boardState g env).hasSubtype o .saga) = true) ∧
        g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  unfold legalTargetsForDomainLeaf
  dsimp only
  change t ∈ (#[ZoneKind.battlefield].foldl _ #[]) ↔ _
  rw [← Array.foldl_toList]
  change t ∈ ([ZoneKind.battlefield].foldl _ #[]) ↔ _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [mem_foldl_pushUniqueTarget]
  simp only [Array.not_mem_empty, false_or]
  unfold legalPermanentTargets
  simp only [Array.mem_map, Array.mem_filter, Bool.and_eq_true, Bool.and_true]
  constructor
  · rintro ⟨o, ⟨hbf, ⟨hon, hpred⟩, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_historic] at hpred
    exact ⟨o, hbf, hon, hpred, hcan, rfl⟩
  · rintro ⟨o, hbf, hon, hhist, hcan, rfl⟩
    refine ⟨o, ⟨hbf, ⟨hon, ?_⟩, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_historic]
    exact hhist

/-- CR 115.1 / 115.5 / 700.6: `legalTargetsForDomainLeaf` for a stack historic target domain
enumerates exactly the non-self stack objects satisfying CR 700.6. -/
theorem legalTargetsForDomainLeaf_historic_stack_mem (g : Game) (caster : PlayerId)
    (sourceId selfStackId : Option ObjectId) (env : EvalEnv) (t : Target) :
    t ∈ g.legalTargetsForDomainLeaf caster
        (.object { zones := #[.stack], owner := .any } ObjectPred.historic)
        sourceId selfStackId env ↔
      ∃ e ∈ g.stack, ∃ o, g.findObject? e.objectId = some o ∧
        o.zone = .stack ∧
        (some o.id != selfStackId) = true ∧
        (((EvalExpr.boardState g env).isArtifact o ||
          (EvalExpr.boardState g env).isLegendary o ||
          (EvalExpr.boardState g env).hasSubtype o .saga) = true) ∧
        t = Target.card o.id := by
  unfold legalTargetsForDomainLeaf
  dsimp only
  change t ∈ (#[ZoneKind.stack].foldl _ #[]) ↔ _
  rw [← Array.foldl_toList]
  change t ∈ ([ZoneKind.stack].foldl _ #[]) ↔ _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [mem_foldl_pushUniqueTarget]
  simp only [Array.not_mem_empty, false_or, Array.mem_filterMap]
  constructor
  · rintro ⟨e, he, hres⟩
    cases ho : g.findObject? e.objectId with
    | none => simp [ho] at hres
    | some o =>
      simp only [ho] at hres
      split at hres
      · rename_i hcond
        cases hres
        simp only [Bool.and_eq_true, Bool.and_true] at hcond
        obtain ⟨⟨hz, hne⟩, hpred⟩ := hcond
        rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_historic] at hpred
        have hzeq : o.zone = .stack := by
          cases hoz : o.zone with
          | stack => rfl
          | _ => rw [hoz] at hz; exact Bool.noConfusion hz
        exact ⟨e, he, o, ho, hzeq, hne, hpred, rfl⟩
      · cases hres
  · rintro ⟨e, he, o, ho, hzeq, hne, hhist, rfl⟩
    refine ⟨e, he, ?_⟩
    have hpred : EvalExpr.evalObjectPred g env (.live o) ObjectPred.historic = true := by
      rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_historic]
      exact hhist
    have hzBeq : (o.zone == .stack) = true := by rw [hzeq]; rfl
    simp [ho, hzBeq, hne, hpred]

/-- CR 115.1 / 700.6: Top-level `Game.legalTargetsForDomain` for `"target historic permanent"`
enumerates exactly the targetable on-battlefield permanents satisfying CR 700.6 on live state `g`. -/
theorem legalTargetsForDomain_historic_battlefield_mem (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (priorTargetSlots : Array (Array Target))
    (chosenXOverride : Option Nat) (t : Target) :
    t ∈ g.legalTargetsForDomain caster
        (.object { zones := #[.battlefield], owner := .any } ObjectPred.historic)
        sourceId stackSelfId priorTargetSlots chosenXOverride ↔
      ∃ o ∈ g.battlefield,
        o.isOnBattlefield = true ∧
        (g.isArtifact o || g.isLegendary o || g.hasSubtype o .saga) = true ∧
        g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  rw [legalTargetsForDomain.eq_def]
  dsimp only
  rw [legalTargetsForDomainLeaf_historic_battlefield_mem]
  have hlb :
      ∀ (x : Option ObjectId) (cx : Nat),
        (targetingTriggerEnv g caster sourceId x priorTargetSlots cx).lookBackState? = none :=
    fun _ _ => rfl
  simp only [EvalExpr.boardState, hlb, Option.getD_none]

/-! ### 4. Trigger Event Masks & Historic-Spell Trigger Matching (`TriggerMatch/Patterns.lean`) -/

/-- CR 305.1 / 603.2: No zone-change event (including `.playLand`) sets `BatchEventMask.hasCast`. -/
theorem BatchEventMask.addZoneChange_hasCast (m : BatchEventMask) (z : ZoneEvent) :
    (m.addZoneChange z).hasCast = m.hasCast := by
  cases z with
  | created obj _ =>
    unfold BatchEventMask.addZoneChange
    cases h : (obj.zone == .battlefield && !obj.phasedOut) <;> simp [h]
  | moved _ _ _ _ _ _ _ _ _ => rfl
  | ceasedToExist snap =>
    unfold BatchEventMask.addZoneChange
    cases h : (snap.zone == .battlefield && !snap.phasedOut) <;> simp [h]

/-- CR 305.1 / 603.2: `addRuleChange` on any `.zone` event leaves `hasCast` unchanged. -/
theorem BatchEventMask.addRuleChange_zone_hasCast (m : BatchEventMask) (z : ZoneEvent) :
    (m.addRuleChange (.zone z)).hasCast = m.hasCast := by
  unfold BatchEventMask.addRuleChange
  exact m.addZoneChange_hasCast z

private theorem BatchEventMask.addPermanentChange_hasCast (m : BatchEventMask)
    (p : PermanentEvent) : (m.addPermanentChange p).hasCast = m.hasCast := by
  cases p with
  | attached _ _ prev =>
    cases prev <;> rfl
  | _ => rfl

private theorem BatchEventMask.addRuleChange_not_spellCast_hasCast (m : BatchEventMask)
    (r : RulesEvent)
    (hnoCast : ∀ eo p z, r ≠ .cast (.spellCast eo p z)) :
    (m.addRuleChange r).hasCast = m.hasCast := by
  unfold BatchEventMask.addRuleChange
  cases r with
  | zone z => exact m.addZoneChange_hasCast z
  | permanent p => exact m.addPermanentChange_hasCast p
  | combat c => cases c <;> rfl
  | damage d => cases d <;> rfl
  | life l => cases l <;> rfl
  | cast c =>
    cases c with
    | spellCast eo p z => exact absurd rfl (hnoCast eo p z)
    | _ => rfl
  | player pl => cases pl <;> rfl
  | turn t => cases t <;> rfl
  | stackObject so => cases so <;> rfl
  | triggerQueue tq => cases tq <;> rfl
  | continuousEffect _ => rfl
  | delayedTrigger _ => rfl

/-- CR 603.2: Any batch containing no `.spellCast` events produces `hasCast = false`. -/
theorem BatchEventMask.ofBatch_no_spellCast_hasCast_false (batch : Array GameEvent)
    (hasControlLost : Bool)
    (hnoCast : ∀ e ∈ batch, ∀ eo p z, e.change ≠ .rules (.cast (.spellCast eo p z))) :
    (BatchEventMask.ofBatch batch hasControlLost).hasCast = false := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  have haux :
      ∀ (l : List GameEvent) (m : BatchEventMask),
        m.hasCast = false →
        (∀ e ∈ l, ∀ eo p z, e.change ≠ .rules (.cast (.spellCast eo p z))) →
        (l.foldl (fun m e =>
          let m :=
            if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then
              { m with hasCounters := true }
            else m
          match e.change with
          | .engine _ => m
          | .rules r => m.addRuleChange r) m).hasCast = false := by
    intro l
    induction l with
    | nil =>
      intro m hm _
      exact hm
    | cons e rest ih =>
      intro m hm hno
      simp only [List.foldl_cons]
      apply ih
      · have hm' :
            (if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then
              { m with hasCounters := true }
             else m).hasCast = false := by
          split <;> exact hm
        cases hch : e.change with
        | engine _ => exact hm'
        | rules r =>
          rw [BatchEventMask.addRuleChange_not_spellCast_hasCast _ r]
          · exact hm'
          · intro eo p z hr
            exact hno e (List.mem_cons_self ..) eo p z (by rw [hch, hr])
      · intro e' he'
        exact hno e' (List.mem_cons_of_mem _ he')
  exact haux batch.toList { hasControlLost := hasControlLost } rfl (fun e he =>
    hnoCast e (Array.mem_def.mpr he))

/-- CR 305.1 / 603.2 / 700.6: A singleton `.playLand` batch (even for a legendary artifact
land) has `hasCast = false`. -/
theorem BatchEventMask.ofBatch_singleton_playLand_hasCast_false (e : GameEvent)
    (before after : EventObject) (fromZ : Zone) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (hplay : e.change = .rules (.zone (.moved before after fromZ .battlefield .playLand
      actor entersWith libPos meldSec)))
    (hasControlLost : Bool) :
    (BatchEventMask.ofBatch #[e] hasControlLost).hasCast = false := by
  apply BatchEventMask.ofBatch_no_spellCast_hasCast_false
  intro e' he' eo p z hcast
  have heq : e' = e := by simpa using he'
  rw [heq, hplay] at hcast
  cases hcast

/-- CR 305.1 / 603.2 / 700.6 (official Gatherer ruling): A `"Whenever you cast a historic spell"`
trigger pattern cannot match the `BatchEventMask` of a `.playLand` event (even for a legendary
artifact land). -/
theorem patternCouldMatchMask_castHistoricSpell_playLand_false (e : GameEvent)
    (before after : EventObject) (fromZ : Zone) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (hplay : e.change = .rules (.zone (.moved before after fromZ .battlefield .playLand
      actor entersWith libPos meldSec)))
    (hasControlLost : Bool)
    (caster : PlayerFilter)
    (fromZ? : Option ZoneKind) (manaSpent? : Option ManaSpentPred)
    (mustBePrepared : Bool) (nthOfFilter? : Option Nat)
    (targets? : Option RecipientFilter) (manaSymbolColor? : Option Color)
    (duringTurnOf? : Option PlayerFilter) (hasXInManaCost : Bool)
    (notFromZ? : Option ZoneKind) (onlySingleTarget requireTargets : Bool)
    (notOwnedByCaster otherThanFirst : Bool) :
    patternCouldMatchMask (BatchEventMask.ofBatch #[e] hasControlLost)
      (.castSpell caster ObjectPred.historic fromZ? manaSpent? mustBePrepared nthOfFilter?
        targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
        requireTargets notOwnedByCaster otherThanFirst) = false := by
  unfold patternCouldMatchMask
  exact BatchEventMask.ofBatch_singleton_playLand_hasCast_false e before after fromZ
    actor entersWith libPos meldSec hplay hasControlLost

/-- CR 603.2 / 700.6: `matchCastAndTargetPattern` on `.castSpell caster ObjectPred.historic ...`
returns `#[]` on any batch containing no `.spellCast` events. -/
theorem matchCastAndTargetPattern_castHistoricSpell_no_spellCast_empty (pre : GameSnapshot)
    (post : Game) (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (caster : PlayerFilter)
    (fromZ? : Option ZoneKind) (manaSpent? : Option ManaSpentPred)
    (mustBePrepared : Bool) (nthOfFilter? : Option Nat)
    (targets? : Option RecipientFilter) (manaSymbolColor? : Option Color)
    (duringTurnOf? : Option PlayerFilter) (hasXInManaCost : Bool)
    (notFromZ? : Option ZoneKind) (onlySingleTarget requireTargets : Bool)
    (notOwnedByCaster otherThanFirst : Bool)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool)
    (hnoCast : ∀ e ∈ batch, ∀ eo p z, e.change ≠ .rules (.cast (.spellCast eo p z))) :
    matchCastAndTargetPattern pre post batch src srcCtrl
      (.castSpell caster ObjectPred.historic fromZ? manaSpent? mustBePrepared nthOfFilter?
        targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
        requireTargets notOwnedByCaster otherThanFirst)
      limit matchCtx? preferSpellCause = #[] := by
  unfold matchCastAndTargetPattern
  have hforIn'_list_const :
      ∀ {α : Type} (l : List Nat) (init : α)
        (f : (a : Nat) → a ∈ l → α → Id (ForInStep α)),
        (∀ a ha, f a ha init = pure (ForInStep.yield init)) →
        Id.run (forIn' l init f) = init := by
    intro α l
    induction l with
    | nil => intro init f _; rfl
    | cons x rest ih =>
      intro init f hstep
      simp only [Id.run, List.forIn'_cons, hstep x (List.mem_cons_self ..), bind, pure]
      exact ih init (fun a ha => f a (List.mem_cons_of_mem _ ha))
        (fun a ha => hstep a (List.mem_cons_of_mem _ ha))
  have hcongr :
      ∀ (f : Nat → Array TriggerMatchPayload → Id (ForInStep (Array TriggerMatchPayload))),
        (∀ eIdx, f eIdx #[] = pure (ForInStep.yield #[])) →
        Id.run (forIn' [:batch.size] #[] (fun a _ acc => f a acc)) = #[] := by
    intro f hf
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    exact hforIn'_list_const _ #[] _ (fun a _ => hf a)
  change Id.run (forIn' [:batch.size] #[] (fun a _ acc => _)) = #[]
  apply hcongr
  intro eIdx
  dsimp only
  cases hget : batch[eIdx]? with
  | none => rfl
  | some e =>
    dsimp only
    cases hch : e.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | cast c =>
        cases c with
        | spellCast eo p z =>
          exact absurd hch (hnoCast e (Array.mem_of_getElem? hget) eo p z)
        | _ => rfl
      | _ => rfl

/-- CR 305.1 / 603.2 / 700.6 (official Gatherer ruling): Playing a land—even a legendary
artifact land—never triggers `"Whenever you cast a historic spell"`. -/
theorem matchCastAndTargetPattern_castHistoricSpell_playLand_empty (pre : GameSnapshot)
    (post : Game) (e : GameEvent)
    (before after : EventObject) (fromZ : Zone) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (hplay : e.change = .rules (.zone (.moved before after fromZ .battlefield .playLand
      actor entersWith libPos meldSec)))
    (src : GameObject) (srcCtrl : PlayerId) (caster : PlayerFilter)
    (fromZ? : Option ZoneKind) (manaSpent? : Option ManaSpentPred)
    (mustBePrepared : Bool) (nthOfFilter? : Option Nat)
    (targets? : Option RecipientFilter) (manaSymbolColor? : Option Color)
    (duringTurnOf? : Option PlayerFilter) (hasXInManaCost : Bool)
    (notFromZ? : Option ZoneKind) (onlySingleTarget requireTargets : Bool)
    (notOwnedByCaster otherThanFirst : Bool)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool) :
    matchCastAndTargetPattern pre post #[e] src srcCtrl
      (.castSpell caster ObjectPred.historic fromZ? manaSpent? mustBePrepared nthOfFilter?
        targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
        requireTargets notOwnedByCaster otherThanFirst)
      limit matchCtx? preferSpellCause = #[] := by
  apply matchCastAndTargetPattern_castHistoricSpell_no_spellCast_empty
  intro e' he' eo p z hcast
  have heq : e' = e := by simpa using he'
  rw [heq, hplay] at hcast
  cases hcast

/-- CR 603.2 / 700.6: Casting a non-historic spell (neither an artifact, nor legendary, nor
a Saga) never produces a trigger match for `.castSpell caster ObjectPred.historic ...`. -/
theorem matchCastAndTargetPattern_castHistoricSpell_singleton_nonHistoric_empty
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (spellSnap : EventObject) (casterP : PlayerId) (evFrom : Zone)
    (hcast : e.change = .rules (.cast (.spellCast spellSnap casterP evFrom)))
    (src : GameObject) (srcCtrl : PlayerId) (caster : PlayerFilter)
    (fromZ? : Option ZoneKind) (manaSpent? : Option ManaSpentPred)
    (mustBePrepared : Bool) (nthOfFilter? : Option Nat)
    (targets? : Option RecipientFilter) (manaSymbolColor? : Option Color)
    (duringTurnOf? : Option PlayerFilter) (hasXInManaCost : Bool)
    (notFromZ? : Option ZoneKind) (onlySingleTarget requireTargets : Bool)
    (notOwnedByCaster otherThanFirst : Bool)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool)
    (hnoArt : post.isArtifact (findTriggerEventObj post spellSnap) = false)
    (hnoLeg : post.isLegendary (findTriggerEventObj post spellSnap) = false)
    (hnoSaga : post.hasSubtype (findTriggerEventObj post spellSnap) .saga = false) :
    matchCastAndTargetPattern pre post #[e] src srcCtrl
      (.castSpell caster ObjectPred.historic fromZ? manaSpent? mustBePrepared nthOfFilter?
        targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
        requireTargets notOwnedByCaster otherThanFirst)
      limit matchCtx? preferSpellCause = #[] := by
  have htrig :
      post.evalTriggerPred src srcCtrl (findTriggerEventObj post spellSnap)
        ObjectPred.historic none matchCtx? = false := by
    rw [Game.evalTriggerPred_historic post src srcCtrl _ none matchCtx?, hnoArt, hnoLeg, hnoSaga]
    rfl
  unfold ObjectPred.historic at htrig
  unfold matchCastAndTargetPattern
  simp [hcast, htrig, ObjectPred.historic]

/-- CR 603.2 / 700.6: Soundness converse — any trigger match produced by
`matchCastAndTargetPattern` on a singleton batch for `.castSpell caster ObjectPred.historic ...`
must come from a `.spellCast` event whose evaluated spell satisfies CR 700.6
(`isArtifact || isLegendary || hasSubtype .saga`). -/
theorem matchCastAndTargetPattern_castHistoricSpell_singleton_hit_implies_historic
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (caster : PlayerFilter)
    (fromZ? : Option ZoneKind) (manaSpent? : Option ManaSpentPred)
    (mustBePrepared : Bool) (nthOfFilter? : Option Nat)
    (targets? : Option RecipientFilter) (manaSymbolColor? : Option Color)
    (duringTurnOf? : Option PlayerFilter) (hasXInManaCost : Bool)
    (notFromZ? : Option ZoneKind) (onlySingleTarget requireTargets : Bool)
    (notOwnedByCaster otherThanFirst : Bool)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool)
    (hne :
      matchCastAndTargetPattern pre post #[e] src srcCtrl
        (.castSpell caster ObjectPred.historic fromZ? manaSpent? mustBePrepared nthOfFilter?
          targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
          requireTargets notOwnedByCaster otherThanFirst)
        limit matchCtx? preferSpellCause ≠ #[]) :
    ∃ spellSnap casterP evFrom,
      e.change = .rules (.cast (.spellCast spellSnap casterP evFrom)) ∧
      (post.isArtifact (findTriggerEventObj post spellSnap) ||
        post.isLegendary (findTriggerEventObj post spellSnap) ||
        post.hasSubtype (findTriggerEventObj post spellSnap) .saga) = true := by
  cases hch : e.change with
  | engine _ =>
    exfalso
    apply hne
    apply matchCastAndTargetPattern_castHistoricSpell_no_spellCast_empty
    intro e' he' eo p z hc
    have heq : e' = e := by simpa using he'
    rw [heq, hch] at hc; cases hc
  | rules r =>
    cases r with
    | cast c =>
      cases c with
      | spellCast spellSnap casterP evFrom =>
        refine ⟨spellSnap, casterP, evFrom, rfl, ?_⟩
        cases hres :
            (post.isArtifact (findTriggerEventObj post spellSnap) ||
              post.isLegendary (findTriggerEventObj post spellSnap) ||
              post.hasSubtype (findTriggerEventObj post spellSnap) .saga) with
        | true => rfl
        | false =>
          have hA : post.isArtifact (findTriggerEventObj post spellSnap) = false := by
            cases h1 : post.isArtifact (findTriggerEventObj post spellSnap)
            · rfl
            · simp [h1] at hres
          have hL : post.isLegendary (findTriggerEventObj post spellSnap) = false := by
            cases h1 : post.isLegendary (findTriggerEventObj post spellSnap)
            · rfl
            · simp [h1] at hres
          have hS : post.hasSubtype (findTriggerEventObj post spellSnap) .saga = false := by
            cases h1 : post.hasSubtype (findTriggerEventObj post spellSnap) .saga
            · rfl
            · simp [h1] at hres
          exact absurd (matchCastAndTargetPattern_castHistoricSpell_singleton_nonHistoric_empty
            pre post e spellSnap casterP evFrom hch src srcCtrl caster fromZ? manaSpent?
            mustBePrepared nthOfFilter? targets? manaSymbolColor? duringTurnOf? hasXInManaCost
            notFromZ? onlySingleTarget requireTargets notOwnedByCaster otherThanFirst limit
            matchCtx? preferSpellCause hA hL hS) hne
      | _ =>
        exfalso
        apply hne
        apply matchCastAndTargetPattern_castHistoricSpell_no_spellCast_empty
        intro e' he' eo p z hc
        have heq : e' = e := by simpa using he'
        rw [heq, hch] at hc; cases hc
    | _ =>
      exfalso
      apply hne
      apply matchCastAndTargetPattern_castHistoricSpell_no_spellCast_empty
      intro e' he' eo p z hc
      have heq : e' = e := by simpa using he'
      rw [heq, hch] at hc; cases hc

/-- CR 603.2 / 707.10 / 700.6: Copying a non-historic spell never matches
`.copySpell copier ObjectPred.historic`. -/
theorem matchCastAndTargetPattern_copyHistoricSpell_singleton_nonHistoric_empty
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (origId : ObjectId) (copySnap : EventObject) (ctrl : PlayerId)
    (hcopy : e.change = .rules (.stackObject (.copied origId copySnap ctrl)))
    (src : GameObject) (srcCtrl : PlayerId) (copier : PlayerFilter)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool)
    (hnoArt : post.isArtifact (findTriggerEventObj post copySnap) = false)
    (hnoLeg : post.isLegendary (findTriggerEventObj post copySnap) = false)
    (hnoSaga : post.hasSubtype (findTriggerEventObj post copySnap) .saga = false) :
    matchCastAndTargetPattern pre post #[e] src srcCtrl
      (.copySpell copier ObjectPred.historic) limit matchCtx? preferSpellCause = #[] := by
  have htrig :
      post.evalTriggerPred src srcCtrl (findTriggerEventObj post copySnap)
        ObjectPred.historic none matchCtx? = false := by
    rw [Game.evalTriggerPred_historic post src srcCtrl _ none matchCtx?, hnoArt, hnoLeg, hnoSaga]
    rfl
  unfold matchCastAndTargetPattern
  simp [hcopy, htrig]

/-- CR 603.2 / 707.10 / 700.6: Soundness converse — any trigger match produced by
`matchCastAndTargetPattern` on a singleton batch for `.copySpell copier ObjectPred.historic`
must come from a `.copied` event whose evaluated copy satisfies CR 700.6. -/
theorem matchCastAndTargetPattern_copyHistoricSpell_singleton_hit_implies_historic
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (copier : PlayerFilter)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool)
    (hne :
      matchCastAndTargetPattern pre post #[e] src srcCtrl
        (.copySpell copier ObjectPred.historic) limit matchCtx? preferSpellCause ≠ #[]) :
    ∃ origId copySnap ctrl,
      e.change = .rules (.stackObject (.copied origId copySnap ctrl)) ∧
      (post.isArtifact (findTriggerEventObj post copySnap) ||
        post.isLegendary (findTriggerEventObj post copySnap) ||
        post.hasSubtype (findTriggerEventObj post copySnap) .saga) = true := by
  cases hch : e.change with
  | engine _ =>
    exfalso; apply hne; unfold matchCastAndTargetPattern; simp [hch]
  | rules r =>
    cases r with
    | stackObject so =>
      cases so with
      | copied origId copySnap ctrl =>
        refine ⟨origId, copySnap, ctrl, rfl, ?_⟩
        cases hres :
            (post.isArtifact (findTriggerEventObj post copySnap) ||
              post.isLegendary (findTriggerEventObj post copySnap) ||
              post.hasSubtype (findTriggerEventObj post copySnap) .saga) with
        | true => rfl
        | false =>
          have hA : post.isArtifact (findTriggerEventObj post copySnap) = false := by
            cases h1 : post.isArtifact (findTriggerEventObj post copySnap)
            · rfl
            · simp [h1] at hres
          have hL : post.isLegendary (findTriggerEventObj post copySnap) = false := by
            cases h1 : post.isLegendary (findTriggerEventObj post copySnap)
            · rfl
            · simp [h1] at hres
          have hS : post.hasSubtype (findTriggerEventObj post copySnap) .saga = false := by
            cases h1 : post.hasSubtype (findTriggerEventObj post copySnap) .saga
            · rfl
            · simp [h1] at hres
          exact absurd (matchCastAndTargetPattern_copyHistoricSpell_singleton_nonHistoric_empty
            pre post e origId copySnap ctrl hch src srcCtrl copier limit matchCtx?
            preferSpellCause hA hL hS) hne
      | _ =>
        exfalso; apply hne; unfold matchCastAndTargetPattern; simp [hch]
    | _ =>
      exfalso; apply hne; unfold matchCastAndTargetPattern; simp [hch]

end Game
end Mtg.Engine
