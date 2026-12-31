import Mtg.Engine.Proofs.RulesOutlawCore
import Mtg.Engine.Game.Interpreter.Common
import Mtg.Engine.Game.Timing
import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.ManaAbilities.Defs
import Mtg.Engine.Game.Targeting
import Mtg.Engine.Game.TriggerMatch.Patterns
import Mtg.Engine.Game.Actions
import Mtg.Engine.Game.Choices

/-!
# CR 700.12 Outlaw Cast-Filter, Face-Down, Mana, Choice, Targeting & Trigger Proofs
(`Mtg.Engine.Proofs.RulesOutlaw`)

Non-precompiled `Mtg.Engine.Game`-tier Tier-B formal proof suite (re-exporting
`Mtg.Engine.Proofs.RulesOutlawCore`) covering **CR 700.12** and **CR 700.12a**
across runtime casting, face-down Morph/Disguise probes, outlaw mana spending
restrictions, creature-type choice rejection, targeting legality, and trigger
matching:

> **CR 700.12.** The term outlaw refers to an object that has the Assassin,
> Mercenary, Pirate, Rogue, and/or Warlock creature types.
> **CR 700.12a** Some cards refer to outlaws that a player controls. Only outlaw
> permanents are considered for these effects unless otherwise specified.

1. **Cast/Play Filter Relaxation (`Interpreter/Common.lean`, CR 700.12 / 601.2 / 305.1)**:
   - `Game.relaxSpellKindForCastFilterTransform_outlaw`,
     `Game.relaxSpellKindForCastFilterTransform_not_outlaw`,
     `Game.relaxSpellKindForCastFilterTransform_outlaw_spell`,
     `Game.evalCastFilter_outlaw`, `Game.evalCastFilter_not_outlaw`,
     `Game.evalCastFilter_outlaw_spell`, `Game.evalCastFilter_outlaw_spell_land_false`.

2. **Face-Down Morph/Disguise Probes & Outlaw-Only Library Permissions (`Timing.lean`,
   `Casting.lean`, CR 700.12 / 702.37a / 702.168a / 708.2a)**:
   - `Game.morphCharacteristicFace_not_outlaw`, `Game.morphSpellFace_not_outlaw`,
     `Game.baseCard_morphFaceDownProbe_nonBattlefield_outlaw`,
     `Game.evalLayer4NonBattlefield_morphFaceDownProbe_not_outlaw`,
     `Game.morphFaceDownProbe_nonBattlefield_not_outlaw`,
     `Game.evalObjectPred_morphFaceDownProbe_outlaw_false`,
     `Game.staticAbilityLibraryPlayOnlyOutlaw`,
     `Game.controlsStaticPlayFromZone_library_morphFaceDownProbe_outlaw_false`,
     `Game.canPlayFaceDownFromOrigin_library_outlaw_only_false`,
     `Game.canCastMorphFaceDown_library_outlaw_only_false`.

3. **Outlaw Mana Spending Restrictions (`ManaAbilities/Defs.lean`, CR 106.6 / 700.12,
   e.g. *Discreet Retreat*)**:
   - `Game.proposedManaSpend_spell_fields`,
     `Game.proposedManaSpend_activatedAbility_fields`,
     `Game.restrictionAllowsProposed_onlyForSpells_isOutlaw`,
     `Game.restrictionAllowsProposed_discreetRetreat_spell`,
     `Game.restrictionAllowsProposed_discreetRetreat_ability`,
     `Game.restrictionAllowsProposed_onlyForSpells_isOutlaw_faceDown_clean_false`.

4. **Non-Creature-Type Runtime Choice Exclusion (`Actions.lean`, `Choices.lean`,
   OTJ Gatherer Ruling 10658 / CR 700.12)**:
   - `Game.applyActionFor_asEntersChooseCreatureType_outlaw_error`,
     `Game.applyActionFor_asEntersChooseCreatureType_outlaw_lower_error`,
     `Game.chooseCreatureTypeFor_not_named_outlaw`.

5. **Targeting Legality (`Targeting.lean`, CR 115.1 / 115.5 / 700.12 / 700.12a)**:
   - `Game.legalPermanentTargets_outlaw_mem`,
     `Game.legalPermanentTargets_nonOutlaw_creature_mem` (*Shoot the Sheriff*),
     `Game.legalGraveyardCardTargets_outlaw_mem` (*Charred Graverobber*),
     `Game.legalGraveyardCardTargets_outlaw_creature_mem` (*Back in Town*),
     `Game.legalStackSpellTargets_outlaw_mem`,
     `Game.legalTargetsForDomainLeaf_outlaw_battlefield_mem`,
     `Game.legalTargetsForDomainLeaf_nonOutlaw_creature_battlefield_mem`,
     `Game.legalTargetsForDomainLeaf_outlaw_stack_mem`,
     `Game.legalTargetsForDomain_outlaw_battlefield_mem`,
     `Game.legalTargetsForDomain_nonOutlaw_creature_battlefield_mem`.

6. **Trigger Event Masks & Outlaw Trigger Matching (`TriggerMatch/Patterns.lean`,
   CR 603.2 / 603.10a / 305.1 / 700.12 / OTJ Rulings 10533 & 10726)**:
   - Cast-outlaw-spell triggers (*Double Down*, *Discreet Retreat*):
     `Game.patternCouldMatchMask_castOutlawSpell_playLand_false`,
     `Game.matchCastAndTargetPattern_castOutlawSpell_no_spellCast_empty`,
     `Game.matchCastAndTargetPattern_castOutlawSpell_playLand_empty`,
     `Game.matchCastAndTargetPattern_castOutlawSpell_putOntoBf_empty` (OTJ Ruling 10533),
     `Game.matchCastAndTargetPattern_castOutlawSpell_singleton_nonOutlaw_empty`,
     `Game.matchCastAndTargetPattern_castOutlawSpell_singleton_hit_implies_outlaw`.
   - Copy-outlaw-spell triggers:
     `Game.matchCastAndTargetPattern_copyOutlawSpell_singleton_nonOutlaw_empty`,
     `Game.matchCastAndTargetPattern_copyOutlawSpell_singleton_hit_implies_outlaw`.
   - Enters-battlefield outlaw triggers (*Vial Smasher, Gleeful Grenadier*) &
     Dies outlaw triggers (*Rakish Crew*, CR 603.10a / OTJ Ruling 10726):
     `Game.matchZoneAndResourcePattern_entersOutlaw_singleton_nonOutlaw_empty`,
     `Game.matchZoneAndResourcePattern_entersOutlaw_singleton_hit_implies_outlaw`,
     `Game.matchZoneAndResourcePattern_diesOutlaw_singleton_nonOutlaw_empty`,
     `Game.matchZoneAndResourcePattern_diesOutlaw_singleton_hit_implies_pre_outlaw`.
-/

namespace Mtg.Engine
namespace Game

/-! ### 1. Cast/Play Filter Relaxation (`Interpreter/Common.lean`, CR 700.12 / 601.2 / 305.1) -/

/-- CR 700.12: `relaxSpellKindForCastFilterTransform` leaves `ObjectPred.outlaw` unchanged. -/
theorem relaxSpellKindForCastFilterTransform_outlaw :
    relaxSpellKindForCastFilterTransform.mapObjectPred ObjectPred.outlaw = ObjectPred.outlaw := by
  unfold ObjectPred.outlaw
  rw [ExprTransform.mapObjectPred.eq_def]
  rfl

/-- CR 700.12: `relaxSpellKindForCastFilterTransform` leaves `.not ObjectPred.outlaw` unchanged. -/
theorem relaxSpellKindForCastFilterTransform_not_outlaw :
    relaxSpellKindForCastFilterTransform.mapObjectPred (.not ObjectPred.outlaw) =
      .not ObjectPred.outlaw := by
  rw [ExprTransform.mapObjectPred.eq_def]
  dsimp only
  rw [relaxSpellKindForCastFilterTransform_outlaw]
  rfl

/-- CR 700.12 / CR 601.2: `relaxSpellKindForCastFilterTransform` preserves `ObjectPred.outlaw`
while relaxing `.isKind .spell` to `.not (.hasType .land)`. -/
theorem relaxSpellKindForCastFilterTransform_outlaw_spell :
    relaxSpellKindForCastFilterTransform.mapObjectPred
        (.all #[ObjectPred.outlaw, .isKind .spell]) =
      .all #[ObjectPred.outlaw, .not (.hasType .land)] := by
  rw [ExprTransform.mapObjectPred.eq_def]
  have hsp :
      relaxSpellKindForCastFilterTransform.mapObjectPred (.isKind .spell) =
        .not (.hasType .land) := by
    rw [ExprTransform.mapObjectPred.eq_def]; rfl
  have hmap :
      (#[ObjectPred.outlaw, ObjectPred.isKind .spell].attach.map
        fun ⟨p, _⟩ => relaxSpellKindForCastFilterTransform.mapObjectPred p) =
      #[ObjectPred.outlaw, .not (.hasType .land)] := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_map, Array.getElem_attach]
      have hi2' : i < 2 := hi2
      match i with
      | 0 => exact relaxSpellKindForCastFilterTransform_outlaw
      | 1 => exact hsp
  dsimp only
  rw [hmap]
  rfl

/-- CR 700.12: `Game.evalCastFilter` on `ObjectPred.outlaw` evaluates the exact CR 700.12
five-subtype check. -/
theorem evalCastFilter_outlaw (g : Game) (env : EvalEnv) (o : GameObject) :
    g.evalCastFilter env o ObjectPred.outlaw =
      ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype := by
  unfold evalCastFilter
  rw [relaxSpellKindForCastFilterTransform_outlaw]
  exact EvalExpr.evalObjectPredWith_live_outlaw EvalExpr.fullOps g env o {}

/-- CR 700.12: `Game.evalCastFilter` on `.not ObjectPred.outlaw`. -/
theorem evalCastFilter_not_outlaw (g : Game) (env : EvalEnv) (o : GameObject) :
    g.evalCastFilter env o (.not ObjectPred.outlaw) =
      !(((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype) := by
  unfold evalCastFilter
  rw [relaxSpellKindForCastFilterTransform_not_outlaw]
  exact EvalExpr.evalObjectPredWith_live_not_outlaw EvalExpr.fullOps g env o {}

/-- CR 700.12 / CR 305.1 / CR 601.2: `Game.evalCastFilter` on `"outlaw spell"` matches iff `o`
is an outlaw and is not a land card. -/
theorem evalCastFilter_outlaw_spell (g : Game) (env : EvalEnv) (o : GameObject) :
    g.evalCastFilter env o (.all #[ObjectPred.outlaw, .isKind .spell]) =
      (((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype &&
        !(EvalExpr.boardState g env).isLand o) := by
  unfold evalCastFilter
  rw [relaxSpellKindForCastFilterTransform_outlaw_spell]
  unfold EvalExpr.evalObjectPred EvalExpr.evalObjectPredWith
  have hfuel : EvalExpr.defaultEvalFuel = (EvalExpr.defaultEvalFuel - 3) + 3 := rfl
  rw [hfuel, EvalExpr.evalObjectPredFuel.eq_def]
  change (#[ObjectPred.outlaw, .not (.hasType .land)] : Array ObjectPred).all
      (fun q => EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) q {}
        ((EvalExpr.defaultEvalFuel - 3) + 2)) = _
  rw [← Array.all_toList]
  change ([ObjectPred.outlaw, .not (.hasType .land)] : List ObjectPred).all
      (fun q => EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) q {}
        ((EvalExpr.defaultEvalFuel - 3) + 2)) = _
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [EvalExpr.evalObjectPredFuel_outlaw]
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

/-- CR 305.1 / CR 700.12: A land card (even a creature land with Changeling or an outlaw subtype)
never matches an outlaw-spell cast filter. -/
theorem evalCastFilter_outlaw_spell_land_false (g : Game) (env : EvalEnv) (o : GameObject)
    (hland : (EvalExpr.boardState g env).isLand o = true) :
    g.evalCastFilter env o (.all #[ObjectPred.outlaw, .isKind .spell]) = false := by
  rw [evalCastFilter_outlaw_spell, hland]
  simp

/-! ### 2. Face-Down Morph/Disguise Probes & Outlaw-Only Library Permissions
(`Timing.lean`, `Casting.lean`, CR 700.12 / 702.37a / 702.168a / 708.2a) -/

private def forInStepVal {α : Type} : ForInStep α → α
  | .yield a => a
  | .done a => a

private theorem forIn_list_preserves_all {α β : Type} (xs : List α) (init : Array β)
    (P : β → Prop) (f : α → Array β → Id (ForInStep (Array β)))
    (hinit : ∀ b ∈ init, P b)
    (hstep : ∀ x ∈ xs, ∀ acc, (∀ b ∈ acc, P b) → ∀ b ∈ forInStepVal (f x acc), P b) :
    ∀ b ∈ (forIn (m := Id) xs init f).run, P b := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.forIn_cons, bind, pure, Id.run]
    have hfx := hstep x List.mem_cons_self init hinit
    cases hf : f x init with
    | done acc' =>
      simp only [hf, forInStepVal] at hfx ⊢
      exact hfx
    | yield acc' =>
      simp only [hf, forInStepVal] at hfx ⊢
      exact ih acc' hfx (fun y hy => hstep y (List.mem_cons_of_mem x hy))

private theorem nonBfPeerAddedLandSubtypes_all_land (g : Game) (o : GameObject) :
    ∀ s ∈ g.nonBfPeerAddedLandSubtypes o, s.kind = .land := by
  unfold nonBfPeerAddedLandSubtypes
  dsimp only [Id.run]
  split
  · intro _ h; simp [pure] at h
  · rw [← Array.forIn_toList]
    refine forIn_list_preserves_all g.battlefield.toList #[] (fun (s : CardSubtype) => s.kind = .land) _
      (by intro _ h; simp at h) (fun src _ acc hacc => ?_)
    split
    · split
      · simp only [bind, pure, forInStepVal]
        rw [← Array.forIn_toList]
        refine forIn_list_preserves_all _ acc (fun (s : CardSubtype) => s.kind = .land) _ hacc
          (fun ab _ acc1 hacc1 => ?_)
        cases ab with
        | continuous cond? sc mod =>
          cases cond? with
          | some _ => exact hacc1
          | none =>
            dsimp only
            split
            · simp only [forInStepVal]
              rw [← Array.forIn_toList]
              refine forIn_list_preserves_all _ acc1 (fun (s : CardSubtype) => s.kind = .land) _ hacc1
                (fun m _ acc2 hacc2 => ?_)
              cases m with
              | modifyTypes tm =>
                dsimp only
                split
                · rename_i hcond
                  simp only [Bool.and_eq_true] at hcond
                  have hallLand : ∀ st ∈ tm.subtypes, st.kind = .land := by
                    intro st hst
                    have := Array.all_eq_true.mp hcond.2
                    rcases Array.mem_iff_getElem.mp hst with ⟨k, hk, rfl⟩
                    have hbeq := this k hk
                    cases hk' : tm.subtypes[k].kind <;> rw [hk'] at hbeq <;>
                      first | rfl | exact Bool.noConfusion hbeq
                  simp only [forInStepVal]
                  rw [← Array.forIn_toList]
                  refine forIn_list_preserves_all tm.subtypes.toList acc2
                    (fun (s : CardSubtype) => s.kind = .land) _ hacc2
                    (fun st hst acc3 hacc3 => ?_)
                  split
                  · intro b hb
                    rcases Array.mem_push.mp hb with h1 | hEq
                    · exact hacc3 b h1
                    · rw [hEq]; exact hallLand st (Array.mem_toList_iff.mp hst)
                  · exact hacc3
                · exact hacc2
              | _ => exact hacc2
            · exact hacc1
        | _ => exact hacc1
      · exact hacc
    · exact hacc

private theorem pushDedup_preserves_no_outlaw (acc elems : Array CardSubtype)
    (hacc : ∀ s ∈ acc, s.isOutlawSubtype = false)
    (helems : ∀ s ∈ elems, s.isOutlawSubtype = false) :
    ∀ s ∈ elems.foldl (fun a x => if a.contains x then a else a.push x) acc,
      s.isOutlawSubtype = false := by
  rw [← Array.foldl_toList]
  have hlist : ∀ (xs : List CardSubtype) (a : Array CardSubtype),
      (∀ s ∈ a, s.isOutlawSubtype = false) →
      (∀ s ∈ xs, s.isOutlawSubtype = false) →
      ∀ s ∈ xs.foldl (fun a x => if a.contains x then a else a.push x) a,
        s.isOutlawSubtype = false := by
    intro xs
    induction xs with
    | nil => intro a ha _; exact ha
    | cons x rest ih =>
      intro a ha hxs
      simp only [List.foldl_cons]
      apply ih _ _ (fun y hy => hxs y (List.mem_cons_of_mem x hy))
      split
      · exact ha
      · intro b hb
        rcases Array.mem_push.mp hb with hb1 | hEq
        · exact ha b hb1
        · rw [hEq]; exact hxs x List.mem_cons_self
  exact hlist elems.toList acc hacc (fun s hs => helems s (Array.mem_toList_iff.mp hs))

private theorem nonBfPeerAddedLandSubtypes_no_outlaw (g : Game) (o : GameObject) :
    ∀ s ∈ g.nonBfPeerAddedLandSubtypes o, s.isOutlawSubtype = false := by
  intro s hs
  have hland := g.nonBfPeerAddedLandSubtypes_all_land o s hs
  cases hout : s.isOutlawSubtype with
  | false => rfl
  | true =>
    rcases (CardSubtype.isOutlawSubtype_iff s).mp hout with rfl | rfl | rfl | rfl | rfl
    · rw [CardSubtype.assassin_kind] at hland; cases hland
    · rw [CardSubtype.mercenary_kind] at hland; cases hland
    · rw [CardSubtype.pirate_kind] at hland; cases hland
    · rw [CardSubtype.rogue_kind] at hland; cases hland
    · rw [CardSubtype.warlock_kind] at hland; cases hland

private theorem evalLayer4NonBattlefieldWithPeers_no_outlaw_of_clean (g : Game) (o : GameObject)
    (hbase : (g.evalLayer4NonBattlefield o).subtypes = #[])
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries o).isEmpty = true)
    (hnoStackType : (o.zone == .stack && g.layerSummary.hasType) = false) :
    (g.evalLayer4NonBattlefieldWithPeers o).subtypes.any CardSubtype.isOutlawSubtype = false := by
  unfold evalLayer4NonBattlefieldWithPeers
  dsimp only
  simp only [hnoStackType, Bool.false_eq_true, ↓reduceIte]
  have hsubs1 :
      g.applyNonBfPeerCreatureSubtypeMods o ((g.evalLayer4NonBattlefield o).types.contains .creature)
          (g.evalLayer4NonBattlefield o).subtypes = #[] := by
    unfold applyNonBfPeerCreatureSubtypeMods
    rw [hbase]
    split
    · rfl
    · simp [hnoPeer]
  rw [hsubs1]
  generalize
    ((if (g.nonBfPeerAddedNonCreatureTypes o (g.evalLayer4NonBattlefield o).types).isEmpty
      then (g.evalLayer4NonBattlefield o).types
      else (g.nonBfPeerAddedNonCreatureTypes o (g.evalLayer4NonBattlefield o).types).foldl
        (fun a x => if a.contains x then a else a.push x)
        (g.evalLayer4NonBattlefield o).types).contains .land) = hasLand
  have hallFalse :
      ∀ s ∈ (if hasLand = true
             then if (g.nonBfPeerAddedLandSubtypes o).isEmpty then #[]
                  else (g.nonBfPeerAddedLandSubtypes o).foldl
                    (fun a x => if a.contains x then a else a.push x) #[]
             else #[]),
        s.isOutlawSubtype = false := by
    cases hasLand with
    | false => intro _ h; simp at h
    | true =>
      simp only [↓reduceIte]
      cases hemp : (g.nonBfPeerAddedLandSubtypes o).isEmpty with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact pushDedup_preserves_no_outlaw #[] (g.nonBfPeerAddedLandSubtypes o)
          (by intro _ h; simp at h) (g.nonBfPeerAddedLandSubtypes_no_outlaw o)
  rw [Array.any_eq_false]
  intro i hi
  rw [hallFalse _ (Array.getElem_mem hi)]
  decide

/-- CR 700.12 / CR 702.37a / CR 702.168a / CR 708.2a: `morphCharacteristicFace` has no subtypes
and is never an outlaw. -/
theorem morphCharacteristicFace_not_outlaw (isDisguise : Bool) :
    (morphCharacteristicFace isDisguise).subtypes = #[] ∧
    (morphCharacteristicFace isDisguise).subtypes.any CardSubtype.isOutlawSubtype = false := by
  unfold morphCharacteristicFace
  exact ⟨rfl, by simp⟩

/-- CR 700.12 / CR 702.37a / CR 708.2a: `morphSpellFace` has no subtypes and is never an outlaw. -/
theorem morphSpellFace_not_outlaw :
    morphSpellFace.subtypes = #[] ∧
    morphSpellFace.subtypes.any CardSubtype.isOutlawSubtype = false := by
  unfold morphSpellFace
  exact ⟨rfl, by simp⟩

private theorem morphCharacteristicFace_not_changeling_out (isDisguise : Bool) :
    (morphCharacteristicFace isDisguise).hasSimpleKeyword .changeling = false := by
  cases isDisguise
  · simp [morphCharacteristicFace, CardDef.hasSimpleKeyword, KeywordAbility.hasSimple]
  · simp [morphCharacteristicFace, CardDef.hasSimpleKeyword, KeywordAbility.hasSimple]
    rfl

private theorem morphCharacteristicFace_manaCost_not_containsX_out (isDisguise : Bool) :
    (morphCharacteristicFace isDisguise).manaCost.containsX = false := by
  dsimp only [morphCharacteristicFace, ManaCost.containsX, ManaCost.empty]
  simp

/-- CR 708.2a: For a non-battlefield, non-stack object `orig` when `g.layerSummary.hasCopy = false`,
`g.baseCard (g.morphFaceDownProbe orig)` is `morphCharacteristicFace`. -/
theorem baseCard_morphFaceDownProbe_nonBattlefield_outlaw (g : Game) (orig : GameObject)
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

/-- CR 700.12 / CR 708.2a: `evalLayer4NonBattlefield` on `g.morphFaceDownProbe orig` yields
empty subtypes (never an outlaw) for any non-battlefield, non-stack card `orig` (even if its
hidden front face is an Assassin, Mercenary, Pirate, Rogue, Warlock, or Changeling). -/
theorem evalLayer4NonBattlefield_morphFaceDownProbe_not_outlaw (g : Game) (orig : GameObject)
    (hzoneBf : orig.zone ≠ .battlefield) (hzoneSt : orig.zone ≠ .stack)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnb : isBestowAura orig = false) :
    (g.evalLayer4NonBattlefield (g.morphFaceDownProbe orig)).subtypes = #[] ∧
    (g.evalLayer4NonBattlefield (g.morphFaceDownProbe orig)).subtypes.any
        CardSubtype.isOutlawSubtype = false := by
  have hbc := g.baseCard_morphFaceDownProbe_nonBattlefield_outlaw orig hzoneBf hzoneSt hnoCopy
  have hnbProbe : isBestowAura (g.morphFaceDownProbe orig) = false := hnb
  have hfdProbe : isFaceDownMasked (g.morphFaceDownProbe orig) = false := by
    unfold isFaceDownMasked morphFaceDownProbe
    rfl
  unfold evalLayer4NonBattlefield
  rw [hbc, hnbProbe, hfdProbe]
  generalize { g.playBaseCard orig with keywords := g.currentKeywords (unmaskExiledForPlay orig) }.disguiseCost?.isSome = isD
  have hch : (morphCharacteristicFace isD).hasSimpleKeyword .changeling = false :=
    morphCharacteristicFace_not_changeling_out isD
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
    Bool.false_or, Bool.true_and, Bool.false_and]
  split <;> simp

/-- CR 700.12 / CR 702.37a / CR 702.168a / CR 708.2a: Under clean Layer-1/Layer-4 non-battlefield
conditions, `g.morphFaceDownProbe orig` has no outlaw subtypes (never an outlaw, even if peer
land-subtype grants like *Dune Chanter* are present). -/
theorem morphFaceDownProbe_nonBattlefield_not_outlaw (g : Game) (orig : GameObject)
    (hzoneBf : orig.zone ≠ .battlefield) (hzoneSt : orig.zone ≠ .stack)
    (hlki : orig.isLkiSnapshot = false)
    (hnb : isBestowAura orig = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries (g.morphFaceDownProbe orig)).isEmpty = true) :
    (g.subtypes (g.morphFaceDownProbe orig)).any CardSubtype.isOutlawSubtype = false := by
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
  unfold subtypes evalLayer4 evalLayer4Full
  simp only [hlkiProbe, hbfProbe, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  exact g.evalLayer4NonBattlefieldWithPeers_no_outlaw_of_clean (g.morphFaceDownProbe orig)
    (g.evalLayer4NonBattlefield_morphFaceDownProbe_not_outlaw orig hzoneBf hzoneSt hnoCopy hnb).1
    hnoPeer (by simp [hstProbe])

/-- CR 700.12 / CR 702.37a / CR 702.168a / CR 708.2a: Evaluating `ObjectPred.outlaw` on a
face-down Morph/Disguise probe of any non-battlefield, non-stack card returns `false`. -/
theorem evalObjectPred_morphFaceDownProbe_outlaw_false (g : Game) (env : EvalEnv)
    (orig : GameObject)
    (hnoLb : env.lookBackState? = none)
    (hzoneBf : orig.zone ≠ .battlefield) (hzoneSt : orig.zone ≠ .stack)
    (hlki : orig.isLkiSnapshot = false)
    (hnb : isBestowAura orig = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries (g.morphFaceDownProbe orig)).isEmpty = true) :
    EvalExpr.evalObjectPred g env (.live (g.morphFaceDownProbe orig)) ObjectPred.outlaw = false := by
  rw [EvalExpr.evalObjectPred_live_outlaw g env _ hnoLb]
  exact g.morphFaceDownProbe_nonBattlefield_not_outlaw orig hzoneBf hzoneSt hlki hnb hnoCopy hnoPeer

/-- Predicate holding when every active static `.play (.mayPlayFrom ...)` rule in `ab`
that permits playing or casting from `.library` filters strictly by `ObjectPred.outlaw`. -/
def staticAbilityLibraryPlayOnlyOutlaw (g : Game) (p : PlayerId) (src : GameObject)
    (ab : StaticAbility) : Prop :=
  let checkRule (cond? : Option Condition) (r : RuleModification) : Prop :=
    cond?.all (EvalExpr.evalCondition g { controller := p, sourceId := some src.id }) = true →
    match r with
    | .play (.mayPlayFrom (fromZone := z) (pred := pred) (linkedExile := false)
        (secondZone? := z2?) (asBeamMeUp := false) (extraCost? := none)
        (altCost? := none) (thisCardOnly := false) (asSneak := false)
        (payLifeInsteadOfMana := false) ..) =>
      (z == .library || z2? == some .library) = true → pred = ObjectPred.outlaw
    | _ => True
  match ab with
  | .ruleModifying cond? rule => ∀ r ∈ rule.flatten, checkRule cond? r
  | .continuous cond? _ mod =>
    ∀ m ∈ mod.flatten, match m with
      | .applyRule rule => ∀ r ∈ rule.flatten, checkRule cond? r
      | _ => True
  | _ => True

/-- CR 700.12 / CR 702.37a / CR 702.168a / CR 708.2a: If every static `.play` rule controlled by
`p` that permits `.library` play filters strictly by `ObjectPred.outlaw`, then
`controlsStaticPlayFromZone` returns `false` on `g.morphFaceDownProbe orig` even when `orig`'s
front face is an outlaw card. -/
theorem controlsStaticPlayFromZone_library_morphFaceDownProbe_outlaw_false (g : Game)
    (p : PlayerId) (orig : GameObject)
    (hlib : orig.zone = .library p)
    (hlki : orig.isLkiSnapshot = false)
    (hnb : isBestowAura orig = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries (g.morphFaceDownProbe orig)).isEmpty = true)
    (honlyOut :
      ∀ src ∈ g.permanentsOf p, ∀ ab ∈ g.staticAbilities src,
        g.staticAbilityLibraryPlayOnlyOutlaw p src ab) :
    g.controlsStaticPlayFromZone p (g.morphFaceDownProbe orig) .library = false := by
  have hzoneBf : orig.zone ≠ .battlefield := by rw [hlib]; intro h; cases h
  have hzoneSt : orig.zone ≠ .stack := by rw [hlib]; intro h; cases h
  have hbc := g.baseCard_morphFaceDownProbe_nonBattlefield_outlaw orig hzoneBf hzoneSt hnoCopy
  have hnoX : (g.baseCard (g.morphFaceDownProbe orig)).manaCost.containsX = false := by
    rw [hbc]
    exact morphCharacteristicFace_manaCost_not_containsX_out _
  have hnotOut :
      ∀ (env : EvalEnv), env.lookBackState? = none →
        EvalExpr.evalObjectPred g env (.live (g.morphFaceDownProbe orig)) ObjectPred.outlaw = false :=
    fun env hlb =>
      g.evalObjectPred_morphFaceDownProbe_outlaw_false env orig hlb hzoneBf hzoneSt hlki hnb
        hnoCopy hnoPeer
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
      have hsrcRule := honlyOut _ hmemP _ (Array.getElem_mem hj)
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
                  (z == .library || z2? == some .library) = true → pred = ObjectPred.outlaw
                | _ => True) →
              f cond? r = false) →
            g.staticAbilityLibraryPlayOnlyOutlaw p (g.boardStaticsCandidates staticHasAnyPlayRule)[i] ab →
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
            have hpeq : pred = ObjectPred.outlaw := hcheck' hz
            subst hpeq
            have hf1 := hnotOut { controller := p, sourceId := some (g.boardStaticsCandidates staticHasAnyPlayRule)[i].id } rfl
            simp only [hf1, hnoX, Bool.and_false, Bool.false_and, Bool.false_or] at hpredOrX
            exact Bool.noConfusion hpredOrX
        | _ => exact Bool.noConfusion hr2
      | _ => exact Bool.noConfusion hr2
    · rw [Bool.not_eq_true] at hctrlC
      simp only [hctrlC, Bool.and_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  · rw [Bool.not_eq_true] at hbfC
    simp only [hbfC, Bool.false_and, Bool.false_eq_true, not_false_eq_true]

/-- CR 700.12 / CR 702.37a / CR 702.168a / CR 708.2a: An outlaw card on top of `p`'s library
cannot be cast face down via Morph/Disguise when the only library-top play permissions filter
by `ObjectPred.outlaw`. -/
theorem canPlayFaceDownFromOrigin_library_outlaw_only_false (g : Game) (p : PlayerId)
    (orig : GameObject)
    (hlib : orig.zone = .library p)
    (hlki : orig.isLkiSnapshot = false)
    (hnb : isBestowAura orig = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries (g.morphFaceDownProbe orig)).isEmpty = true)
    (hnoCreatTop : g.controlsCastCreaturesFromTop p = false)
    (hpermsOut :
      ∀ pm ∈ g.libraryTopPlayPermissionsFor p orig,
        pm.isCleanAlt = true → pm.filter? = some ObjectPred.outlaw)
    (hnoStatic : g.controlsStaticPlayFromZone p (g.morphFaceDownProbe orig) .library = false) :
    g.canPlayFaceDownFromOrigin p orig false = false := by
  have hzoneBf : orig.zone ≠ .battlefield := by rw [hlib]; intro h; cases h
  have hzoneSt : orig.zone ≠ .stack := by rw [hlib]; intro h; cases h
  have hprobeNotOut :
      EvalExpr.evalObjectPred g { controller := p } (.live (g.morphFaceDownProbe orig))
        ObjectPred.outlaw = false :=
    g.evalObjectPred_morphFaceDownProbe_outlaw_false { controller := p } orig rfl
      hzoneBf hzoneSt hlki hnb hnoCopy hnoPeer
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
    have hf := hpermsOut _ (Array.getElem_mem hi) hclean
    simp [hf, hprobeNotOut]

/-- CR 700.12 / CR 702.37a / CR 702.168a / CR 708.2a: End-to-end corollary on
`Game.canCastMorphFaceDown` — an outlaw card on top of `p`'s library cannot be cast face down
via Morph/Disguise under outlaw-only library-top permissions. -/
theorem canCastMorphFaceDown_library_outlaw_only_false (g : Game) (p : PlayerId)
    (orig : GameObject)
    (hlib : orig.zone = .library p)
    (hlki : orig.isLkiSnapshot = false)
    (hnb : isBestowAura orig = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries (g.morphFaceDownProbe orig)).isEmpty = true)
    (hnoCreatTop : g.controlsCastCreaturesFromTop p = false)
    (hpermsOut :
      ∀ pm ∈ g.libraryTopPlayPermissionsFor p orig,
        pm.isCleanAlt = true → pm.filter? = some ObjectPred.outlaw)
    (honlyOut :
      ∀ src ∈ g.permanentsOf p, ∀ ab ∈ g.staticAbilities src,
        g.staticAbilityLibraryPlayOnlyOutlaw p src ab) :
    g.canCastMorphFaceDown p orig = false := by
  unfold canCastMorphFaceDown
  have hnoStatic :=
    g.controlsStaticPlayFromZone_library_morphFaceDownProbe_outlaw_false p orig hlib hlki hnb
      hnoCopy hnoPeer honlyOut
  have hfd :=
    g.canPlayFaceDownFromOrigin_library_outlaw_only_false p orig hlib hlki hnb hnoCopy hnoPeer
      hnoCreatTop hpermsOut hnoStatic
  simp [hfd]

/-! ### 3. Outlaw Mana Spending Restrictions (`ManaAbilities/Defs.lean`, CR 106.6 / 700.12) -/

private theorem withSpendAsAnyColor_preserves_outlaw_fields (g : Game) (p : PlayerId)
    (spend : ManaSpend) (forSource? : Option ObjectId) :
    (g.withSpendAsAnyColor p spend forSource?).spell = spend.spell ∧
    (g.withSpendAsAnyColor p spend forSource?).unlockDoor = spend.unlockDoor ∧
    (g.withSpendAsAnyColor p spend forSource?).turnFaceUp = spend.turnFaceUp ∧
    (g.withSpendAsAnyColor p spend forSource?).subtypes = spend.subtypes ∧
    (g.withSpendAsAnyColor p spend forSource?).abilitySourceSubtypes = spend.abilitySourceSubtypes ∧
    (g.withSpendAsAnyColor p spend forSource?).abilitySourceOnBattlefield =
      spend.abilitySourceOnBattlefield := by
  unfold withSpendAsAnyColor
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 106.6 / CR 700.12: For a proposed spell (`prop.kind = .spell`, `g.findObject? prop.spellId = some o`),
`proposedManaSpend` populates `spell = true` and `subtypes = g.subtypes o` (Layer-4 evaluated
subtypes including Changeling and face-down masking). -/
theorem proposedManaSpend_spell_fields (g : Game) (prop : ProposedSpell) (o : GameObject)
    (hkind : prop.kind = .spell) (hfind : g.findObject? prop.spellId = some o) :
    (g.proposedManaSpend prop).spell = true ∧
    (g.proposedManaSpend prop).subtypes = g.subtypes o := by
  unfold proposedManaSpend
  rw [hkind, hfind]
  dsimp only
  simp [withSpendAsAnyColor_preserves_outlaw_fields]

/-- CR 106.6 / CR 700.12: For a proposed activated ability (`prop.kind = .activatedAbility`,
`g.proposedRestrictionSource prop = some src`), `proposedManaSpend` populates `spell = false`,
`unlockDoor = false`, `turnFaceUp = false`, `abilitySourceSubtypes = g.subtypes src`, and
`abilitySourceOnBattlefield = src.isOnBattlefield`. -/
theorem proposedManaSpend_activatedAbility_fields (g : Game) (prop : ProposedSpell)
    (src : GameObject)
    (hkind : prop.kind = .activatedAbility)
    (hsrc : g.proposedRestrictionSource prop = some src) :
    (g.proposedManaSpend prop).spell = false ∧
    (g.proposedManaSpend prop).unlockDoor = false ∧
    (g.proposedManaSpend prop).turnFaceUp = false ∧
    (g.proposedManaSpend prop).abilitySourceSubtypes = g.subtypes src ∧
    (g.proposedManaSpend prop).abilitySourceOnBattlefield = src.isOnBattlefield := by
  unfold proposedManaSpend
  rw [hkind, hsrc]
  dsimp only
  simp [withSpendAsAnyColor_preserves_outlaw_fields]

/-- CR 106.6 / CR 700.12: `restrictionAllowsProposed` for `ManaSpendRestriction.onlyForSpells .isOutlaw`
on a proposed spell holds iff `(g.subtypes o).any CardSubtype.isOutlawSubtype = true`. -/
theorem restrictionAllowsProposed_onlyForSpells_isOutlaw (g : Game) (prop : ProposedSpell)
    (o : GameObject) (riders : Array SpellRiderSpec)
    (hkind : prop.kind = .spell) (hfind : g.findObject? prop.spellId = some o) :
    g.restrictionAllowsProposed (some (.onlyForSpells .isOutlaw riders)) prop =
      (g.subtypes o).any CardSubtype.isOutlawSubtype := by
  unfold restrictionAllowsProposed
  dsimp only
  rw [ManaSpendRestriction.allows_onlyForSpells_isOutlaw]
  have ⟨hsp, hsubs⟩ := g.proposedManaSpend_spell_fields prop o hkind hfind
  rw [hsp, hsubs, Bool.true_and]

/-- CR 106.6 / CR 700.12 (*Discreet Retreat*): On a proposed spell, `"Spend this mana only to cast
outlaw spells or activate abilities of outlaw sources"` permits spending iff the spell has an
outlaw subtype. -/
theorem restrictionAllowsProposed_discreetRetreat_spell (g : Game) (prop : ProposedSpell)
    (o : GameObject)
    (hkind : prop.kind = .spell) (hfind : g.findObject? prop.spellId = some o) :
    g.restrictionAllowsProposed
        (some (.onlyForSpellsOrAbilities .isOutlaw (.sourceMatches .isOutlaw false))) prop =
      (g.subtypes o).any CardSubtype.isOutlawSubtype := by
  unfold restrictionAllowsProposed
  dsimp only
  rw [ManaSpendRestriction.allows_onlyForSpellsOrAbilities_isOutlaw]
  have ⟨hsp, hsubs⟩ := g.proposedManaSpend_spell_fields prop o hkind hfind
  rw [hsp, hsubs]
  simp

/-- CR 106.6 / CR 700.12 (*Discreet Retreat*): On a proposed activated ability whose source is `src`,
`"Spend this mana only to cast outlaw spells or activate abilities of outlaw sources"` permits
spending iff `src` has an outlaw subtype. -/
theorem restrictionAllowsProposed_discreetRetreat_ability (g : Game) (prop : ProposedSpell)
    (src : GameObject)
    (hkind : prop.kind = .activatedAbility)
    (hsrc : g.proposedRestrictionSource prop = some src) :
    g.restrictionAllowsProposed
        (some (.onlyForSpellsOrAbilities .isOutlaw (.sourceMatches .isOutlaw false))) prop =
      (g.subtypes src).any CardSubtype.isOutlawSubtype := by
  unfold restrictionAllowsProposed
  dsimp only
  rw [ManaSpendRestriction.allows_onlyForSpellsOrAbilities_isOutlaw]
  have ⟨hsp, hunl, htfu, hsubs, _⟩ :=
    g.proposedManaSpend_activatedAbility_fields prop src hkind hsrc
  rw [hsp, hunl, htfu, hsubs]
  simp

/-- CR 106.6 / CR 700.12 / CR 708.2a: Outlaw-only spell mana cannot be spent to cast a face-down
2/2 Morph/Disguise spell on the stack (`isFaceDownMasked o = true`, `o.status.faceDownForest = false`,
`o.isLkiSnapshot = false`, `o.isOnBattlefield = false`, `isBestowAura o = false`) when no
non-battlefield peer creature-subtype grant (e.g. *Maskwood Nexus*) or active stack Layer-4
type-changing continuous effect applies. -/
theorem restrictionAllowsProposed_onlyForSpells_isOutlaw_faceDown_clean_false (g : Game)
    (prop : ProposedSpell) (o : GameObject) (riders : Array SpellRiderSpec)
    (hkind : prop.kind = .spell) (hfind : g.findObject? prop.spellId = some o)
    (hlki : o.isLkiSnapshot = false) (hbf : o.isOnBattlefield = false)
    (hfd : isFaceDownMasked o = true) (hfor : o.status.faceDownForest = false)
    (hcyb : o.status.faceDownCyberman = false)
    (hnb : isBestowAura o = false)
    (hnoPeer : (g.nonBfPeerCreatureSubtypeEntries o).isEmpty = true)
    (hnoType : g.layerSummary.hasType = false) :
    g.restrictionAllowsProposed (some (.onlyForSpells .isOutlaw riders)) prop = false := by
  rw [g.restrictionAllowsProposed_onlyForSpells_isOutlaw prop o riders hkind hfind]
  unfold Game.subtypes Game.evalLayer4 Game.evalLayer4Full
  simp only [hlki, hbf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  exact g.evalLayer4NonBattlefieldWithPeers_no_outlaw_of_clean o
    (g.evalLayer4NonBattlefield_faceDownMasked_not_outlaw o hfd hfor hcyb hnb).1
    hnoPeer (by simp [hnoType])

/-! ### 4. Non-Creature-Type Runtime Choice Exclusion (`Actions.lean`, `Choices.lean`,
CR 700.12 / OTJ Gatherer Ruling 10658) -/

/-- CR 700.12 (OTJ Gatherer Ruling 10658): *"Outlaw is not a creature type. If an effect asks you
to choose a creature type, you can't choose outlaw."* Choosing `"Outlaw"` via `Action.chooseName`
on an `.asEntersChooseCreatureTypePrompt` replacement prompt always returns an error. -/
theorem applyActionFor_asEntersChooseCreatureType_outlaw_error (g : Game) (p chooser : PlayerId)
    (choices : Array ReplacementId) (promptId : ReplacementId)
    (hpending : g.pending = .chooseReplacement chooser choices)
    (hfind : choices.find? (fun c =>
        c.kind == .asEntersChooseCreatureTypePrompt ||
          c.kind == .asEntersChoosePlaneswalkerTypePrompt ||
          c.kind == .asEntersChooseCardNamePrompt ||
          c.kind == .asEntersChooseAnyCardNamePrompt) = some promptId)
    (hprompt : promptId.kind = .asEntersChooseCreatureTypePrompt) :
    g.applyActionFor p (.chooseName "Outlaw") = .error "Outlaw is not a creature type" := by
  unfold applyActionFor
  simp only [hpending, hfind, hprompt, CardSubtype.ofOracle?_outlaw_none, Option.filter_none]
  rfl

/-- CR 700.12 (OTJ Gatherer Ruling 10658): Lowercase `"outlaw"` is likewise rejected for
`.asEntersChooseCreatureTypePrompt`. -/
theorem applyActionFor_asEntersChooseCreatureType_outlaw_lower_error (g : Game)
    (p chooser : PlayerId) (choices : Array ReplacementId) (promptId : ReplacementId)
    (hpending : g.pending = .chooseReplacement chooser choices)
    (hfind : choices.find? (fun c =>
        c.kind == .asEntersChooseCreatureTypePrompt ||
          c.kind == .asEntersChoosePlaneswalkerTypePrompt ||
          c.kind == .asEntersChooseCardNamePrompt ||
          c.kind == .asEntersChooseAnyCardNamePrompt) = some promptId)
    (hprompt : promptId.kind = .asEntersChooseCreatureTypePrompt) :
    g.applyActionFor p (.chooseName "outlaw") = .error "outlaw is not a creature type" := by
  unfold applyActionFor
  simp only [hpending, hfind, hprompt, CardSubtype.ofOracle?_outlaw_lower_none, Option.filter_none]
  rfl

/-- CR 700.12 (OTJ Gatherer Ruling 10658): Whenever the default heuristic `chooseCreatureTypeFor`
returns a valid `CardSubtype` (every subtype on legal objects and its `.human` fallback is valid),
its `englishName` is never `"Outlaw"`. -/
theorem chooseCreatureTypeFor_not_named_outlaw (g : Game) (p : PlayerId)
    (hvalid : (g.chooseCreatureTypeFor p).Valid) :
    (g.chooseCreatureTypeFor p).englishName ≠ "Outlaw" :=
  CardSubtype.no_valid_subtype_named_outlaw (g.chooseCreatureTypeFor p) hvalid

/-! ### 5. Targeting Legality (`Targeting.lean`, CR 115.1 / 115.5 / 700.12 / 700.12a) -/

private theorem target_beq_iff_out (a b : Target) : (a == b) = true ↔ a = b := by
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

private theorem mem_pushUniqueTarget_out (acc : Array Target) (x t : Target) :
    t ∈ pushUniqueTarget acc x ↔ t ∈ acc ∨ t = x := by
  unfold pushUniqueTarget
  by_cases h : acc.contains x = true
  · simp only [h, ↓reduceIte]
    have hx : x ∈ acc := by
      have h1 := Array.any_eq_true.mp h
      rcases h1 with ⟨i, hi, hxy⟩
      have heq := (target_beq_iff_out x acc[i]).mp hxy
      rw [heq]
      exact Array.getElem_mem hi
    exact ⟨Or.inl, fun h' => h'.elim id (fun heq => heq ▸ hx)⟩
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, Array.mem_push]

private theorem mem_foldl_pushUniqueTarget_out (xs acc : Array Target) (t : Target) :
    t ∈ xs.foldl pushUniqueTarget acc ↔ t ∈ acc ∨ t ∈ xs := by
  rw [← Array.foldl_toList]
  have hlist : ∀ (l : List Target) (a : Array Target),
      t ∈ l.foldl pushUniqueTarget a ↔ t ∈ a ∨ t ∈ l := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x rest ih =>
      intro a
      simp only [List.foldl_cons, ih, mem_pushUniqueTarget_out, List.mem_cons]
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

/-- CR 115.1 / CR 700.12 / CR 700.12a: Exact membership characterization of
`Game.legalPermanentTargets` filtered by `ObjectPred.outlaw` (covering both outlaw creatures and
noncreature Kindred outlaw permanents on the battlefield). -/
theorem legalPermanentTargets_outlaw_mem (g : Game) (caster : PlayerId) (env : EvalEnv)
    (sourceId : Option ObjectId) (t : Target) :
    t ∈ g.legalPermanentTargets caster
        (fun o => EvalExpr.evalObjectPred g env (.live o) ObjectPred.outlaw) sourceId ↔
      ∃ o ∈ g.battlefield,
        ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype = true ∧
        g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  unfold legalPermanentTargets
  simp only [Array.mem_map, Array.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨o, ⟨hbf, hpred, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_outlaw] at hpred
    exact ⟨o, hbf, hpred, hcan, rfl⟩
  · rintro ⟨o, hbf, hout, hcan, rfl⟩
    refine ⟨o, ⟨hbf, ?_, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_outlaw]
    exact hout

/-- CR 115.1 / CR 700.12 (*Shoot the Sheriff*, OTJ Ruling 10709): Exact membership
characterization of `Game.legalPermanentTargets` for `"target non-outlaw creature"`
(`.all #[.not ObjectPred.outlaw, .hasType .creature]`). -/
theorem legalPermanentTargets_nonOutlaw_creature_mem (g : Game) (caster : PlayerId) (env : EvalEnv)
    (sourceId : Option ObjectId) (t : Target) :
    t ∈ g.legalPermanentTargets caster
        (fun o => EvalExpr.evalObjectPred g env (.live o)
          (.all #[.not ObjectPred.outlaw, .hasType .creature])) sourceId ↔
      ∃ o ∈ g.battlefield,
        ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype = false ∧
        (EvalExpr.boardState g env).isCreature o = true ∧
        g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  unfold legalPermanentTargets
  simp only [Array.mem_map, Array.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨o, ⟨hbf, hpred, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_nonOutlaw_creature] at hpred
    have ⟨hnotOut, hcr⟩ := Bool.and_eq_true _ _ |>.mp hpred
    dsimp only [EvalExpr.viewSubtypes, EvalExpr.viewTypes] at hnotOut hcr
    have houtFalse : ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype = false := by
      cases h : ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype
      · rfl
      · rw [h] at hnotOut; cases hnotOut
    exact ⟨o, hbf, houtFalse, hcr, hcan, rfl⟩
  · rintro ⟨o, hbf, houtFalse, hcr, hcan, rfl⟩
    refine ⟨o, ⟨hbf, ?_, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_nonOutlaw_creature]
    change (!(((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype) &&
      (EvalExpr.boardState g env).isCreature o) = true
    rw [houtFalse, hcr]; rfl

/-- CR 115.1 / CR 404 / CR 700.12 (*Charred Graverobber*): Exact membership characterization of
`Game.legalGraveyardCardTargets` for `"target outlaw card from your graveyard"`. -/
theorem legalGraveyardCardTargets_outlaw_mem (g : Game) (p : PlayerId) (env : EvalEnv)
    (t : Target) :
    t ∈ g.legalGraveyardCardTargets p
        (fun o => EvalExpr.evalObjectPred g env (.live o) ObjectPred.outlaw) ↔
      ∃ pl, g.findPlayer? p = some pl ∧
        ∃ id ∈ pl.graveyard, ∃ o, g.findObject? id = some o ∧
          isDiscardableCard o = true ∧
          ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype = true ∧
          t = Target.card o.id := by
  unfold legalGraveyardCardTargets
  cases hpl : g.findPlayer? p with
  | none => simp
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
          rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_outlaw] at hpred
          cases hres
          exact ⟨pl, rfl, id, hid, o, ho, hdisc, hpred, rfl⟩
        · cases hres
    · rintro ⟨pl', hpl', id, hid, o, ho, hdisc, hout, rfl⟩
      cases hpl'
      refine ⟨id, hid, ?_⟩
      have hpred : EvalExpr.evalObjectPred g env (.live o) ObjectPred.outlaw = true := by
        rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_outlaw]
        exact hout
      simp [ho, hdisc, hpred]

/-- CR 115.1 / CR 404 / CR 700.12 (*Back in Town*): Exact membership characterization of
`Game.legalGraveyardCardTargets` for `"target outlaw creature card from your graveyard"`. -/
theorem legalGraveyardCardTargets_outlaw_creature_mem (g : Game) (p : PlayerId) (env : EvalEnv)
    (t : Target) :
    t ∈ g.legalGraveyardCardTargets p
        (fun o => EvalExpr.evalObjectPred g env (.live o)
          (.all #[ObjectPred.outlaw, .hasType .creature])) ↔
      ∃ pl, g.findPlayer? p = some pl ∧
        ∃ id ∈ pl.graveyard, ∃ o, g.findObject? id = some o ∧
          isDiscardableCard o = true ∧
          ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype = true ∧
          (EvalExpr.boardState g env).isCreature o = true ∧
          t = Target.card o.id := by
  unfold legalGraveyardCardTargets
  cases hpl : g.findPlayer? p with
  | none => simp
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
          rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_outlaw_creature] at hpred
          have ⟨hout, hcr⟩ := Bool.and_eq_true _ _ |>.mp hpred
          cases hres
          exact ⟨pl, rfl, id, hid, o, ho, hdisc, hout, hcr, rfl⟩
        · cases hres
    · rintro ⟨pl', hpl', id, hid, o, ho, hdisc, hout, hcr, rfl⟩
      cases hpl'
      refine ⟨id, hid, ?_⟩
      have hpred :
          EvalExpr.evalObjectPred g env (.live o) (.all #[ObjectPred.outlaw, .hasType .creature]) =
            true := by
        rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_outlaw_creature]
        change (((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype &&
          (EvalExpr.boardState g env).isCreature o) = true
        rw [hout, hcr]; rfl
      simp [ho, hdisc, hpred]

/-- CR 115.1 / CR 115.5 / CR 700.12: Exact membership characterization of
`Game.legalStackSpellTargets` filtered by `ObjectPred.outlaw` (e.g. `"target outlaw spell"`). -/
theorem legalStackSpellTargets_outlaw_mem (g : Game) (env : EvalEnv)
    (excludeId : Option ObjectId) (t : Target) :
    t ∈ g.legalStackSpellTargets
        (fun o => EvalExpr.evalObjectPred g env (.live o) ObjectPred.outlaw) excludeId ↔
      ∃ e ∈ g.stack, ∃ o, g.findObject? e.objectId = some o ∧
        o.abilityEffect.isNone = true ∧
        o.triggeredAbility.isNone = true ∧
        (some o.id != excludeId.orElse (fun _ => g.proposedSpell.map (·.spellId))) = true ∧
        ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype = true ∧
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
        rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_outlaw] at hpred
        exact ⟨e, he, o', ho, hab, htr, hne, hpred, rfl⟩
      · cases hres
  · rintro ⟨e, he, o, ho, hab, htr, hne, hout, rfl⟩
    refine ⟨o, ⟨e, he, ?_⟩, rfl⟩
    have hpred : EvalExpr.evalObjectPred g env (.live o) ObjectPred.outlaw = true := by
      rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_outlaw]
      exact hout
    simp only [ho, hab, htr, hne, hpred, Bool.and_self, ↓reduceIte]

/-- CR 115.1 / CR 700.12 / CR 700.12a: `legalTargetsForDomainLeaf` for a battlefield outlaw target
domain enumerates exactly the targetable on-battlefield outlaw permanents. -/
theorem legalTargetsForDomainLeaf_outlaw_battlefield_mem (g : Game) (caster : PlayerId)
    (sourceId selfStackId : Option ObjectId) (env : EvalEnv) (t : Target) :
    t ∈ g.legalTargetsForDomainLeaf caster
        (.object { zones := #[.battlefield], owner := .any } ObjectPred.outlaw)
        sourceId selfStackId env ↔
      ∃ o ∈ g.battlefield,
        o.isOnBattlefield = true ∧
        ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype = true ∧
        g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  unfold legalTargetsForDomainLeaf
  dsimp only
  change t ∈ (#[ZoneKind.battlefield].foldl _ #[]) ↔ _
  rw [← Array.foldl_toList]
  change t ∈ ([ZoneKind.battlefield].foldl _ #[]) ↔ _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [mem_foldl_pushUniqueTarget_out]
  simp only [Array.not_mem_empty, false_or]
  unfold legalPermanentTargets
  simp only [Array.mem_map, Array.mem_filter, Bool.and_eq_true, Bool.and_true]
  constructor
  · rintro ⟨o, ⟨hbf, ⟨hon, hpred⟩, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_outlaw] at hpred
    exact ⟨o, hbf, hon, hpred, hcan, rfl⟩
  · rintro ⟨o, hbf, hon, hout, hcan, rfl⟩
    refine ⟨o, ⟨hbf, ⟨hon, ?_⟩, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_outlaw]
    exact hout

/-- CR 115.1 / CR 700.12 (*Shoot the Sheriff*): `legalTargetsForDomainLeaf` for a battlefield
`"non-outlaw creature"` target domain enumerates exactly the targetable on-battlefield creatures
lacking all five outlaw subtypes. -/
theorem legalTargetsForDomainLeaf_nonOutlaw_creature_battlefield_mem (g : Game) (caster : PlayerId)
    (sourceId selfStackId : Option ObjectId) (env : EvalEnv) (t : Target) :
    t ∈ g.legalTargetsForDomainLeaf caster
        (.object { zones := #[.battlefield], owner := .any }
          (.all #[.not ObjectPred.outlaw, .hasType .creature]))
        sourceId selfStackId env ↔
      ∃ o ∈ g.battlefield,
        o.isOnBattlefield = true ∧
        ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype = false ∧
        (EvalExpr.boardState g env).isCreature o = true ∧
        g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  unfold legalTargetsForDomainLeaf
  dsimp only
  change t ∈ (#[ZoneKind.battlefield].foldl _ #[]) ↔ _
  rw [← Array.foldl_toList]
  change t ∈ ([ZoneKind.battlefield].foldl _ #[]) ↔ _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [mem_foldl_pushUniqueTarget_out]
  simp only [Array.not_mem_empty, false_or]
  unfold legalPermanentTargets
  simp only [Array.mem_map, Array.mem_filter, Bool.and_eq_true, Bool.and_true]
  constructor
  · rintro ⟨o, ⟨hbf, ⟨hon, hpred⟩, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_nonOutlaw_creature] at hpred
    have ⟨hnotOut, hcr⟩ := Bool.and_eq_true _ _ |>.mp hpred
    dsimp only [EvalExpr.viewSubtypes, EvalExpr.viewTypes] at hnotOut hcr
    have houtFalse : ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype = false := by
      cases h : ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype
      · rfl
      · rw [h] at hnotOut; cases hnotOut
    exact ⟨o, hbf, hon, houtFalse, hcr, hcan, rfl⟩
  · rintro ⟨o, hbf, hon, houtFalse, hcr, hcan, rfl⟩
    refine ⟨o, ⟨hbf, ⟨hon, ?_⟩, hcan⟩, rfl⟩
    rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_nonOutlaw_creature]
    change (!(((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype) &&
      (EvalExpr.boardState g env).isCreature o) = true
    rw [houtFalse, hcr]; rfl

/-- CR 115.1 / CR 115.5 / CR 700.12: `legalTargetsForDomainLeaf` for a stack outlaw target domain
enumerates exactly the non-self stack objects satisfying CR 700.12. -/
theorem legalTargetsForDomainLeaf_outlaw_stack_mem (g : Game) (caster : PlayerId)
    (sourceId selfStackId : Option ObjectId) (env : EvalEnv) (t : Target) :
    t ∈ g.legalTargetsForDomainLeaf caster
        (.object { zones := #[.stack], owner := .any } ObjectPred.outlaw)
        sourceId selfStackId env ↔
      ∃ e ∈ g.stack, ∃ o, g.findObject? e.objectId = some o ∧
        o.zone = .stack ∧
        (some o.id != selfStackId) = true ∧
        ((EvalExpr.boardState g env).subtypes o).any CardSubtype.isOutlawSubtype = true ∧
        t = Target.card o.id := by
  unfold legalTargetsForDomainLeaf
  dsimp only
  change t ∈ (#[ZoneKind.stack].foldl _ #[]) ↔ _
  rw [← Array.foldl_toList]
  change t ∈ ([ZoneKind.stack].foldl _ #[]) ↔ _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [mem_foldl_pushUniqueTarget_out]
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
        rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_outlaw] at hpred
        have hzeq : o.zone = .stack := by
          cases hoz : o.zone with
          | stack => rfl
          | _ => rw [hoz] at hz; exact Bool.noConfusion hz
        exact ⟨e, he, o, ho, hzeq, hne, hpred, rfl⟩
      · cases hres
  · rintro ⟨e, he, o, ho, hzeq, hne, hout, rfl⟩
    refine ⟨e, he, ?_⟩
    have hpred : EvalExpr.evalObjectPred g env (.live o) ObjectPred.outlaw = true := by
      rw [EvalExpr.evalObjectPred, EvalExpr.evalObjectPredWith_live_outlaw]
      exact hout
    have hzBeq : (o.zone == .stack) = true := by rw [hzeq]; rfl
    simp [ho, hzBeq, hne, hpred]

/-- CR 115.1 / CR 700.12 / CR 700.12a: Top-level `Game.legalTargetsForDomain` for `"target outlaw"`
on the battlefield enumerates exactly the targetable on-battlefield outlaw permanents on live
state `g`. -/
theorem legalTargetsForDomain_outlaw_battlefield_mem (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (priorTargetSlots : Array (Array Target))
    (chosenXOverride : Option Nat) (t : Target) :
    t ∈ g.legalTargetsForDomain caster
        (.object { zones := #[.battlefield], owner := .any } ObjectPred.outlaw)
        sourceId stackSelfId priorTargetSlots chosenXOverride ↔
      ∃ o ∈ g.battlefield,
        o.isOnBattlefield = true ∧
        (g.subtypes o).any CardSubtype.isOutlawSubtype = true ∧
        g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  rw [legalTargetsForDomain.eq_def]
  dsimp only
  rw [legalTargetsForDomainLeaf_outlaw_battlefield_mem]
  have hlb :
      ∀ (x : Option ObjectId) (cx : Nat),
        (targetingTriggerEnv g caster sourceId x priorTargetSlots cx).lookBackState? = none :=
    fun _ _ => rfl
  simp only [EvalExpr.boardState, hlb, Option.getD_none]

/-- CR 115.1 / CR 700.12 (*Shoot the Sheriff*): Top-level `Game.legalTargetsForDomain` for
`"target non-outlaw creature"` on live state `g`. -/
theorem legalTargetsForDomain_nonOutlaw_creature_battlefield_mem (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (priorTargetSlots : Array (Array Target))
    (chosenXOverride : Option Nat) (t : Target) :
    t ∈ g.legalTargetsForDomain caster
        (.object { zones := #[.battlefield], owner := .any }
          (.all #[.not ObjectPred.outlaw, .hasType .creature]))
        sourceId stackSelfId priorTargetSlots chosenXOverride ↔
      ∃ o ∈ g.battlefield,
        o.isOnBattlefield = true ∧
        (g.subtypes o).any CardSubtype.isOutlawSubtype = false ∧
        g.isCreature o = true ∧
        g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  rw [legalTargetsForDomain.eq_def]
  dsimp only
  rw [legalTargetsForDomainLeaf_nonOutlaw_creature_battlefield_mem]
  have hlb :
      ∀ (x : Option ObjectId) (cx : Nat),
        (targetingTriggerEnv g caster sourceId x priorTargetSlots cx).lookBackState? = none :=
    fun _ _ => rfl
  simp only [EvalExpr.boardState, hlb, Option.getD_none]

/-! ### 6. Trigger Event Masks & Outlaw Trigger Matching (`TriggerMatch/Patterns.lean`) -/

private theorem batchEventMask_addZoneChange_hasCast_out (m : BatchEventMask) (z : ZoneEvent) :
    (m.addZoneChange z).hasCast = m.hasCast := by
  cases z with
  | created obj _ =>
    unfold BatchEventMask.addZoneChange
    cases h : (obj.zone == .battlefield && !obj.phasedOut) <;> simp [h]
  | moved _ _ _ _ _ _ _ _ _ => rfl
  | ceasedToExist snap =>
    unfold BatchEventMask.addZoneChange
    cases h : (snap.zone == .battlefield && !snap.phasedOut) <;> simp [h]

private theorem batchEventMask_addRuleChange_not_spellCast_hasCast_out (m : BatchEventMask)
    (r : RulesEvent) (hnoCast : ∀ eo p z, r ≠ .cast (.spellCast eo p z)) :
    (m.addRuleChange r).hasCast = m.hasCast := by
  unfold BatchEventMask.addRuleChange
  cases r with
  | zone z => exact batchEventMask_addZoneChange_hasCast_out m z
  | permanent p => cases p with | attached _ _ prev => cases prev <;> rfl | _ => rfl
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

private theorem batchEventMask_ofBatch_no_spellCast_hasCast_false_out (batch : Array GameEvent)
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
    | nil => intro m hm _; exact hm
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
          rw [batchEventMask_addRuleChange_not_spellCast_hasCast_out _ r]
          · exact hm'
          · intro eo p z hr
            exact hno e (List.mem_cons_self ..) eo p z (by rw [hch, hr])
      · intro e' he'
        exact hno e' (List.mem_cons_of_mem _ he')
  exact haux batch.toList { hasControlLost := hasControlLost } rfl (fun e he =>
    hnoCast e (Array.mem_def.mpr he))

/-- CR 305.1 / CR 603.2 / CR 700.12: A `"Whenever you cast an outlaw spell"` trigger pattern
(*Double Down*, *Discreet Retreat*) cannot match the `BatchEventMask` of a `.playLand` event. -/
theorem patternCouldMatchMask_castOutlawSpell_playLand_false (e : GameEvent)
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
      (.castSpell caster ObjectPred.outlaw fromZ? manaSpent? mustBePrepared nthOfFilter?
        targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
        requireTargets notOwnedByCaster otherThanFirst) = false := by
  unfold patternCouldMatchMask
  apply batchEventMask_ofBatch_no_spellCast_hasCast_false_out
  intro e' he' eo p z hcast
  have heq : e' = e := by simpa using he'
  rw [heq, hplay] at hcast
  cases hcast

/-- CR 603.2 / CR 700.12: `matchCastAndTargetPattern` on `.castSpell caster ObjectPred.outlaw ...`
returns `#[]` on any batch containing no `.spellCast` events. -/
theorem matchCastAndTargetPattern_castOutlawSpell_no_spellCast_empty (pre : GameSnapshot)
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
      (.castSpell caster ObjectPred.outlaw fromZ? manaSpent? mustBePrepared nthOfFilter?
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

/-- CR 305.1 / CR 603.2 / CR 700.12: Playing a land never triggers `"Whenever you cast an
outlaw spell"`. -/
theorem matchCastAndTargetPattern_castOutlawSpell_playLand_empty (pre : GameSnapshot)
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
      (.castSpell caster ObjectPred.outlaw fromZ? manaSpent? mustBePrepared nthOfFilter?
        targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
        requireTargets notOwnedByCaster otherThanFirst)
      limit matchCtx? preferSpellCause = #[] := by
  apply matchCastAndTargetPattern_castOutlawSpell_no_spellCast_empty
  intro e' he' eo p z hcast
  have heq : e' = e := by simpa using he'
  rw [heq, hplay] at hcast
  cases hcast

/-- CR 603.2 / CR 700.12 (OTJ Gatherer Ruling 10533, *Double Down*): Putting an outlaw permanent
onto the battlefield without casting it (either `.zone (.moved ...)` or `.zone (.created ...)`)
never triggers `"Whenever you cast an outlaw spell"`. -/
theorem matchCastAndTargetPattern_castOutlawSpell_putOntoBf_empty (pre : GameSnapshot)
    (post : Game) (e : GameEvent) (z : ZoneEvent)
    (hzone : e.change = .rules (.zone z))
    (src : GameObject) (srcCtrl : PlayerId) (caster : PlayerFilter)
    (fromZ? : Option ZoneKind) (manaSpent? : Option ManaSpentPred)
    (mustBePrepared : Bool) (nthOfFilter? : Option Nat)
    (targets? : Option RecipientFilter) (manaSymbolColor? : Option Color)
    (duringTurnOf? : Option PlayerFilter) (hasXInManaCost : Bool)
    (notFromZ? : Option ZoneKind) (onlySingleTarget requireTargets : Bool)
    (notOwnedByCaster otherThanFirst : Bool)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool) :
    matchCastAndTargetPattern pre post #[e] src srcCtrl
      (.castSpell caster ObjectPred.outlaw fromZ? manaSpent? mustBePrepared nthOfFilter?
        targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
        requireTargets notOwnedByCaster otherThanFirst)
      limit matchCtx? preferSpellCause = #[] := by
  apply matchCastAndTargetPattern_castOutlawSpell_no_spellCast_empty
  intro e' he' eo p z' hcast
  have heq : e' = e := by simpa using he'
  rw [heq, hzone] at hcast
  cases hcast

/-- CR 603.2 / CR 700.12 (*Double Down*, *Discreet Retreat*): Casting a non-outlaw spell never
triggers `.castSpell caster ObjectPred.outlaw ...`. -/
theorem matchCastAndTargetPattern_castOutlawSpell_singleton_nonOutlaw_empty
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
    (hnoOutlaw :
      (post.subtypes (findTriggerEventObj post spellSnap)).any CardSubtype.isOutlawSubtype = false) :
    matchCastAndTargetPattern pre post #[e] src srcCtrl
      (.castSpell caster ObjectPred.outlaw fromZ? manaSpent? mustBePrepared nthOfFilter?
        targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
        requireTargets notOwnedByCaster otherThanFirst)
      limit matchCtx? preferSpellCause = #[] := by
  have htrig :
      post.evalTriggerPred src srcCtrl (findTriggerEventObj post spellSnap)
        ObjectPred.outlaw none matchCtx? = false := by
    rw [Game.evalTriggerPred_outlaw post src srcCtrl _ none matchCtx?, hnoOutlaw]
  unfold ObjectPred.outlaw at htrig
  unfold matchCastAndTargetPattern
  simp [hcast, htrig, ObjectPred.outlaw]

/-- CR 603.2 / CR 700.12: Soundness converse — any trigger match produced by
`matchCastAndTargetPattern` on a singleton batch for `.castSpell caster ObjectPred.outlaw ...`
must come from a `.spellCast` event whose evaluated spell satisfies CR 700.12. -/
theorem matchCastAndTargetPattern_castOutlawSpell_singleton_hit_implies_outlaw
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
        (.castSpell caster ObjectPred.outlaw fromZ? manaSpent? mustBePrepared nthOfFilter?
          targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
          requireTargets notOwnedByCaster otherThanFirst)
        limit matchCtx? preferSpellCause ≠ #[]) :
    ∃ spellSnap casterP evFrom,
      e.change = .rules (.cast (.spellCast spellSnap casterP evFrom)) ∧
      (post.subtypes (findTriggerEventObj post spellSnap)).any CardSubtype.isOutlawSubtype = true := by
  cases hch : e.change with
  | engine _ =>
    exfalso
    apply hne
    apply matchCastAndTargetPattern_castOutlawSpell_no_spellCast_empty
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
            (post.subtypes (findTriggerEventObj post spellSnap)).any CardSubtype.isOutlawSubtype with
        | true => rfl
        | false =>
          exact absurd (matchCastAndTargetPattern_castOutlawSpell_singleton_nonOutlaw_empty
            pre post e spellSnap casterP evFrom hch src srcCtrl caster fromZ? manaSpent?
            mustBePrepared nthOfFilter? targets? manaSymbolColor? duringTurnOf? hasXInManaCost
            notFromZ? onlySingleTarget requireTargets notOwnedByCaster otherThanFirst limit
            matchCtx? preferSpellCause hres) hne
      | _ =>
        exfalso
        apply hne
        apply matchCastAndTargetPattern_castOutlawSpell_no_spellCast_empty
        intro e' he' eo p z hc
        have heq : e' = e := by simpa using he'
        rw [heq, hch] at hc; cases hc
    | _ =>
      exfalso
      apply hne
      apply matchCastAndTargetPattern_castOutlawSpell_no_spellCast_empty
      intro e' he' eo p z hc
      have heq : e' = e := by simpa using he'
      rw [heq, hch] at hc; cases hc

/-- CR 603.2 / CR 707.10 / CR 700.12: Copying a non-outlaw spell never matches
`.copySpell copier ObjectPred.outlaw`. -/
theorem matchCastAndTargetPattern_copyOutlawSpell_singleton_nonOutlaw_empty
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (origId : ObjectId) (copySnap : EventObject) (ctrl : PlayerId)
    (hcopy : e.change = .rules (.stackObject (.copied origId copySnap ctrl)))
    (src : GameObject) (srcCtrl : PlayerId) (copier : PlayerFilter)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool)
    (hnoOutlaw :
      (post.subtypes (findTriggerEventObj post copySnap)).any CardSubtype.isOutlawSubtype = false) :
    matchCastAndTargetPattern pre post #[e] src srcCtrl
      (.copySpell copier ObjectPred.outlaw) limit matchCtx? preferSpellCause = #[] := by
  have htrig :
      post.evalTriggerPred src srcCtrl (findTriggerEventObj post copySnap)
        ObjectPred.outlaw none matchCtx? = false := by
    rw [Game.evalTriggerPred_outlaw post src srcCtrl _ none matchCtx?, hnoOutlaw]
  unfold matchCastAndTargetPattern
  simp [hcopy, htrig]

/-- CR 603.2 / CR 707.10 / CR 700.12: Soundness converse — any trigger match produced by
`matchCastAndTargetPattern` on a singleton batch for `.copySpell copier ObjectPred.outlaw` must
come from a `.copied` event whose evaluated copy satisfies CR 700.12. -/
theorem matchCastAndTargetPattern_copyOutlawSpell_singleton_hit_implies_outlaw
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (copier : PlayerFilter)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool)
    (hne :
      matchCastAndTargetPattern pre post #[e] src srcCtrl
        (.copySpell copier ObjectPred.outlaw) limit matchCtx? preferSpellCause ≠ #[]) :
    ∃ origId copySnap ctrl,
      e.change = .rules (.stackObject (.copied origId copySnap ctrl)) ∧
      (post.subtypes (findTriggerEventObj post copySnap)).any CardSubtype.isOutlawSubtype = true := by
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
            (post.subtypes (findTriggerEventObj post copySnap)).any CardSubtype.isOutlawSubtype with
        | true => rfl
        | false =>
          exact absurd (matchCastAndTargetPattern_copyOutlawSpell_singleton_nonOutlaw_empty
            pre post e origId copySnap ctrl hch src srcCtrl copier limit matchCtx?
            preferSpellCause hres) hne
      | _ =>
        exfalso; apply hne; unfold matchCastAndTargetPattern; simp [hch]
    | _ =>
      exfalso; apply hne; unfold matchCastAndTargetPattern; simp [hch]

/-- CR 603.6a / CR 700.12 (*Vial Smasher, Gleeful Grenadier*): A non-outlaw entering the
battlefield via `.zone (.moved ...)` never triggers an enters-the-battlefield outlaw trigger
(`.zoneChange ObjectPred.outlaw .any .battlefield ...`). -/
theorem matchZoneAndResourcePattern_entersOutlaw_singleton_nonOutlaw_empty
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool)
    (hmoved : e.change = .rules (.zone (.moved before after evFrom .battlefield evVerb
      evActor entersWith libPos meldSec)))
    (hfromNe : evFrom ≠ .battlefield)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (verb? : Option ZoneVerb) (actor? causedBy? : Option PlayerFilter)
    (enteredTapped? : Option Bool) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hverbNotSac : verb? ≠ some .sacrifice)
    (hnoOutlaw :
      (post.subtypes (findTriggerEventObj post after)).any CardSubtype.isOutlawSubtype = false) :
    matchZoneAndResourcePattern pre post #[e] post src srcCtrl grouping
      (.zoneChange ObjectPred.outlaw .any .battlefield verb? actor? causedBy? enteredTapped?)
      limit matchCtx? = #[] := by
  have hnoLb :
      (TriggerPattern.zoneChange ObjectPred.outlaw .any .battlefield
        verb? actor? causedBy? enteredTapped?).usesLookBack = false := by
    unfold TriggerPattern.usesLookBack
    have hv : (verb? == some .sacrifice) = false := by
      cases hv' : verb? with
      | none => rfl
      | some v =>
        cases v with
        | sacrifice => exact absurd hv' hverbNotSac
        | _ => rfl
    simp [hv, ZoneEndpointSpec.isBattlefieldOnly, ZoneEndpointSpec.isGraveyardOnly,
      ZoneEndpointSpec.isStackOnly, ZoneEndpointSpec.isPublicOnly,
      ZoneEndpointSpec.targetsHandOrLibrary]
  have hfromBeq : (evFrom != .battlefield) = true := by
    cases evFrom with
    | battlefield => exact absurd rfl hfromNe
    | _ => rfl
  have htrig :
      post.evalTriggerPred src srcCtrl (findTriggerEventObj post after)
        ObjectPred.outlaw none matchCtx? = false := by
    rw [Game.evalTriggerPred_outlaw post src srcCtrl _ none matchCtx?, hnoOutlaw]
  unfold matchZoneAndResourcePattern
  have hnone :
      matchZoneChangeOne pre post post src srcCtrl grouping
        (.zoneChange ObjectPred.outlaw .any .battlefield verb? actor? causedBy? enteredTapped?)
        ObjectPred.outlaw .any .battlefield verb? actor? causedBy? enteredTapped?
        matchCtx? 0 e = none := by
    unfold matchZoneChangeOne
    rw [hmoved]
    dsimp only
    simp only [hfromBeq, hnoLb, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · simp [htrig]
      · rfl
    · rfl
  have hrange1 : ∀ (f : Nat → Array TriggerMatchPayload → Id (ForInStep (Array TriggerMatchPayload))),
      forIn (m := Id) [:1] #[] f =
        match f 0 #[] with | .yield a => a | .done a => a := by
    intro f
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    cases h : f 0 #[] <;> simp [List.range'_succ, List.forIn_cons, h, bind, pure]
  simp only [Id.run, Array.size_singleton, bind, pure]
  rw [hrange1]
  simp [hnone]

/-- CR 603.6a / CR 700.12 (*Vial Smasher, Gleeful Grenadier*): Soundness converse — any trigger
hit produced by an enters-the-battlefield outlaw trigger on a singleton `.moved` event entering
the battlefield must be an outlaw in `post` (covering e.g. OTJ Ruling 10640 where *Laughing Jasper
Flint*'s static Mercenary grant applies as the creature enters). -/
theorem matchZoneAndResourcePattern_entersOutlaw_singleton_hit_implies_outlaw
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool)
    (hmoved : e.change = .rules (.zone (.moved before after evFrom .battlefield evVerb
      evActor entersWith libPos meldSec)))
    (hfromNe : evFrom ≠ .battlefield)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (verb? : Option ZoneVerb) (actor? causedBy? : Option PlayerFilter)
    (enteredTapped? : Option Bool) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hverbNotSac : verb? ≠ some .sacrifice)
    (hne :
      matchZoneAndResourcePattern pre post #[e] post src srcCtrl grouping
        (.zoneChange ObjectPred.outlaw .any .battlefield verb? actor? causedBy? enteredTapped?)
        limit matchCtx? ≠ #[]) :
    (post.subtypes (findTriggerEventObj post after)).any CardSubtype.isOutlawSubtype = true := by
  cases hres :
      (post.subtypes (findTriggerEventObj post after)).any CardSubtype.isOutlawSubtype with
  | true => rfl
  | false =>
    exact absurd (matchZoneAndResourcePattern_entersOutlaw_singleton_nonOutlaw_empty pre post e
      before after evFrom evVerb evActor entersWith libPos meldSec hmoved hfromNe src srcCtrl
      grouping verb? actor? causedBy? enteredTapped? limit matchCtx? hverbNotSac hres) hne

/-- CR 603.10a / CR 700.4 / CR 700.12 (*Rakish Crew*, OTJ Ruling 10726): A permanent that was NOT
an outlaw in look-back state `pre` when it died (moved from `.battlefield` to `.graveyard p`)
never triggers a dies-outlaw trigger (`.zoneChange ObjectPred.outlaw .battlefield .graveyard ...`). -/
theorem matchZoneAndResourcePattern_diesOutlaw_singleton_nonOutlaw_empty
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (before after : EventObject) (gyOwner : PlayerId) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool)
    (hdies : e.change = .rules (.zone (.moved before after .battlefield (.graveyard gyOwner)
      evVerb evActor entersWith libPos meldSec)))
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (verb? : Option ZoneVerb) (actor? causedBy? : Option PlayerFilter)
    (enteredTapped? : Option Bool) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hnoOutlawPre :
      (pre.subtypes (findTriggerEventObj pre before)).any CardSubtype.isOutlawSubtype = false) :
    matchZoneAndResourcePattern pre post #[e] pre src srcCtrl grouping
      (.zoneChange ObjectPred.outlaw .battlefield .graveyard verb? actor? causedBy? enteredTapped?)
      limit matchCtx? = #[] := by
  have hlb :
      (TriggerPattern.zoneChange ObjectPred.outlaw .battlefield .graveyard
        verb? actor? causedBy? enteredTapped?).usesLookBack = true := by
    have hbf : ZoneEndpointSpec.battlefield.isBattlefieldOnly = true := by
      unfold ZoneEndpointSpec.battlefield ZoneEndpointSpec.ofZone ZoneEndpointSpec.isBattlefieldOnly
      simp; decide
    have hgy : ZoneEndpointSpec.graveyard.isBattlefieldOnly = false := by
      unfold ZoneEndpointSpec.graveyard ZoneEndpointSpec.ofZone ZoneEndpointSpec.isBattlefieldOnly
      rw [Bool.and_eq_false_iff]; right
      rw [Array.all_eq_false]; exact ⟨0, by simp, by decide⟩
    unfold TriggerPattern.usesLookBack
    simp [hbf, hgy]
  have htrig :
      pre.evalTriggerPred src srcCtrl (findTriggerEventObj pre before)
        ObjectPred.outlaw none matchCtx? = false := by
    rw [Game.evalTriggerPred_outlaw pre src srcCtrl _ none matchCtx?, hnoOutlawPre]
  unfold matchZoneAndResourcePattern
  have hnone :
      matchZoneChangeOne pre post pre src srcCtrl grouping
        (.zoneChange ObjectPred.outlaw .battlefield .graveyard verb? actor? causedBy? enteredTapped?)
        ObjectPred.outlaw .battlefield .graveyard verb? actor? causedBy? enteredTapped?
        matchCtx? 0 e = none := by
    unfold matchZoneChangeOne
    rw [hdies]
    dsimp only
    simp only [hlb, ↓reduceIte]
    split
    · split
      · simp [htrig]
      · rfl
    · rfl
  have hrange1 : ∀ (f : Nat → Array TriggerMatchPayload → Id (ForInStep (Array TriggerMatchPayload))),
      forIn (m := Id) [:1] #[] f =
        match f 0 #[] with | .yield a => a | .done a => a := by
    intro f
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    cases h : f 0 #[] <;> simp [List.range'_succ, List.forIn_cons, h, bind, pure]
  simp only [Id.run, Array.size_singleton, bind, pure]
  rw [hrange1]
  simp [hnone]

/-- CR 603.10a / CR 700.4 / CR 700.12 (*Rakish Crew*, OTJ Ruling 10726): Soundness converse — any
trigger hit produced by a dies-outlaw trigger on a singleton `.moved` event from `.battlefield` to
`.graveyard` must have been an outlaw in `pre` look-back state (as it last existed on the
battlefield). -/
theorem matchZoneAndResourcePattern_diesOutlaw_singleton_hit_implies_pre_outlaw
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (before after : EventObject) (gyOwner : PlayerId) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool)
    (hdies : e.change = .rules (.zone (.moved before after .battlefield (.graveyard gyOwner)
      evVerb evActor entersWith libPos meldSec)))
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (verb? : Option ZoneVerb) (actor? causedBy? : Option PlayerFilter)
    (enteredTapped? : Option Bool) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hne :
      matchZoneAndResourcePattern pre post #[e] pre src srcCtrl grouping
        (.zoneChange ObjectPred.outlaw .battlefield .graveyard verb? actor? causedBy? enteredTapped?)
        limit matchCtx? ≠ #[]) :
    (pre.subtypes (findTriggerEventObj pre before)).any CardSubtype.isOutlawSubtype = true := by
  cases hres :
      (pre.subtypes (findTriggerEventObj pre before)).any CardSubtype.isOutlawSubtype with
  | true => rfl
  | false =>
    exact absurd (matchZoneAndResourcePattern_diesOutlaw_singleton_nonOutlaw_empty pre post e
      before after gyOwner evVerb evActor entersWith libPos meldSec hdies src srcCtrl grouping
      verb? actor? causedBy? enteredTapped? limit matchCtx? hres) hne

end Game
end Mtg.Engine
