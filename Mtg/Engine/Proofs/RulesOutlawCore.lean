import Lean.Elab.Tactic.Basic
import Mtg.Engine.Card.ExprTraverse
import Mtg.Engine.Game.Layers.EvalExpr
import Mtg.Engine.Game.Layers.Layer5
import Mtg.Engine.Game.Layers.Layer6Helpers
import Mtg.Engine.Game.Layers.Layer7
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Game.EvalExpr
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.CardAstExprTransform
import Mtg.Engine.Proofs.CardAstTextChange
import Mtg.Engine.Proofs.RulesChangeling

/-!
# CR 700.12 "Outlaw" Core Formal Proofs (`Mtg.Engine.Proofs.RulesOutlawCore`)

Non-precompiled `Mtg.Engine.GameCore`-tier kernel-checked proof suite covering
**CR 700.12** (*"The term outlaw refers to an object that has the Assassin,
Mercenary, Pirate, Rogue, and/or Warlock creature types."*) and **CR 700.12a**
(*"Some cards refer to outlaws that a player controls. Only outlaw permanents
are considered for these effects unless otherwise specified."*) across Card AST,
CR 205.3d/m & CR 308.2 creature-subtype correlation, non-creature-type exclusion
(OTJ Gatherer Ruling 10658), Layer-3 text-change invariance (CR 612.2), CR 106.6
outlaw mana restrictions, Layer-4 type modification & Changeling (CR 702.73a)
interaction, `EvalExpr` live/LKI/all-zone evaluation & CR 700.12a battlefield-only
permanent scope, Layer 5–7 static/trigger evaluators, CR 708.2a face-down masking,
and `Game.snapshot` live-vs-LKI consistency (OTJ Gatherer Ruling 10726):

- **CR 700.12 / CR 205.3d,m / CR 308.2 / CR 612.2 / CR 106.6 (AST, Five Outlaw Subtypes,
  Non-Creature-Type Exclusion, Fold/Transform, Layer-3 Text Changes & Mana Predicates)**:
  - `ObjectPred.outlaw_eq`, `CardSubtype.isOutlawSubtype_iff`,
    `CardSubtype.{assassin,mercenary,pirate,rogue,warlock}_englishName`,
    `CardSubtype.{assassin,mercenary,pirate,rogue,warlock}_valid`,
    `CardSubtype.{assassin,mercenary,pirate,rogue,warlock}_kind`,
    `CardSubtype.{assassin,mercenary,pirate,rogue,warlock}_isCreatureType`,
    `CardSubtype.{assassin,mercenary,pirate,rogue,warlock}_isNoncreature`,
    `CardSubtype.{assassin,mercenary,pirate,rogue,warlock}_isBasicLandType`,
    `CardSubtype.{assassin,mercenary,pirate,rogue,warlock}_isCorrelatedWith`,
    `CardSubtype.{assassin,mercenary,pirate,rogue,warlock}_mem_allCreatureSubtypes`,
    `CardSubtype.outlaw_subtypes_not_mem_landSubtypes`,
    `CardSubtype.outlaw_subtypes_pairwise_distinct`,
    `CardSubtype.isCanonicalName_outlaw_false`,
    `CardSubtype.isCanonicalName_outlaw_lower_false`,
    `CardSubtype.ofName?_outlaw_none`, `CardSubtype.ofName?_outlaw_lower_none`,
    `CardSubtype.ofOracle?_outlaw_none`, `CardSubtype.ofOracle?_outlaw_lower_none`,
    `CardSubtype.ofOracle?_outlaws_none`, `CardSubtype.ofOracle?_outlaws_lower_none`,
    `CardSubtype.no_valid_subtype_named_outlaw`,
    `CardSubtype.no_creature_subtype_named_outlaw`,
    `HasTextChange.applyTextChanges_empty_outlaw`,
    `HasTextChange.applyTextChanges_empty_not_outlaw`,
    `HasTextChange.applyTextChanges_empty_manaObjectPred_isOutlaw`,
    `TextChange.applySubtype_replaceColorWord_preserves_isOutlawSubtype`,
    `TextChange.applySubtype_replaceCreatureType_outlaw_to_nonOutlaw`,
    `TextChange.applySubtype_replaceCreatureType_nonOutlaw_to_outlaw`,
    `TextChange.applySubtype_colorWords_preserves_outlaw`,
    `default_foldObjectPred_outlaw`, `id_mapObjectPred_outlaw`,
    `ManaObjectPred.resolveChosenSubtype_isOutlaw`,
    `ManaObjectPred.satisfies_isOutlaw`,
    `ManaObjectPred.satisfies_isOutlaw_of_{assassin,mercenary,pirate,rogue,warlock}`,
    `ManaObjectPred.satisfies_isOutlaw_empty`,
    `ManaObjectPred.satisfies_isOutlaw_false_of_none`,
    `ManaObjectPred.satisfies_not_isOutlaw`,
    `ManaAbilityPred.satisfies_sourceMatches_isOutlaw`,
    `ManaSpendRestriction.allows_onlyForSpells_isOutlaw`,
    `ManaSpendRestriction.allows_onlyForSpellsOrAbilities_isOutlaw`,
    `ManaSpendRestriction.allows_cantSpendOnSpells_isOutlaw`,
    `ManaSpendRestriction.allows_onlyForSpells_isOutlaw_empty_subtypes_false`.
- **CR 700.12 / CR 205.1a / CR 205.3d,m / CR 308.2 / CR 613.1d / CR 702.73a (Layer 4
  `TypeSetMod.apply`, `evalObjPredL4`, Changeling & Non-Creature/Non-Kindred Exclusion)**:
  - `TypeSetMod.apply_add_adds_outlaw_subtype`,
    `TypeSetMod.apply_set_nonCreature_nonKindred_strips_outlaw`,
    `TypeSetMod.apply_add_removeCreature_nonKindred_strips_outlaw`,
    `TypeSetMod.apply_removeAllCreatureTypes_strips_outlaw`,
    `TypeSetMod.apply_add_removeAllLandTypes_preserves_outlaw`,
    `Game.evalObjPredL4_outlaw`, `Game.evalObjPredL4_not_outlaw`,
    `Game.evalObjPredL4_outlaw_of_creature_sub`,
    `Game.evalObjPredL4_outlaw_of_kindred_sub`,
    `Game.evalObjPredL4_outlaw_false_of_nonCreature_nonKindred`,
    `Game.evalObjPredL4_outlaw_false_of_none`,
    `Game.evalLayer4NonBattlefield_outlaw_of_changeling`,
    `Game.evalLayer4NonBattlefield_nonCreature_nonKindred_no_outlaw`,
    `Game.evalLayer4Full_battlefield_outlaw_of_changeling_clean`,
    `Game.evalLayer4Full_battlefield_changeling_outlaw_survives_layer6_removal`,
    `Game.evalLayer4Full_battlefield_nonCreature_nonKindred_no_outlaw`.
- **CR 700.12 & CR 700.12a / CR 109.1 / CR 400.1 / CR 608.2h / CR 613.1 (Unified
  `EvalExpr.evalObjectPredWith` & CR 700.12a Battlefield-Only Controlled Outlaws)**:
  - `EvalExpr.evalObjectPredFuel_outlaw`, `EvalExpr.evalObjectPredWith_outlaw`,
    `EvalExpr.evalObjectPredWith_outlaw_ops_indep`,
    `EvalExpr.evalObjectPredWith_live_outlaw`,
    `EvalExpr.evalObjectPredWith_live_outlaw_no_lookBack`,
    `EvalExpr.evalObjectPredWith_lki_outlaw`,
    `EvalExpr.evalObjectPredWith_not_outlaw`,
    `EvalExpr.evalObjectPredWith_live_not_outlaw`,
    `EvalExpr.evalObjectPredWith_lki_not_outlaw`,
    `EvalExpr.evalObjectPredWith_outlaw_of_{assassin,mercenary,pirate,rogue,warlock}`,
    `EvalExpr.evalObjectPredWith_outlaw_false_of_none`,
    `EvalExpr.evalObjectPredWith_nonOutlaw_creature`,
    `EvalExpr.evalObjectPredWith_outlaw_creature`,
    `EvalExpr.evalObjectPredWith_outlaw_spell`,
    `EvalExpr.evalObjectPredWith_outlaw_controlledBy_you`,
    `EvalExpr.evalObjectPredWith_live_lkiSnapshot_outlaw`,
    `EvalExpr.evalObjectsWith_outlawsYouControl_eq`,
    `EvalExpr.evalObjectsWith_outlawsYouControl_mem_iff`,
    `EvalExpr.evalObjectsWith_outlawsYouControl_only_battlefield_permanents`,
    `EvalExpr.evalObjectsWith_outlawsYouControl_includes_kindred_permanent`,
    `EvalExpr.evalObjectsWith_outlawsYouControl_size_le_battlefield`.
- **CR 700.12 / CR 604 / CR 613.1e–g (Layer 5–7 Static/Trigger Evaluators)**:
  - `EvalExpr.evalObjectPred_outlaw`, `EvalExpr.evalObjectPred_live_outlaw`,
    `EvalExpr.evalObjectPred_lki_outlaw`, `EvalExpr.evalObjectPred_not_outlaw`,
    `Game.evalStaticPredCore_outlaw`, `Game.evalStaticPredL5_outlaw`,
    `Game.evalStaticPredFull_outlaw`, `Game.evalTriggerPred_outlaw`,
    `Game.evalTriggerPred_not_outlaw`,
    `Game.evalStaticPredMaybeTargetKw_outlaw`,
    `Game.evalStaticPredMaybeTargetKw_not_outlaw`.
- **CR 700.12 / CR 708.2a / CR 608.2h (Face-Down Masking & `Game.snapshot` LKI Agreement)**:
  - `Game.copiableValues_faceDownMasked_not_outlaw`,
    `Game.baseCard_faceDownMasked_not_outlaw`,
    `Game.evalLayer4NonBattlefield_faceDownMasked_not_outlaw`,
    `Game.evalLayer4Full_battlefield_faceDown_clean_not_outlaw`,
    `Game.evalObjectPredWith_lki_snapshot_outlaw`,
    `Game.evalObjectPredWith_lki_snapshot_eq_live_lkiSnapshot_outlaw`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqCardTypeOut : LawfulBEq CardType where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqCardSubtypeOut : LawfulBEq CardSubtype where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i id1 id2
    change (id1 == id2) = true at h
    exact congrArg CardSubtype.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk id => exact beq_self_eq_true id

private local instance instLawfulBEqSubtypeCategoryOut : LawfulBEq SubtypeCategory where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private theorem array_any_iff_exists_mem {α : Type} {xs : Array α} {p : α → Bool} :
    xs.any p = true ↔ ∃ x ∈ xs, p x = true := by
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hp⟩
    exact ⟨xs[i], Array.getElem_mem hi, hp⟩
  · rintro ⟨x, hx, hp⟩
    rcases Array.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    exact ⟨i, hi, hp⟩

/-! ### 1. CR 700.12 AST, Five Outlaw Subtypes, Non-Creature-Type Exclusion,
Layer-3 `HasTextChange` & CR 106.6 Outlaw Mana Predicates -/

namespace ObjectPred

/-- CR 700.12: `ObjectPred.outlaw` is the canonical `ObjectCategory.outlaw` predicate. -/
theorem outlaw_eq : ObjectPred.outlaw = .isKind .outlaw := rfl

end ObjectPred

namespace CardSubtype

/-- Canonical CR 700.12 outlaw-subtype predicate: true iff `s` is Assassin, Mercenary, Pirate,
Rogue, or Warlock. -/
def isOutlawSubtype (s : CardSubtype) : Bool :=
  s == .assassin || s == .mercenary || s == .pirate || s == .rogue || s == .warlock

theorem isOutlawSubtype_iff (s : CardSubtype) :
    s.isOutlawSubtype = true ↔
      s = .assassin ∨ s = .mercenary ∨ s = .pirate ∨ s = .rogue ∨ s = .warlock := by
  unfold isOutlawSubtype
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem assassin_isOutlawSubtype : CardSubtype.assassin.isOutlawSubtype = true := by
  unfold isOutlawSubtype; simp

theorem mercenary_isOutlawSubtype : CardSubtype.mercenary.isOutlawSubtype = true := by
  unfold isOutlawSubtype; simp

theorem pirate_isOutlawSubtype : CardSubtype.pirate.isOutlawSubtype = true := by
  unfold isOutlawSubtype; simp

theorem rogue_isOutlawSubtype : CardSubtype.rogue.isOutlawSubtype = true := by
  unfold isOutlawSubtype; simp

theorem warlock_isOutlawSubtype : CardSubtype.warlock.isOutlawSubtype = true := by
  unfold isOutlawSubtype; simp

theorem assassin_englishName : CardSubtype.assassin.englishName = "Assassin" := by
  unfold assassin; exact ofName_englishName "Assassin" _

theorem mercenary_englishName : CardSubtype.mercenary.englishName = "Mercenary" := by
  unfold mercenary; exact ofName_englishName "Mercenary" _

theorem pirate_englishName : CardSubtype.pirate.englishName = "Pirate" := by
  unfold pirate; exact ofName_englishName "Pirate" _

theorem rogue_englishName : CardSubtype.rogue.englishName = "Rogue" := by
  unfold rogue; exact ofName_englishName "Rogue" _

theorem warlock_englishName : CardSubtype.warlock.englishName = "Warlock" := by
  unfold warlock; exact ofName_englishName "Warlock" _

theorem assassin_valid : CardSubtype.assassin.Valid := by
  unfold assassin; exact ofName_valid "Assassin" _

theorem mercenary_valid : CardSubtype.mercenary.Valid := by
  unfold mercenary; exact ofName_valid "Mercenary" _

theorem pirate_valid : CardSubtype.pirate.Valid := by
  unfold pirate; exact ofName_valid "Pirate" _

theorem rogue_valid : CardSubtype.rogue.Valid := by
  unfold rogue; exact ofName_valid "Rogue" _

theorem warlock_valid : CardSubtype.warlock.Valid := by
  unfold warlock; exact ofName_valid "Warlock" _

private theorem creature_kind_of_name (s : CardSubtype) (nm : String)
    (hv : s.Valid) (hname : s.englishName = nm)
    (hnotArt : nm ∉ artifactTypes) (hnotEnch : nm ∉ enchantmentTypes)
    (hnotLand : nm ∉ landTypes) (hnotPw : nm ∉ planeswalkerTypes)
    (hnotSpell : nm ∉ spellTypes) (hnotPl : nm ∉ planarTypes)
    (hnotDung : nm ∉ dungeonTypes) (hnotBat : nm ∉ battleTypes)
    (hnotConsp : nm ∉ conspiracyTypes) :
    s.kind = .creature := by
  have hentName : (s.entry hv).name = nm := by
    unfold englishName at hname
    simp only [hv, ↓reduceDIte] at hname
    exact hname
  have hmem : s.entry hv ∈ subtypeEntries := Array.getElem_mem hv
  rcases mem_subtypeEntries_kind hmem with ⟨names, hgrp, hin⟩
  rw [hentName] at hin
  unfold kind
  simp only [hv, ↓reduceDIte]
  unfold subtypeGroups at hgrp
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hgrp
  rcases hgrp with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ |
    ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · exact absurd hin hnotArt
  · exact absurd hin hnotEnch
  · exact absurd hin hnotLand
  · exact absurd hin hnotPw
  · exact absurd hin hnotSpell
  · exact hk
  · exact absurd hin hnotPl
  · exact absurd hin hnotDung
  · exact absurd hin hnotBat
  · exact absurd hin hnotConsp

/-- CR 205.3m / CR 700.12: `Assassin` is a creature subtype. -/
theorem assassin_kind : CardSubtype.assassin.kind = .creature :=
  creature_kind_of_name .assassin "Assassin" assassin_valid assassin_englishName
    (by decide) (by decide) (by decide)
    (by simp only [planeswalkerTypes, List.mem_append]; rintro ((h | h) | h) <;> exact absurd h (by decide))
    (by decide)
    (by simp only [planarTypes, List.mem_append]; rintro ((h | h) | h) <;> exact absurd h (by decide))
    (by decide) (by decide) (by decide)

/-- CR 205.3m / CR 700.12: `Mercenary` is a creature subtype. -/
theorem mercenary_kind : CardSubtype.mercenary.kind = .creature :=
  creature_kind_of_name .mercenary "Mercenary" mercenary_valid mercenary_englishName
    (by decide) (by decide) (by decide)
    (by simp only [planeswalkerTypes, List.mem_append]; rintro ((h | h) | h) <;> exact absurd h (by decide))
    (by decide)
    (by simp only [planarTypes, List.mem_append]; rintro ((h | h) | h) <;> exact absurd h (by decide))
    (by decide) (by decide) (by decide)

/-- CR 205.3m / CR 700.12: `Pirate` is a creature subtype. -/
theorem pirate_kind : CardSubtype.pirate.kind = .creature :=
  creature_kind_of_name .pirate "Pirate" pirate_valid pirate_englishName
    (by decide) (by decide) (by decide)
    (by simp only [planeswalkerTypes, List.mem_append]; rintro ((h | h) | h) <;> exact absurd h (by decide))
    (by decide)
    (by simp only [planarTypes, List.mem_append]; rintro ((h | h) | h) <;> exact absurd h (by decide))
    (by decide) (by decide) (by decide)

/-- CR 205.3m / CR 700.12: `Rogue` is a creature subtype. -/
theorem rogue_kind : CardSubtype.rogue.kind = .creature :=
  creature_kind_of_name .rogue "Rogue" rogue_valid rogue_englishName
    (by decide) (by decide) (by decide)
    (by simp only [planeswalkerTypes, List.mem_append]; rintro ((h | h) | h) <;> exact absurd h (by decide))
    (by decide)
    (by simp only [planarTypes, List.mem_append]; rintro ((h | h) | h) <;> exact absurd h (by decide))
    (by decide) (by decide) (by decide)

/-- CR 205.3m / CR 700.12: `Warlock` is a creature subtype. -/
theorem warlock_kind : CardSubtype.warlock.kind = .creature :=
  creature_kind_of_name .warlock "Warlock" warlock_valid warlock_englishName
    (by decide) (by decide) (by decide)
    (by simp only [planeswalkerTypes, List.mem_append]; rintro ((h | h) | h) <;> exact absurd h (by decide))
    (by decide)
    (by simp only [planarTypes, List.mem_append]; rintro ((h | h) | h) <;> exact absurd h (by decide))
    (by decide) (by decide) (by decide)

/-- CR 205.3m / CR 700.12: Every outlaw subtype has `kind = .creature`. -/
theorem kind_eq_creature_of_isOutlawSubtype {s : CardSubtype} (h : s.isOutlawSubtype = true) :
    s.kind = .creature := by
  rcases (isOutlawSubtype_iff s).mp h with rfl | rfl | rfl | rfl | rfl
  · exact assassin_kind
  · exact mercenary_kind
  · exact pirate_kind
  · exact rogue_kind
  · exact warlock_kind

/-- CR 205.3m / CR 700.12: Every outlaw subtype is valid (`s.Valid`). -/
theorem valid_of_isOutlawSubtype {s : CardSubtype} (h : s.isOutlawSubtype = true) : s.Valid := by
  rcases (isOutlawSubtype_iff s).mp h with rfl | rfl | rfl | rfl | rfl
  · exact assassin_valid
  · exact mercenary_valid
  · exact pirate_valid
  · exact rogue_valid
  · exact warlock_valid

theorem assassin_isCreatureType : CardSubtype.assassin.isCreatureType = true := by
  unfold isCreatureType; rw [assassin_kind]; decide

theorem mercenary_isCreatureType : CardSubtype.mercenary.isCreatureType = true := by
  unfold isCreatureType; rw [mercenary_kind]; decide

theorem pirate_isCreatureType : CardSubtype.pirate.isCreatureType = true := by
  unfold isCreatureType; rw [pirate_kind]; decide

theorem rogue_isCreatureType : CardSubtype.rogue.isCreatureType = true := by
  unfold isCreatureType; rw [rogue_kind]; decide

theorem warlock_isCreatureType : CardSubtype.warlock.isCreatureType = true := by
  unfold isCreatureType; rw [warlock_kind]; decide

theorem isCreatureType_of_isOutlawSubtype {s : CardSubtype} (h : s.isOutlawSubtype = true) :
    s.isCreatureType = true := by
  unfold isCreatureType; rw [kind_eq_creature_of_isOutlawSubtype h]; decide

theorem assassin_isNoncreature : CardSubtype.assassin.isNoncreature = false := by
  unfold isNoncreature; rw [assassin_kind]; decide

theorem mercenary_isNoncreature : CardSubtype.mercenary.isNoncreature = false := by
  unfold isNoncreature; rw [mercenary_kind]; decide

theorem pirate_isNoncreature : CardSubtype.pirate.isNoncreature = false := by
  unfold isNoncreature; rw [pirate_kind]; decide

theorem rogue_isNoncreature : CardSubtype.rogue.isNoncreature = false := by
  unfold isNoncreature; rw [rogue_kind]; decide

theorem warlock_isNoncreature : CardSubtype.warlock.isNoncreature = false := by
  unfold isNoncreature; rw [warlock_kind]; decide

theorem isNoncreature_of_isOutlawSubtype {s : CardSubtype} (h : s.isOutlawSubtype = true) :
    s.isNoncreature = false := by
  unfold isNoncreature; rw [kind_eq_creature_of_isOutlawSubtype h]; decide

private theorem ne_of_englishName_ne {a b : CardSubtype} (h : a.englishName ≠ b.englishName) :
    a ≠ b := fun heq => h (congrArg englishName heq)

private theorem plains_englishName : CardSubtype.plains.englishName = "Plains" := by
  unfold plains; exact ofName_englishName "Plains" _

private theorem island_englishName : CardSubtype.island.englishName = "Island" := by
  unfold island; exact ofName_englishName "Island" _

private theorem swamp_englishName : CardSubtype.swamp.englishName = "Swamp" := by
  unfold swamp; exact ofName_englishName "Swamp" _

private theorem mountain_englishName : CardSubtype.mountain.englishName = "Mountain" := by
  unfold mountain; exact ofName_englishName "Mountain" _

private theorem forest_englishName : CardSubtype.forest.englishName = "Forest" := by
  unfold forest; exact ofName_englishName "Forest" _

private theorem isBasicLandType_false_of_name {s : CardSubtype} {nm : String}
    (hnm : s.englishName = nm)
    (h1 : nm ≠ "Plains") (h2 : nm ≠ "Island") (h3 : nm ≠ "Swamp")
    (h4 : nm ≠ "Mountain") (h5 : nm ≠ "Forest") :
    s.isBasicLandType = false := by
  unfold isBasicLandType basicLandManaColor?
  have hp : (s == plains) = false := beq_false_of_ne (ne_of_englishName_ne (by
    rw [hnm, plains_englishName]; exact h1))
  have hi : (s == island) = false := beq_false_of_ne (ne_of_englishName_ne (by
    rw [hnm, island_englishName]; exact h2))
  have hs : (s == swamp) = false := beq_false_of_ne (ne_of_englishName_ne (by
    rw [hnm, swamp_englishName]; exact h3))
  have hm : (s == mountain) = false := beq_false_of_ne (ne_of_englishName_ne (by
    rw [hnm, mountain_englishName]; exact h4))
  have hf : (s == forest) = false := beq_false_of_ne (ne_of_englishName_ne (by
    rw [hnm, forest_englishName]; exact h5))
  simp [hp, hi, hs, hm, hf]

theorem assassin_isBasicLandType : CardSubtype.assassin.isBasicLandType = false :=
  isBasicLandType_false_of_name assassin_englishName
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem mercenary_isBasicLandType : CardSubtype.mercenary.isBasicLandType = false :=
  isBasicLandType_false_of_name mercenary_englishName
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pirate_isBasicLandType : CardSubtype.pirate.isBasicLandType = false :=
  isBasicLandType_false_of_name pirate_englishName
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem rogue_isBasicLandType : CardSubtype.rogue.isBasicLandType = false :=
  isBasicLandType_false_of_name rogue_englishName
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem warlock_isBasicLandType : CardSubtype.warlock.isBasicLandType = false :=
  isBasicLandType_false_of_name warlock_englishName
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- CR 205.3d / CR 205.3m / CR 308.2 / CR 700.12: Every outlaw subtype is correlated with a
card-type list iff that list contains `CardType.creature` or `CardType.kindred`. -/
theorem isCorrelatedWith_of_isOutlawSubtype (ts : Array CardType) {s : CardSubtype}
    (h : s.isOutlawSubtype = true) :
    CardSubtype.isCorrelatedWith ts s = (ts.contains .creature || ts.contains .kindred) := by
  unfold CardSubtype.isCorrelatedWith
  rw [kind_eq_creature_of_isOutlawSubtype h]

theorem assassin_isCorrelatedWith (ts : Array CardType) :
    CardSubtype.isCorrelatedWith ts .assassin = (ts.contains .creature || ts.contains .kindred) :=
  isCorrelatedWith_of_isOutlawSubtype ts assassin_isOutlawSubtype

theorem mercenary_isCorrelatedWith (ts : Array CardType) :
    CardSubtype.isCorrelatedWith ts .mercenary = (ts.contains .creature || ts.contains .kindred) :=
  isCorrelatedWith_of_isOutlawSubtype ts mercenary_isOutlawSubtype

theorem pirate_isCorrelatedWith (ts : Array CardType) :
    CardSubtype.isCorrelatedWith ts .pirate = (ts.contains .creature || ts.contains .kindred) :=
  isCorrelatedWith_of_isOutlawSubtype ts pirate_isOutlawSubtype

theorem rogue_isCorrelatedWith (ts : Array CardType) :
    CardSubtype.isCorrelatedWith ts .rogue = (ts.contains .creature || ts.contains .kindred) :=
  isCorrelatedWith_of_isOutlawSubtype ts rogue_isOutlawSubtype

theorem warlock_isCorrelatedWith (ts : Array CardType) :
    CardSubtype.isCorrelatedWith ts .warlock = (ts.contains .creature || ts.contains .kindred) :=
  isCorrelatedWith_of_isOutlawSubtype ts warlock_isOutlawSubtype

/-- CR 205.3m / CR 702.73a / CR 700.12: Every outlaw subtype belongs to
`CardSubtype.allCreatureSubtypes`, so Changeling creatures and Changeling Kindred objects
have all five outlaw creature types. -/
theorem mem_allCreatureSubtypes_of_isOutlawSubtype {s : CardSubtype}
    (h : s.isOutlawSubtype = true) : s ∈ CardSubtype.allCreatureSubtypes :=
  (mem_allCreatureSubtypes_iff s).mpr ⟨valid_of_isOutlawSubtype h, isCreatureType_of_isOutlawSubtype h⟩

theorem assassin_mem_allCreatureSubtypes : CardSubtype.assassin ∈ CardSubtype.allCreatureSubtypes :=
  mem_allCreatureSubtypes_of_isOutlawSubtype assassin_isOutlawSubtype

theorem mercenary_mem_allCreatureSubtypes : CardSubtype.mercenary ∈ CardSubtype.allCreatureSubtypes :=
  mem_allCreatureSubtypes_of_isOutlawSubtype mercenary_isOutlawSubtype

theorem pirate_mem_allCreatureSubtypes : CardSubtype.pirate ∈ CardSubtype.allCreatureSubtypes :=
  mem_allCreatureSubtypes_of_isOutlawSubtype pirate_isOutlawSubtype

theorem rogue_mem_allCreatureSubtypes : CardSubtype.rogue ∈ CardSubtype.allCreatureSubtypes :=
  mem_allCreatureSubtypes_of_isOutlawSubtype rogue_isOutlawSubtype

theorem warlock_mem_allCreatureSubtypes : CardSubtype.warlock ∈ CardSubtype.allCreatureSubtypes :=
  mem_allCreatureSubtypes_of_isOutlawSubtype warlock_isOutlawSubtype

/-- CR 205.3i / CR 700.12: No outlaw subtype belongs to `allLandSubtypes`,
`allNonbasicLandSubtypes`, or `basicLandSubtypes`. -/
theorem outlaw_subtypes_not_mem_landSubtypes {s : CardSubtype} (h : s.isOutlawSubtype = true) :
    s ∉ CardSubtype.allLandSubtypes ∧
    s ∉ CardSubtype.allNonbasicLandSubtypes ∧
    s ∉ CardSubtype.basicLandSubtypes := by
  have hnotLand : s ∉ CardSubtype.allLandSubtypes := by
    intro hmem
    unfold CardSubtype.allLandSubtypes at hmem
    rw [Array.mem_filterMap] at hmem
    rcases hmem with ⟨e, heMem, heCond⟩
    split at heCond
    · rename_i hcond
      have hkind : (e.kind == .land) = true :=
        (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hcond).1).1
      have hsubEq : e.subtype = s := Option.some.inj heCond
      rcases Array.mem_iff_getElem.mp heMem with ⟨i, hi, hget⟩
      have hid : e.subtype.id.toNat = i := by
        rw [← hget]; exact subtypeEntries_id_eq i hi
      have hvalid : e.subtype.Valid := by
        change e.subtype.id.toNat < subtypeEntries.size
        rw [hid]; exact hi
      have hentry : e.subtype.entry hvalid = e := by
        unfold CardSubtype.entry
        simp only [hid]
        exact hget
      have hl : e.subtype.kind = .land := by
        unfold CardSubtype.kind
        simp only [hvalid, ↓reduceDIte, hentry]
        exact beq_iff_eq.mp hkind
      rw [hsubEq, kind_eq_creature_of_isOutlawSubtype h] at hl
      cases hl
    · cases heCond
  have hnotNonbasic : s ∉ CardSubtype.allNonbasicLandSubtypes := by
    intro hmem
    unfold allNonbasicLandSubtypes at hmem
    exact hnotLand (Array.mem_filter.mp hmem).1
  have hnotBasic : s ∉ CardSubtype.basicLandSubtypes := by
    intro hmem
    unfold basicLandSubtypes at hmem
    have hlist : s ∈ [plains, island, swamp, mountain, forest] := Array.mem_toList_iff.mpr hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
    have hbasicName : s.englishName = "Plains" ∨ s.englishName = "Island" ∨
        s.englishName = "Swamp" ∨ s.englishName = "Mountain" ∨ s.englishName = "Forest" := by
      rcases hlist with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl plains_englishName
      · exact Or.inr (Or.inl island_englishName)
      · exact Or.inr (Or.inr (Or.inl swamp_englishName))
      · exact Or.inr (Or.inr (Or.inr (Or.inl mountain_englishName)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr forest_englishName)))
    rcases (isOutlawSubtype_iff s).mp h with rfl | rfl | rfl | rfl | rfl
    · rw [assassin_englishName] at hbasicName
      rcases hbasicName with h' | h' | h' | h' | h' <;> exact absurd h' (by decide)
    · rw [mercenary_englishName] at hbasicName
      rcases hbasicName with h' | h' | h' | h' | h' <;> exact absurd h' (by decide)
    · rw [pirate_englishName] at hbasicName
      rcases hbasicName with h' | h' | h' | h' | h' <;> exact absurd h' (by decide)
    · rw [rogue_englishName] at hbasicName
      rcases hbasicName with h' | h' | h' | h' | h' <;> exact absurd h' (by decide)
    · rw [warlock_englishName] at hbasicName
      rcases hbasicName with h' | h' | h' | h' | h' <;> exact absurd h' (by decide)
  exact ⟨hnotLand, hnotNonbasic, hnotBasic⟩

/-- CR 700.12: The five outlaw creature subtypes are pairwise distinct. -/
theorem outlaw_subtypes_pairwise_distinct :
    ([CardSubtype.assassin, .mercenary, .pirate, .rogue, .warlock] : List CardSubtype).Nodup := by
  have hne : ∀ {a b : CardSubtype}, a.englishName ≠ b.englishName → a ≠ b := ne_of_englishName_ne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]
  refine ⟨⟨hne (by rw [assassin_englishName, mercenary_englishName]; decide),
           hne (by rw [assassin_englishName, pirate_englishName]; decide),
           hne (by rw [assassin_englishName, rogue_englishName]; decide),
           hne (by rw [assassin_englishName, warlock_englishName]; decide)⟩,
          ⟨hne (by rw [mercenary_englishName, pirate_englishName]; decide),
           hne (by rw [mercenary_englishName, rogue_englishName]; decide),
           hne (by rw [mercenary_englishName, warlock_englishName]; decide)⟩,
          ⟨hne (by rw [pirate_englishName, rogue_englishName]; decide),
           hne (by rw [pirate_englishName, warlock_englishName]; decide)⟩,
          hne (by rw [rogue_englishName, warlock_englishName]; decide)⟩

/-! #### Non-Creature-Type Exclusion: "Outlaw" is NOT a Subtype (CR 700.12 / OTJ Ruling 10658) -/

private theorem subtypeByCanonicalKey_entry_key (k : String) (e : SubtypeEntry)
    (h : (subtypeByCanonicalKey.get).get? k = some e) :
    e ∈ subtypeEntries ∧ subtypeKey e.name = k := by
  have hfold : ∀ (l : List SubtypeEntry) (m : Std.HashMap String SubtypeEntry),
      (∀ (k' : String) (v : SubtypeEntry), m[k']? = some v →
        v ∈ subtypeEntries ∧ subtypeKey v.name = k') →
      (∀ x ∈ l, x ∈ subtypeEntries) →
      ∀ (k' : String) (v : SubtypeEntry),
        (l.foldl (fun m e => m.insert (subtypeKey e.name) e) m)[k']? = some v →
        v ∈ subtypeEntries ∧ subtypeKey v.name = k' := by
    intro l
    induction l with
    | nil => intro m hm _ k' v hv; exact hm k' v hv
    | cons x xs ih =>
      intro m hm hl k' v hv
      apply ih _ _ (fun y hy => hl y (List.mem_cons_of_mem x hy)) k' v hv
      intro k'' v'' hv''
      have hx : x ∈ subtypeEntries := hl x List.mem_cons_self
      dsimp only at hv''
      rw [Std.HashMap.getElem?_insert] at hv''
      split at hv''
      · rename_i hkeq
        cases hv''
        exact ⟨hx, beq_iff_eq.mp hkeq⟩
      · exact hm k'' v'' hv''
  have h' : (subtypeEntries.toList.foldl (fun m e => m.insert (subtypeKey e.name) e)
      ({} : Std.HashMap String SubtypeEntry))[k]? = some e := by
    simpa [subtypeByCanonicalKey, Thunk.get, Array.foldl_toList, Std.HashMap.get?_eq_getElem?] using h
  exact hfold subtypeEntries.toList {} (by intro _ _ h0; simp at h0)
    (fun x hx => Array.mem_def.mpr hx) k e h'

local elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let target ← g.getType
  let some (α, lhs, _) := target.eq? | throwError "kernel_rfl expected an equality goal"
  let u ← Lean.Meta.getLevel α
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) α lhs)

private theorem subtypeByKey_entry_key (k : String) (e : SubtypeEntry)
    (h : (subtypeByKey.get).get? k = some e) :
    e ∈ subtypeEntries ∧ (subtypeKey e.name = k ∨ subtypeKey e.plural = k) := by
  have hfold : ∀ (l : List SubtypeEntry) (m : Std.HashMap String SubtypeEntry),
      (∀ (k' : String) (v : SubtypeEntry), m[k']? = some v →
        v ∈ subtypeEntries ∧ (subtypeKey v.name = k' ∨ subtypeKey v.plural = k')) →
      (∀ x ∈ l, x ∈ subtypeEntries) →
      ∀ (k' : String) (v : SubtypeEntry),
        (l.foldl (fun m e =>
          let m := m.insert (subtypeKey e.name) e
          m.insert (subtypeKey e.plural) e) m)[k']? = some v →
        v ∈ subtypeEntries ∧ (subtypeKey v.name = k' ∨ subtypeKey v.plural = k') := by
    intro l
    induction l with
    | nil => intro m hm _ k' v hv; exact hm k' v hv
    | cons x xs ih =>
      intro m hm hl k' v hv
      apply ih _ _ (fun y hy => hl y (List.mem_cons_of_mem x hy)) k' v hv
      intro k'' v'' hv''
      have hx : x ∈ subtypeEntries := hl x List.mem_cons_self
      dsimp only at hv''
      rw [Std.HashMap.getElem?_insert] at hv''
      split at hv''
      · rename_i hkeq
        cases hv''
        exact ⟨hx, Or.inr (beq_iff_eq.mp hkeq)⟩
      · rw [Std.HashMap.getElem?_insert] at hv''
        split at hv''
        · rename_i hkeq
          cases hv''
          exact ⟨hx, Or.inl (beq_iff_eq.mp hkeq)⟩
        · exact hm k'' v'' hv''
  have h' : (subtypeEntries.toList.foldl (fun m e =>
      let m := m.insert (subtypeKey e.name) e
      m.insert (subtypeKey e.plural) e) ({} : Std.HashMap String SubtypeEntry))[k]? = some e := by
    simpa [subtypeByKey, Thunk.get, Array.foldl_toList, Std.HashMap.get?_eq_getElem?] using h
  exact hfold subtypeEntries.toList {} (by intro _ _ h0; simp at h0)
    (fun x hx => Array.mem_def.mpr hx) k e h'

private theorem subtypeByStrippedApostrophe_entry_key (k : String) (e : SubtypeEntry)
    (h : (subtypeByStrippedApostrophe.get).get? k = some e) :
    e ∈ subtypeEntries ∧
      (subtypeKeyStripped e.name = k ∨ subtypeKeyStripped e.plural = k) := by
  have hfold : ∀ (l : List SubtypeEntry) (m : Std.HashMap String SubtypeEntry),
      (∀ (k' : String) (v : SubtypeEntry), m[k']? = some v →
        v ∈ subtypeEntries ∧
          (subtypeKeyStripped v.name = k' ∨ subtypeKeyStripped v.plural = k')) →
      (∀ x ∈ l, x ∈ subtypeEntries) →
      ∀ (k' : String) (v : SubtypeEntry),
        (l.foldl (fun m e =>
          if nameHasApostrophe e.name then
            let m := m.insert (subtypeKeyStripped e.name) e
            m.insert (subtypeKeyStripped e.plural) e
          else m) m)[k']? = some v →
        v ∈ subtypeEntries ∧
          (subtypeKeyStripped v.name = k' ∨ subtypeKeyStripped v.plural = k') := by
    intro l
    induction l with
    | nil => intro m hm _ k' v hv; exact hm k' v hv
    | cons x xs ih =>
      intro m hm hl k' v hv
      apply ih _ _ (fun y hy => hl y (List.mem_cons_of_mem x hy)) k' v hv
      intro k'' v'' hv''
      have hx : x ∈ subtypeEntries := hl x List.mem_cons_self
      dsimp only at hv''
      split at hv''
      · rw [Std.HashMap.getElem?_insert] at hv''
        split at hv''
        · rename_i hkeq
          cases hv''
          exact ⟨hx, Or.inr (beq_iff_eq.mp hkeq)⟩
        · rw [Std.HashMap.getElem?_insert] at hv''
          split at hv''
          · rename_i hkeq
            cases hv''
            exact ⟨hx, Or.inl (beq_iff_eq.mp hkeq)⟩
          · exact hm k'' v'' hv''
      · exact hm k'' v'' hv''
  have h' : (subtypeEntries.toList.foldl (fun m e =>
      if nameHasApostrophe e.name then
        let m := m.insert (subtypeKeyStripped e.name) e
        m.insert (subtypeKeyStripped e.plural) e
      else m) ({} : Std.HashMap String SubtypeEntry))[k]? = some e := by
    simpa [subtypeByStrippedApostrophe, Thunk.get, Array.foldl_toList,
      Std.HashMap.get?_eq_getElem?] using h
  exact hfold subtypeEntries.toList {} (by intro _ _ h0; simp at h0)
    (fun x hx => Array.mem_def.mpr hx) k e h'

private def outlawChars : List Char := ['o', 'u', 't', 'l', 'a', 'w']
private def outlawsChars : List Char := ['o', 'u', 't', 'l', 'a', 'w', 's']

private def notOutlawKeyList (cs : List Char) : Prop :=
  cs ≠ outlawChars ∧ cs ≠ outlawsChars ∧
  cs.filter (· != '\'') ≠ outlawChars ∧ cs.filter (· != '\'') ≠ outlawsChars

private def splitOnSpaceFuel (s : String) (b i : String.Pos.Raw) (r : List String) :
    Nat → List String
  | 0 => r
  | fuel + 1 =>
    if String.Pos.Raw.atEnd s i then
      (String.Pos.Raw.extract s b i :: r).reverse
    else
      if String.Pos.Raw.get s i == ' ' then
        let i' := String.Pos.Raw.next s i
        splitOnSpaceFuel s i' i' (String.Pos.Raw.extract s b (i'.unoffsetBy ⟨1⟩) :: r) fuel
      else
        splitOnSpaceFuel s b (String.Pos.Raw.next s i) r fuel

private theorem next_byteIdx_gt (s : String) (i : String.Pos.Raw) :
    i.byteIdx < (String.Pos.Raw.next s i).byteIdx := by
  unfold String.Pos.Raw.next
  have hpos : 0 < (String.Pos.Raw.get s i).utf8Size := Char.utf8Size_pos _
  change i.byteIdx < i.byteIdx + (String.Pos.Raw.get s i).utf8Size
  omega

private theorem splitOnAux_space_eq (s : String) (b i : String.Pos.Raw) (r : List String)
    (fuel : Nat) (hf : s.utf8ByteSize - i.byteIdx < fuel) :
    s.splitOnAux " " b i 0 r = splitOnSpaceFuel s b i r fuel := by
  induction fuel generalizing b i r with
  | zero => omega
  | succ fuel ih =>
    rw [String.splitOnAux.eq_def]
    unfold splitOnSpaceFuel
    cases hat : String.Pos.Raw.atEnd s i with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsp0 : String.Pos.Raw.get " " 0 = ' ' := by decide
      have hspNext : String.Pos.Raw.next " " 0 = ⟨1⟩ := by decide
      have hspEnd : String.Pos.Raw.atEnd " " ⟨1⟩ = true := by decide
      have hun0 : i.unoffsetBy 0 = i := by
        cases i; simp [String.Pos.Raw.unoffsetBy]
      rw [hsp0]
      have hlt : i.byteIdx < (String.Pos.Raw.next s i).byteIdx := next_byteIdx_gt s i
      have hiLt : i.byteIdx < s.utf8ByteSize := by
        unfold String.Pos.Raw.atEnd at hat
        simp only [decide_eq_false_iff_not, Nat.not_le] at hat
        exact hat
      cases hEq : (String.Pos.Raw.get s i == ' ') with
      | true =>
        simp only [↓reduceIte, hspNext, hspEnd]
        exact ih _ _ _ (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hun0]
        exact ih _ _ _ (by omega)

private theorem splitOn_space_eq (s : String) :
    s.splitOn " " = splitOnSpaceFuel s 0 0 [] (s.utf8ByteSize + 1) := by
  unfold String.splitOn
  have hne : ((" " : String) == "") = false := by decide
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact splitOnAux_space_eq s 0 0 [] (s.utf8ByteSize + 1) (by simp)

private def isNonWsChar (c : Char) : Bool :=
  c != ' ' && c != '\n' && c != '\t'

private def normKeyChar (c : Char) : Char :=
  (if c == '\u2019' || c == '\u2018' then '\'' else c).toLower

private theorem subtypeKey_go_append (xs ys acc : List Char) (sp : Bool) :
    ∃ acc' sp', subtypeKey.go (xs ++ ys) acc sp = subtypeKey.go ys acc' sp' := by
  induction xs generalizing acc sp with
  | nil => exact ⟨acc, sp, rfl⟩
  | cons c rest ih =>
    simp only [List.cons_append]
    conv => enter [1, acc', 1, sp', 1]; unfold subtypeKey.go
    dsimp only
    generalize (if c == '\u2019' || c == '\u2018' then '\'' else c) = c'
    split
    · split
      · exact ih acc true
      · exact ih (' ' :: acc) true
    · exact ih (c'.toLower :: acc) false

private theorem subtypeKey_go_no_ws (cs acc : List Char) (sp : Bool)
    (hnows : ∀ c ∈ cs, isNonWsChar c = true) :
    subtypeKey.go cs acc sp = acc.reverse ++ cs.map normKeyChar := by
  induction cs generalizing acc sp with
  | nil => simp [subtypeKey.go]
  | cons c rest ih =>
    have hc := hnows c List.mem_cons_self
    unfold isNonWsChar at hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    have hnotWs :
        ((if c == '\u2019' || c == '\u2018' then '\'' else c) == ' ' ||
         (if c == '\u2019' || c == '\u2018' then '\'' else c) == '\n' ||
         (if c == '\u2019' || c == '\u2018' then '\'' else c) == '\t') = false := by
      split
      · decide
      · simp [hc.1.1, hc.1.2, hc.2]
    unfold subtypeKey.go
    dsimp only
    rw [hnotWs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih _ false (fun x hx => hnows x (List.mem_cons_of_mem c hx))]
    simp [normKeyChar, List.reverse_cons, List.append_assoc]

private theorem subtypeKey_go_preserves_mem_acc (cs acc : List Char) (sp : Bool)
    {ch : Char} (hmem : ch ∈ acc) :
    ch ∈ subtypeKey.go cs acc sp := by
  induction cs generalizing acc sp with
  | nil => simpa [subtypeKey.go] using hmem
  | cons c rest ih =>
    unfold subtypeKey.go
    dsimp only
    generalize (if c == '\u2019' || c == '\u2018' then '\'' else c) = c'
    split
    · split
      · exact ih acc true hmem
      · exact ih (' ' :: acc) true (List.mem_cons_of_mem _ hmem)
    · exact ih (c'.toLower :: acc) false (List.mem_cons_of_mem _ hmem)

private theorem subtypeKey_go_space_of_nonempty_word (p0 tail : List Char)
    (hne : p0 ≠ []) (hnows : ∀ c ∈ p0, isNonWsChar c = true) :
    ' ' ∈ subtypeKey.go (p0 ++ ' ' :: tail) [] true := by
  have hstep : ∀ (xs acc : List Char) (sp : Bool),
      (∀ c ∈ xs, isNonWsChar c = true) →
      (xs ≠ [] ∨ (sp = false ∧ acc ≠ [])) →
      ' ' ∈ subtypeKey.go (xs ++ ' ' :: tail) acc sp := by
    intro xs
    induction xs with
    | nil =>
      intro acc sp _ hcond
      rcases hcond with hnil | ⟨hsp, hacc⟩
      · exact absurd rfl hnil
      · simp only [List.nil_append]
        unfold subtypeKey.go
        have hspEmpty : (sp || acc.isEmpty) = false := by
          cases acc with
          | nil => exact absurd rfl hacc
          | cons _ _ => simp [hsp]
        have hc1 : ((' ' : Char) == '\u2019' || (' ' : Char) == '\u2018') = false := by decide
        have hc2 : ((' ' : Char) == ' ' || (' ' : Char) == '\n' || (' ' : Char) == '\t') = true := by
          decide
        dsimp only
        simp only [hc1, Bool.false_eq_true, ↓reduceIte, hc2, hspEmpty]
        exact subtypeKey_go_preserves_mem_acc tail (' ' :: acc) true List.mem_cons_self
    | cons c rest ih =>
      intro acc sp hxs _
      have hc := hxs c List.mem_cons_self
      unfold isNonWsChar at hc
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      have hnotWs :
          ((if c == '\u2019' || c == '\u2018' then '\'' else c) == ' ' ||
           (if c == '\u2019' || c == '\u2018' then '\'' else c) == '\n' ||
           (if c == '\u2019' || c == '\u2018' then '\'' else c) == '\t') = false := by
        split
        · decide
        · simp [hc.1.1, hc.1.2, hc.2]
      simp only [List.cons_append]
      unfold subtypeKey.go
      dsimp only
      rw [hnotWs]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih _ false (fun x hx => hxs x (List.mem_cons_of_mem c hx))
        (Or.inr ⟨rfl, List.cons_ne_nil _ _⟩)
  exact hstep p0 [] true hnows (Or.inl hne)

private theorem notOutlawKeyList_of_mem_space {cs : List Char} (hsp : ' ' ∈ cs) :
    notOutlawKeyList cs := by
  have h1 : ' ' ∉ outlawChars := by decide
  have h2 : ' ' ∉ outlawsChars := by decide
  have hspF : ' ' ∈ cs.filter (· != '\'') := List.mem_filter.mpr ⟨hsp, by decide⟩
  exact ⟨fun h => h1 (h ▸ hsp), fun h => h2 (h ▸ hsp),
    fun h => h1 (h ▸ hspF), fun h => h2 (h ▸ hspF)⟩

private theorem notOutlawKeyList_of_ends_es (xs : List Char) :
    notOutlawKeyList (subtypeKey.go (xs ++ ['e', 's']) [] true) := by
  rcases subtypeKey_go_append xs ['e', 's'] [] true with ⟨acc', sp', hgo⟩
  rw [hgo]
  have hes : subtypeKey.go ['e', 's'] acc' sp' = acc'.reverse ++ ['e', 's'] := by
    have hnow : ∀ c ∈ ['e', 's'], isNonWsChar c = true := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h2
      · decide
      · rcases List.mem_cons.mp h2 with rfl | h3
        · decide
        · cases h3
    rw [subtypeKey_go_no_ws ['e', 's'] acc' sp' hnow]
    rfl
  rw [hes]
  have hfilt : (acc'.reverse ++ ['e', 's']).filter (· != '\'') =
      acc'.reverse.filter (· != '\'') ++ ['e', 's'] := by
    rw [List.filter_append]; rfl
  have hne : ∀ (pfx : List Char), pfx ++ ['e', 's'] ≠ outlawChars ∧ pfx ++ ['e', 's'] ≠ outlawsChars := by
    intro pfx
    constructor <;> intro h <;> have hr := congrArg List.reverse h <;>
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, outlawChars, outlawsChars] at hr <;> cases hr
  have hA := hne acc'.reverse
  have hB := hne (acc'.reverse.filter (· != '\''))
  unfold notOutlawKeyList
  rw [hfilt]
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

private theorem pluralizeWord_cases (w : String) :
    pluralizeWord w = w ∨
    pluralizeWord w ∈ ["Elves", "Dwarves", "Wolves", "Werewolves", "Heroes", "Mice", "Oxen",
      "Children", "Fungi", "Homunculi", "Pegasi", "Cyclopes", "Leeches", "Nautiluses"] ∨
    (∃ a : String, pluralizeWord w = a ++ "ies") ∨
    pluralizeWord w = w ++ "es" ∨
    pluralizeWord w = w ++ "s" := by
  unfold pluralizeWord
  split <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl (by decide))
    | (split
       · exact Or.inl rfl
       · split
         · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
         · split
           · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
           · exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem notOutlawKeyList_of_pluralizeWord (w : String)
    (hnows : ∀ c ∈ w.toList, isNonWsChar c = true)
    (hw : notOutlawKeyList (subtypeKey.go w.toList [] true)) :
    notOutlawKeyList (subtypeKey.go (pluralizeWord w).toList [] true) := by
  rcases pluralizeWord_cases w with heq | hirreg | ⟨a, hies⟩ | hes | hs
  · rw [heq]; exact hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hirreg
    rcases hirreg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] <;> exact ⟨by decide, by decide, by decide, by decide⟩
  · rw [hies]
    have hlist : (a ++ "ies").toList = (a.toList ++ ['i']) ++ ['e', 's'] := by
      simp [String.toList_append, List.append_assoc]
    rw [hlist]
    exact notOutlawKeyList_of_ends_es (a.toList ++ ['i'])
  · rw [hes]
    have hlist : (w ++ "es").toList = w.toList ++ ['e', 's'] := by
      simp [String.toList_append]
    rw [hlist]
    exact notOutlawKeyList_of_ends_es w.toList
  · rw [hs]
    have hlist : (w ++ "s").toList = w.toList ++ ['s'] := by
      simp [String.toList_append]
    rw [hlist]
    have hnows' : ∀ c ∈ w.toList ++ ['s'], isNonWsChar c = true := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hnows c h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · decide
        · cases h3
    have hgo1 : subtypeKey.go (w.toList ++ ['s']) [] true =
        subtypeKey.go w.toList [] true ++ ['s'] := by
      rw [subtypeKey_go_no_ws (w.toList ++ ['s']) [] true hnows',
          subtypeKey_go_no_ws w.toList [] true hnows]
      simp [normKeyChar]
    rw [hgo1]
    have hfilt : (subtypeKey.go w.toList [] true ++ ['s']).filter (· != '\'') =
        (subtypeKey.go w.toList [] true).filter (· != '\'') ++ ['s'] := by
      rw [List.filter_append]; rfl
    unfold notOutlawKeyList
    rw [hfilt]
    have hneOutlaw : ∀ (pfx : List Char), pfx ++ ['s'] ≠ outlawChars := by
      intro pfx h
      have hr := congrArg List.reverse h
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        outlawChars] at hr
      cases hr
    have hneOutlaws : ∀ (pfx : List Char), pfx ≠ outlawChars → pfx ++ ['s'] ≠ outlawsChars := by
      intro pfx hne h
      have h' : pfx ++ ['s'] = outlawChars ++ ['s'] := h
      exact hne (List.append_cancel_right h')
    exact ⟨hneOutlaw _, hneOutlaws _ hw.1, hneOutlaw _, hneOutlaws _ hw.2.2.1⟩

private def nameAndPartsNotOutlaw (s : String) : Bool :=
  let k := subtypeKey.go s.toList [] true
  let ks := k.filter (· != '\'')
  let baseOk :=
    k != outlawChars && k != outlawsChars &&
    ks != outlawChars && ks != outlawsChars
  let parts := (splitOnSpaceFuel s 0 0 [] (s.utf8ByteSize + 1)).filter (· != "")
  let partsOk :=
    match parts with
    | [] => true
    | [w] =>
      let kw := subtypeKey.go w.toList [] true
      let ksw := kw.filter (· != '\'')
      w.toList.all isNonWsChar &&
      kw != outlawChars && kw != outlawsChars &&
      ksw != outlawChars && ksw != outlawsChars
    | p0 :: _ =>
      !p0.toList.isEmpty && p0.toList.all isNonWsChar
  baseOk && partsOk

private theorem subtypeKey_toList (s : String) :
    (subtypeKey s).toList = subtypeKey.go s.toList [] true := by
  unfold subtypeKey
  exact String.toList_ofList

private theorem subtypeKeyStripped_toList (s : String) :
    (subtypeKeyStripped s).toList = (subtypeKey.go s.toList [] true).filter (· != '\'') := by
  unfold subtypeKeyStripped
  rw [String.toList_ofList, subtypeKey_toList]

private theorem all_chunks_nameAndPartsNotOutlaw_bool :
    subtypeNameChunks.all (fun ch => ch.all nameAndPartsNotOutlaw) = true := by
  kernel_rfl

private theorem all_chunks_not_outlaw_key :
    ∀ ch ∈ subtypeNameChunks, ∀ s ∈ ch, nameAndPartsNotOutlaw s = true := by
  intro ch hch s hs
  exact List.all_eq_true.mp (List.all_eq_true.mp all_chunks_nameAndPartsNotOutlaw_bool ch hch) s hs

private theorem nameAndPartsNotOutlaw_spec {s : String} (h : nameAndPartsNotOutlaw s = true) :
    notOutlawKeyList (subtypeKey.go s.toList [] true) ∧
    notOutlawKeyList (subtypeKey.go (heuristicPlural s).toList [] true) := by
  unfold nameAndPartsNotOutlaw at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hparts⟩ := h
  have hbase : notOutlawKeyList (subtypeKey.go s.toList [] true) := ⟨h1, h2, h3, h4⟩
  refine ⟨hbase, ?_⟩
  unfold heuristicPlural
  rw [splitOn_space_eq]
  generalize hP : (splitOnSpaceFuel s 0 0 [] (s.utf8ByteSize + 1)).filter (· != "") = parts
  rw [hP] at hparts
  cases parts with
  | nil => exact hbase
  | cons p0 rest =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, List.dropLast_singleton, List.nil_append]
      have hsingle : String.intercalate " " [pluralizeWord p0] = pluralizeWord p0 := rfl
      rw [hsingle]
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hparts
      obtain ⟨⟨⟨⟨hnows, hw1⟩, hw2⟩, hw3⟩, hw4⟩ := hparts
      exact notOutlawKeyList_of_pluralizeWord p0 hnows ⟨hw1, hw2, hw3, hw4⟩
    | cons p1 rest' =>
      have hneTail : (p1 :: rest') ≠ [] := List.cons_ne_nil _ _
      cases hgl : (p0 :: p1 :: rest').getLast? with
      | none =>
        have hneAll : (p0 :: p1 :: rest') ≠ [] := List.cons_ne_nil _ _
        simp [List.getLast?_eq_none_iff.mp hgl] at hneAll
      | some last =>
        dsimp only
        rw [hgl]
        dsimp only
        have hdl : (p0 :: p1 :: rest').dropLast = p0 :: (p1 :: rest').dropLast := by
          simp [List.dropLast_cons_of_ne_nil hneTail]
        rw [hdl, List.cons_append]
        have hmidNe : (p1 :: rest').dropLast ++ [pluralizeWord last] ≠ [] := by
          intro he
          have := List.append_eq_nil_iff.mp he
          cases this.2
        cases hmid : (p1 :: rest').dropLast ++ [pluralizeWord last] with
        | nil => exact absurd hmid hmidNe
        | cons m ms =>
          have hint : (String.intercalate " " (p0 :: m :: ms)).toList =
              p0.toList ++ ' ' :: (String.intercalate " " (m :: ms)).toList := by
            rw [String.toList_intercalate]
            simp only [List.map_cons, List.intercalate]
            have hsp : (" " : String).toList = [' '] := rfl
            rw [hsp, String.toList_intercalate]
            simp [List.intercalate, List.intersperse, List.flatten]
          rw [hint]
          simp only [Bool.and_eq_true, List.all_eq_true] at hparts
          have hp0Ne : p0.toList ≠ [] := by
            intro he
            rw [he] at hparts
            cases hparts.1
          exact notOutlawKeyList_of_mem_space
            (subtypeKey_go_space_of_nonempty_word p0.toList _ hp0Ne hparts.2)

private theorem mem_subtypeEntries_not_outlaw_key {e : SubtypeEntry}
    (he : e ∈ subtypeEntries) :
    notOutlawKeyList (subtypeKey.go e.name.toList [] true) ∧
    notOutlawKeyList (subtypeKey.go (heuristicPlural e.name).toList [] true) := by
  have hcan : isCanonicalName e.name = true :=
    (mem_subtypeEntries_name_iff e.name).mp ⟨e, he, rfl⟩
  rcases (isCanonicalName_iff_mem_chunks e.name).mp hcan with ⟨ch, hch, hin⟩
  exact nameAndPartsNotOutlaw_spec (all_chunks_not_outlaw_key ch hch e.name hin)

private theorem ofOracle?_none_of_keys_outlaw (raw : String)
    (hk : (subtypeKey raw).toList = outlawChars ∨ (subtypeKey raw).toList = outlawsChars)
    (hks : (subtypeKeyStripped raw).toList = outlawChars ∨
      (subtypeKeyStripped raw).toList = outlawsChars) :
    CardSubtype.ofOracle? raw = none := by
  have hcanonNone : (subtypeByCanonicalKey.get).get? (subtypeKey raw) = none := by
    cases hget : (subtypeByCanonicalKey.get).get? (subtypeKey raw) with
    | none => rfl
    | some e =>
      exfalso
      have ⟨he, hek⟩ := subtypeByCanonicalKey_entry_key _ e hget
      have hnot := (mem_subtypeEntries_not_outlaw_key he).1
      have hlistEq : subtypeKey.go e.name.toList [] true = (subtypeKey raw).toList := by
        rw [← subtypeKey_toList, hek]
      rw [hlistEq] at hnot
      rcases hk with h | h
      · exact hnot.1 h
      · exact hnot.2.1 h
  have hkeyNone : (subtypeByKey.get).get? (subtypeKey raw) = none := by
    cases hget : (subtypeByKey.get).get? (subtypeKey raw) with
    | none => rfl
    | some e =>
      exfalso
      have ⟨he, hek⟩ := subtypeByKey_entry_key _ e hget
      have hpl := mem_subtypeEntries_plural he
      have ⟨hnot1, hnot2⟩ := mem_subtypeEntries_not_outlaw_key he
      rcases hek with hek | hek
      · have hlistEq : subtypeKey.go e.name.toList [] true = (subtypeKey raw).toList := by
          rw [← subtypeKey_toList, hek]
        rw [hlistEq] at hnot1
        rcases hk with h | h
        · exact hnot1.1 h
        · exact hnot1.2.1 h
      · rw [hpl] at hek
        have hlistEq : subtypeKey.go (heuristicPlural e.name).toList [] true =
            (subtypeKey raw).toList := by
          rw [← subtypeKey_toList, hek]
        rw [hlistEq] at hnot2
        rcases hk with h | h
        · exact hnot2.1 h
        · exact hnot2.2.1 h
  have hstripNone : (subtypeByStrippedApostrophe.get).get? (subtypeKeyStripped raw) = none := by
    cases hget : (subtypeByStrippedApostrophe.get).get? (subtypeKeyStripped raw) with
    | none => rfl
    | some e =>
      exfalso
      have ⟨he, hek⟩ := subtypeByStrippedApostrophe_entry_key _ e hget
      have hpl := mem_subtypeEntries_plural he
      have ⟨hnot1, hnot2⟩ := mem_subtypeEntries_not_outlaw_key he
      rcases hek with hek | hek
      · have hlistEq : (subtypeKey.go e.name.toList [] true).filter (· != '\'') =
            (subtypeKeyStripped raw).toList := by
          rw [← subtypeKeyStripped_toList, hek]
        unfold notOutlawKeyList at hnot1
        rw [hlistEq] at hnot1
        rcases hks with h | h
        · exact hnot1.2.2.1 h
        · exact hnot1.2.2.2 h
      · rw [hpl] at hek
        have hlistEq : (subtypeKey.go (heuristicPlural e.name).toList [] true).filter (· != '\'') =
            (subtypeKeyStripped raw).toList := by
          rw [← subtypeKeyStripped_toList, hek]
        unfold notOutlawKeyList at hnot2
        rw [hlistEq] at hnot2
        rcases hks with h | h
        · exact hnot2.2.2.1 h
        · exact hnot2.2.2.2 h
  unfold ofOracle?
  simp only [hcanonNone, hstripNone, hkeyNone]
  split <;> rfl

/-- CR 700.12 (OTJ Ruling 10658): `"Outlaw"` is not a canonical MTG subtype name. -/
theorem isCanonicalName_outlaw_false : CardSubtype.isCanonicalName "Outlaw" = false := by
  apply Bool.eq_false_iff.mpr
  intro hcan
  rcases (isCanonicalName_iff_mem_chunks "Outlaw").mp hcan with ⟨ch, hch, hin⟩
  have hnot := (nameAndPartsNotOutlaw_spec (all_chunks_not_outlaw_key ch hch "Outlaw" hin)).1
  exact hnot.1 (by decide)

/-- CR 700.12 (OTJ Ruling 10658): `"outlaw"` is not a canonical MTG subtype name. -/
theorem isCanonicalName_outlaw_lower_false : CardSubtype.isCanonicalName "outlaw" = false := by
  apply Bool.eq_false_iff.mpr
  intro hcan
  rcases (isCanonicalName_iff_mem_chunks "outlaw").mp hcan with ⟨ch, hch, hin⟩
  have hnot := (nameAndPartsNotOutlaw_spec (all_chunks_not_outlaw_key ch hch "outlaw" hin)).1
  exact hnot.1 (by decide)

/-- CR 700.12 (OTJ Ruling 10658): `"Outlaw"` is not a canonical MTG subtype (`ofName? = none`). -/
theorem ofName?_outlaw_none : CardSubtype.ofName? "Outlaw" = none := by
  unfold ofName?
  cases hget : (subtypeByCanonicalKey.get).get? (subtypeKey "Outlaw") with
  | none => rfl
  | some e =>
    exfalso
    have ⟨he, hek⟩ := subtypeByCanonicalKey_entry_key _ e hget
    have hnot := (mem_subtypeEntries_not_outlaw_key he).1
    have hlistEq : subtypeKey.go e.name.toList [] true = outlawChars := by
      rw [← subtypeKey_toList, hek, subtypeKey_toList]; decide
    exact hnot.1 hlistEq

/-- CR 700.12 (OTJ Ruling 10658): `"outlaw"` is not a canonical MTG subtype (`ofName? = none`). -/
theorem ofName?_outlaw_lower_none : CardSubtype.ofName? "outlaw" = none := by
  unfold ofName?
  cases hget : (subtypeByCanonicalKey.get).get? (subtypeKey "outlaw") with
  | none => rfl
  | some e =>
    exfalso
    have ⟨he, hek⟩ := subtypeByCanonicalKey_entry_key _ e hget
    have hnot := (mem_subtypeEntries_not_outlaw_key he).1
    have hlistEq : subtypeKey.go e.name.toList [] true = outlawChars := by
      rw [← subtypeKey_toList, hek, subtypeKey_toList]; decide
    exact hnot.1 hlistEq

/-- CR 700.12 (OTJ Ruling 10658): `"Outlaw"` does not resolve to any `CardSubtype` via `ofOracle?`. -/
theorem ofOracle?_outlaw_none : CardSubtype.ofOracle? "Outlaw" = none :=
  ofOracle?_none_of_keys_outlaw "Outlaw"
    (Or.inl (by rw [subtypeKey_toList]; decide))
    (Or.inl (by rw [subtypeKeyStripped_toList]; decide))

/-- CR 700.12 (OTJ Ruling 10658): `"outlaw"` does not resolve to any `CardSubtype` via `ofOracle?`. -/
theorem ofOracle?_outlaw_lower_none : CardSubtype.ofOracle? "outlaw" = none :=
  ofOracle?_none_of_keys_outlaw "outlaw"
    (Or.inl (by rw [subtypeKey_toList]; decide))
    (Or.inl (by rw [subtypeKeyStripped_toList]; decide))

/-- CR 700.12 (OTJ Ruling 10658): `"Outlaws"` does not resolve to any `CardSubtype` via `ofOracle?`. -/
theorem ofOracle?_outlaws_none : CardSubtype.ofOracle? "Outlaws" = none :=
  ofOracle?_none_of_keys_outlaw "Outlaws"
    (Or.inr (by rw [subtypeKey_toList]; decide))
    (Or.inr (by rw [subtypeKeyStripped_toList]; decide))

/-- CR 700.12 (OTJ Ruling 10658): `"outlaws"` does not resolve to any `CardSubtype` via `ofOracle?`. -/
theorem ofOracle?_outlaws_lower_none : CardSubtype.ofOracle? "outlaws" = none :=
  ofOracle?_none_of_keys_outlaw "outlaws"
    (Or.inr (by rw [subtypeKey_toList]; decide))
    (Or.inr (by rw [subtypeKeyStripped_toList]; decide))

/-- CR 700.12 (OTJ Ruling 10658): No valid `CardSubtype` has `englishName = "Outlaw"`. -/
theorem no_valid_subtype_named_outlaw (s : CardSubtype) (hv : s.Valid) :
    s.englishName ≠ "Outlaw" := by
  intro hname
  unfold englishName entry at hname
  simp only [hv, ↓reduceDIte] at hname
  have hnot := (mem_subtypeEntries_not_outlaw_key (Array.getElem_mem hv)).1
  rw [hname] at hnot
  exact hnot.1 (by decide)

/-- CR 700.12 (OTJ Ruling 10658): No creature subtype in `CardSubtype.allCreatureSubtypes` is
named `"Outlaw"`. -/
theorem no_creature_subtype_named_outlaw (s : CardSubtype)
    (hs : s ∈ CardSubtype.allCreatureSubtypes) :
    s.englishName ≠ "Outlaw" :=
  no_valid_subtype_named_outlaw s (allCreatureSubtypes_valid s hs)

end CardSubtype

namespace HasTextChange

/-- CR 612.2 / CR 613.1c: Empty Layer-3 text changes leave `ObjectPred.outlaw` unchanged. -/
theorem applyTextChanges_empty_outlaw :
    HasTextChange.applyTextChanges #[] ObjectPred.outlaw = ObjectPred.outlaw := rfl

/-- CR 612.2 / CR 613.1c: Empty Layer-3 text changes leave `ObjectPred.not ObjectPred.outlaw`
unchanged. -/
theorem applyTextChanges_empty_not_outlaw :
    HasTextChange.applyTextChanges #[] (ObjectPred.not ObjectPred.outlaw) =
      ObjectPred.not ObjectPred.outlaw := rfl

/-- CR 612.2 / CR 106.6: Empty Layer-3 text changes leave `ManaObjectPred.isOutlaw` unchanged. -/
theorem applyTextChanges_empty_manaObjectPred_isOutlaw :
    HasTextChange.applyTextChanges #[] ManaObjectPred.isOutlaw = ManaObjectPred.isOutlaw := rfl

end HasTextChange

namespace TextChange

/-- CR 612.2 / CR 613.1c / CR 700.12: Color-word Layer-3 text changes leave every subtype's
outlaw status completely unchanged. -/
theorem applySubtype_replaceColorWord_preserves_isOutlawSubtype (fromC toC : Color)
    (s : CardSubtype) :
    (TextChange.applySubtype #[.replaceColorWord fromC toC] s).isOutlawSubtype =
      s.isOutlawSubtype := by
  rw [TextChange.applySubtype_replaceColorWord]

/-- CR 612.2 / CR 613.1c / CR 700.12: A creature-type Layer-3 text change (e.g. *Artificial
Evolution*) replacing one outlaw subtype `fromSub` with a non-outlaw subtype `toSub` removes
outlaw status from `fromSub`, while preserving outlaw status on every distinct outlaw subtype
`other ≠ fromSub`. -/
theorem applySubtype_replaceCreatureType_outlaw_to_nonOutlaw (fromSub toSub : CardSubtype)
    (hto : toSub.isOutlawSubtype = false) :
    (TextChange.applySubtype #[.replaceCreatureType fromSub toSub] fromSub).isOutlawSubtype = false ∧
    ∀ other : CardSubtype, other ≠ fromSub →
      (TextChange.applySubtype #[.replaceCreatureType fromSub toSub] other).isOutlawSubtype =
        other.isOutlawSubtype := by
  refine ⟨?_, ?_⟩
  · rw [TextChange.applySubtype_replaceCreatureType_hit]; exact hto
  · intro other hne
    rw [TextChange.applySubtype_replaceCreatureType_miss fromSub toSub other hne]

/-- CR 612.2 / CR 613.1c / CR 700.12: A creature-type Layer-3 text change replacing `fromSub`
with an outlaw subtype `toSub` turns `fromSub` into an outlaw subtype. -/
theorem applySubtype_replaceCreatureType_nonOutlaw_to_outlaw (fromSub toSub : CardSubtype)
    (hto : toSub.isOutlawSubtype = true) :
    (TextChange.applySubtype #[.replaceCreatureType fromSub toSub] fromSub).isOutlawSubtype = true := by
  rw [TextChange.applySubtype_replaceCreatureType_hit]
  exact hto

/-- CR 612.2 / CR 613.1c / CR 700.12: Any array of color-word Layer-3 text changes preserves
every subtype (and hence outlaw status). -/
theorem applySubtype_colorWords_preserves_outlaw (tcs : Array TextChange)
    (h : ∀ tc ∈ tcs, ∃ c1 c2, tc = .replaceColorWord c1 c2) (s : CardSubtype) :
    (TextChange.applySubtype tcs s).isOutlawSubtype = s.isOutlawSubtype := by
  have hsub : TextChange.applySubtype tcs s = s := by
    change (if tcs.isEmpty then s else tcs.foldl (fun cur tc =>
      match tc with
      | .replaceCreatureType fromSub toSub => if cur == fromSub then toSub else cur
      | .replaceColorWord _ _ => cur) s) = s
    split
    · rfl
    · rw [← Array.foldl_toList]
      have hlist : ∀ (xs : List TextChange),
          (∀ tc ∈ xs, ∃ c1 c2, tc = .replaceColorWord c1 c2) →
          xs.foldl (fun cur tc =>
            match tc with
            | .replaceCreatureType fromSub toSub => if cur == fromSub then toSub else cur
            | .replaceColorWord _ _ => cur) s = s := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons tc rest ih =>
          intro hall
          rcases hall tc List.mem_cons_self with ⟨c1, c2, rfl⟩
          exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      exact hlist tcs.toList (fun tc htc => h tc (Array.mem_toList_iff.mp htc))
  rw [hsub]

end TextChange

/-- Default `ExprFold` leaves its accumulator unchanged on `ObjectPred.outlaw`. -/
theorem default_foldObjectPred_outlaw {α : Type} (acc : α) :
    ({} : ExprFold α).foldObjectPred acc ObjectPred.outlaw = acc :=
  ExprFold.default_foldObjectPred acc ObjectPred.outlaw

/-- Identity `ExprTransform` maps `ObjectPred.outlaw` to itself. -/
theorem id_mapObjectPred_outlaw :
    ({} : ExprTransform).mapObjectPred ObjectPred.outlaw = ObjectPred.outlaw :=
  ExprTransform.id_mapObjectPred ObjectPred.outlaw

namespace ManaObjectPred

/-- CR 106.6 / CR 700.12: Resolving a chosen subtype leaves `ManaObjectPred.isOutlaw` unchanged. -/
theorem resolveChosenSubtype_isOutlaw (chosen? : Option CardSubtype) :
    ManaObjectPred.isOutlaw.resolveChosenSubtype chosen? = .isOutlaw := rfl

/-- CR 106.6 / CR 700.12: Exact characterization of `ManaObjectPred.isOutlaw.satisfies` across
all parameters — depends solely on whether `subtypes` contains Assassin, Mercenary, Pirate,
Rogue, or Warlock. -/
theorem satisfies_isOutlaw (types : Array CardType) (supertypes : Array Supertype)
    (subtypes : Array CardSubtype) (isCommander : Bool) (manaValue : Nat)
    (hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored : Bool) :
    ManaObjectPred.isOutlaw.satisfies types supertypes subtypes isCommander manaValue
        hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
        isMulticolored =
      subtypes.any CardSubtype.isOutlawSubtype := rfl

theorem satisfies_isOutlaw_of_mem {types : Array CardType} {supertypes : Array Supertype}
    {subtypes : Array CardSubtype} {isCommander : Bool} {manaValue : Nat}
    {hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored : Bool}
    {s : CardSubtype} (hmem : s ∈ subtypes) (hout : s.isOutlawSubtype = true) :
    ManaObjectPred.isOutlaw.satisfies types supertypes subtypes isCommander manaValue
        hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
        isMulticolored = true := by
  rw [satisfies_isOutlaw]
  exact array_any_iff_exists_mem.mpr ⟨s, hmem, hout⟩

theorem satisfies_isOutlaw_of_assassin {types : Array CardType} {supertypes : Array Supertype}
    {subtypes : Array CardSubtype} {isCommander : Bool} {manaValue : Nat}
    {hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored : Bool} (h : CardSubtype.assassin ∈ subtypes) :
    ManaObjectPred.isOutlaw.satisfies types supertypes subtypes isCommander manaValue
        hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
        isMulticolored = true :=
  satisfies_isOutlaw_of_mem h CardSubtype.assassin_isOutlawSubtype

theorem satisfies_isOutlaw_of_mercenary {types : Array CardType} {supertypes : Array Supertype}
    {subtypes : Array CardSubtype} {isCommander : Bool} {manaValue : Nat}
    {hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored : Bool} (h : CardSubtype.mercenary ∈ subtypes) :
    ManaObjectPred.isOutlaw.satisfies types supertypes subtypes isCommander manaValue
        hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
        isMulticolored = true :=
  satisfies_isOutlaw_of_mem h CardSubtype.mercenary_isOutlawSubtype

theorem satisfies_isOutlaw_of_pirate {types : Array CardType} {supertypes : Array Supertype}
    {subtypes : Array CardSubtype} {isCommander : Bool} {manaValue : Nat}
    {hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored : Bool} (h : CardSubtype.pirate ∈ subtypes) :
    ManaObjectPred.isOutlaw.satisfies types supertypes subtypes isCommander manaValue
        hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
        isMulticolored = true :=
  satisfies_isOutlaw_of_mem h CardSubtype.pirate_isOutlawSubtype

theorem satisfies_isOutlaw_of_rogue {types : Array CardType} {supertypes : Array Supertype}
    {subtypes : Array CardSubtype} {isCommander : Bool} {manaValue : Nat}
    {hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored : Bool} (h : CardSubtype.rogue ∈ subtypes) :
    ManaObjectPred.isOutlaw.satisfies types supertypes subtypes isCommander manaValue
        hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
        isMulticolored = true :=
  satisfies_isOutlaw_of_mem h CardSubtype.rogue_isOutlawSubtype

theorem satisfies_isOutlaw_of_warlock {types : Array CardType} {supertypes : Array Supertype}
    {subtypes : Array CardSubtype} {isCommander : Bool} {manaValue : Nat}
    {hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored : Bool} (h : CardSubtype.warlock ∈ subtypes) :
    ManaObjectPred.isOutlaw.satisfies types supertypes subtypes isCommander manaValue
        hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
        isMulticolored = true :=
  satisfies_isOutlaw_of_mem h CardSubtype.warlock_isOutlawSubtype

theorem satisfies_isOutlaw_empty (types : Array CardType) (supertypes : Array Supertype)
    (isCommander : Bool) (manaValue : Nat)
    (hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored : Bool) :
    ManaObjectPred.isOutlaw.satisfies types supertypes #[] isCommander manaValue
        hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
        isMulticolored = false := by
  rw [satisfies_isOutlaw]; simp

theorem satisfies_isOutlaw_false_of_none (types : Array CardType) (supertypes : Array Supertype)
    (subtypes : Array CardSubtype) (isCommander : Bool) (manaValue : Nat)
    (hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored : Bool)
    (hnone : ∀ s ∈ subtypes, s.isOutlawSubtype = false) :
    ManaObjectPred.isOutlaw.satisfies types supertypes subtypes isCommander manaValue
        hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
        isMulticolored = false := by
  rw [satisfies_isOutlaw]
  apply Bool.eq_false_iff.mpr
  intro h
  rcases array_any_iff_exists_mem.mp h with ⟨s, hmem, hout⟩
  rw [hnone s hmem] at hout
  cases hout

theorem satisfies_not_isOutlaw (types : Array CardType) (supertypes : Array Supertype)
    (subtypes : Array CardSubtype) (isCommander : Bool) (manaValue : Nat)
    (hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored : Bool) :
    (ManaObjectPred.not .isOutlaw).satisfies types supertypes subtypes isCommander manaValue
        hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
        isMulticolored =
      !(subtypes.any CardSubtype.isOutlawSubtype) := rfl

end ManaObjectPred

namespace ManaAbilityPred

/-- CR 106.6 / CR 700.12: `ManaAbilityPred.sourceMatches .isOutlaw bfOnly` holds iff the spend
is for an activated ability (neither a spell nor unlock-door nor turn-face-up special action,
matching `bfOnly` when required) whose source carries an outlaw subtype. -/
theorem satisfies_sourceMatches_isOutlaw (bfOnly : Bool) (s : ManaSpend) :
    (ManaAbilityPred.sourceMatches .isOutlaw bfOnly).satisfies s =
      (!s.spell && !s.unlockDoor && !s.turnFaceUp &&
        (!bfOnly || s.abilitySourceOnBattlefield) &&
        s.abilitySourceSubtypes.any CardSubtype.isOutlawSubtype) := rfl

end ManaAbilityPred

namespace ManaSpendRestriction

/-- CR 106.6 / CR 700.12: Outlaw-only spell mana (`onlyForSpells .isOutlaw`) may be spent iff
`s.spell = true` and `s.subtypes` contains an outlaw subtype. -/
theorem allows_onlyForSpells_isOutlaw (riders : Array SpellRiderSpec) (s : ManaSpend) :
    (ManaSpendRestriction.onlyForSpells .isOutlaw riders).allows s =
      (s.spell && s.subtypes.any CardSubtype.isOutlawSubtype) := rfl

/-- CR 106.6 / CR 700.12 (*Discreet Retreat*): `"Spend this mana only to cast outlaw spells or
activate abilities of outlaw sources"` (`onlyForSpellsOrAbilities .isOutlaw
(.sourceMatches .isOutlaw false)`) allows casting an outlaw spell or activating an ability of an
outlaw source (whether on the battlefield or off-battlefield). -/
theorem allows_onlyForSpellsOrAbilities_isOutlaw (bfOnly : Bool) (s : ManaSpend) :
    (ManaSpendRestriction.onlyForSpellsOrAbilities .isOutlaw
        (.sourceMatches .isOutlaw bfOnly)).allows s =
      ((s.spell && s.subtypes.any CardSubtype.isOutlawSubtype) ||
        (!s.spell && !s.unlockDoor && !s.turnFaceUp &&
          (!bfOnly || s.abilitySourceOnBattlefield) &&
          s.abilitySourceSubtypes.any CardSubtype.isOutlawSubtype)) := rfl

/-- CR 106.6 / CR 700.12: `cantSpendOnSpells .isOutlaw` rejects outlaw spells and allows
non-outlaw spells and non-spell costs. -/
theorem allows_cantSpendOnSpells_isOutlaw (s : ManaSpend) :
    (ManaSpendRestriction.cantSpendOnSpells .isOutlaw).allows s =
      !(s.spell && s.subtypes.any CardSubtype.isOutlawSubtype) := rfl

/-- CR 106.6 / CR 700.12 / CR 708.2a: Outlaw-only spell mana cannot be spent on a spell with no
subtypes (such as a face-down Morph/Disguise spell). -/
theorem allows_onlyForSpells_isOutlaw_empty_subtypes_false (riders : Array SpellRiderSpec)
    (s : ManaSpend) (hsubs : s.subtypes = #[]) :
    (ManaSpendRestriction.onlyForSpells .isOutlaw riders).allows s = false := by
  rw [allows_onlyForSpells_isOutlaw, hsubs]
  simp

end ManaSpendRestriction

/-! ### 2. CR 700.12 / CR 205.1a / CR 205.3d,m / CR 308.2 / CR 613.1d / CR 702.73a
Layer-4 Type Modifications, Changeling & `evalObjPredL4` -/

namespace TypeSetMod

/-- CR 700.12 / CR 613.1d (OTJ Ruling 10640, e.g. *Laughing Jasper Flint*): An additive Layer-4
`TypeSetMod` (`mode = .add`) adding any outlaw subtype `sub` produces `sub` in the resulting
subtypes (so `any isOutlawSubtype = true`). -/
theorem apply_add_adds_outlaw_subtype (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype) (sub : CardSubtype)
    (hmode : m.mode = .add) (hsub : sub ∈ m.subtypes) (hout : sub.isOutlawSubtype = true) :
    (m.apply ts subs sups).2.1.any CardSubtype.isOutlawSubtype = true := by
  unfold TypeSetMod.apply
  rw [hmode]
  exact array_any_iff_exists_mem.mpr ⟨sub, Array.mem_append_right _ hsub, hout⟩

/-- CR 205.1a / CR 205.3d / CR 308.2 / CR 700.12: A Layer-4 `.set` effect that sets card types
without `.creature` and without `.kindred` (and sets no explicit subtypes) strips every outlaw
subtype via creature-subtype correlation. -/
theorem apply_set_nonCreature_nonKindred_strips_outlaw (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .set) (hsubs : m.subtypes = #[])
    (hnoCr : (m.apply ts subs sups).1.contains .creature = false)
    (hnoKind : (m.apply ts subs sups).1.contains .kindred = false) :
    (m.apply ts subs sups).2.1.any CardSubtype.isOutlawSubtype = false := by
  unfold TypeSetMod.apply at hnoCr hnoKind ⊢
  rw [hmode] at hnoCr hnoKind ⊢
  simp only [hsubs, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hany
  rcases array_any_iff_exists_mem.mp hany with ⟨s, hmemArr, hout⟩
  let ts1 := if m.types.isEmpty then ts else m.types
  let ts' := if m.removeTypes.isEmpty then ts1 else ts1.filter (!m.removeTypes.contains ·)
  let base := subs.filter (CardSubtype.isCorrelatedWith ts')
  let subs1 := if m.removeAllLandTypes then base.filter (·.kind != .land) else base
  let subs2 := if m.removeAllCreatureTypes then subs1.filter (·.kind != .creature) else subs1
  have hsub2 : s ∈ subs2 := by
    by_cases hrem : m.removeSubtypes.isEmpty = true
    · simp only [hrem, ↓reduceIte] at hmemArr; exact hmemArr
    · simp only [hrem] at hmemArr; exact (Array.mem_filter.mp hmemArr).1
  have hsub1 : s ∈ subs1 := by
    by_cases hcr : m.removeAllCreatureTypes = true
    · simp only [subs2, hcr, ↓reduceIte] at hsub2; exact (Array.mem_filter.mp hsub2).1
    · simp only [subs2, hcr] at hsub2; exact hsub2
  have hsub0 : s ∈ base := by
    by_cases hl : m.removeAllLandTypes = true
    · simp only [subs1, hl, ↓reduceIte] at hsub1; exact (Array.mem_filter.mp hsub1).1
    · simp only [subs1, hl] at hsub1; exact hsub1
  have hcorr := (Array.mem_filter.mp hsub0).2
  rw [CardSubtype.isCorrelatedWith_of_isOutlawSubtype _ hout, hnoCr, hnoKind] at hcorr
  cases hcorr

/-- CR 205.3d / CR 308.2 / CR 700.12: An additive Layer-4 effect that removes `.creature`
(leaving neither `.creature` nor `.kindred` and adding no outlaw subtype) strips every outlaw
subtype via correlation. -/
theorem apply_add_removeCreature_nonKindred_strips_outlaw (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .add) (hremNe : m.removeTypes.isEmpty = false)
    (hnoCr : (m.apply ts subs sups).1.contains .creature = false)
    (hnoKind : (m.apply ts subs sups).1.contains .kindred = false)
    (hnoAddOutlaw : ∀ s ∈ m.subtypes, s.isOutlawSubtype = false) :
    (m.apply ts subs sups).2.1.any CardSubtype.isOutlawSubtype = false := by
  unfold TypeSetMod.apply at hnoCr hnoKind ⊢
  rw [hmode] at hnoCr hnoKind ⊢
  simp only [hremNe, Bool.false_eq_true, ↓reduceIte] at hnoCr hnoKind ⊢
  apply Bool.eq_false_iff.mpr
  intro hany
  rcases array_any_iff_exists_mem.mp hany with ⟨s, hmemArr, hout⟩
  rcases Array.mem_append.mp hmemArr with hleft | hright
  · have mem_ite_filter : ∀ (b : Bool) (p : CardSubtype → Bool) (arr : Array CardSubtype) (x : CardSubtype),
        x ∈ (if b = true then arr.filter p else arr) → x ∈ arr := by
      intro b p arr x hx
      cases b
      · exact hx
      · exact (Array.mem_filter.mp hx).1
    have mem_ite_filter_rev : ∀ (b : Bool) (p : CardSubtype → Bool) (arr : Array CardSubtype) (x : CardSubtype),
        x ∈ (if b = true then arr else arr.filter p) → x ∈ arr := by
      intro b p arr x hx
      cases b
      · exact (Array.mem_filter.mp hx).1
      · exact hx
    have h1 := mem_ite_filter_rev _ _ _ _ hleft
    have h2 := mem_ite_filter _ _ _ _ h1
    have h3 := mem_ite_filter _ _ _ _ h2
    have hcorr := (Array.mem_filter.mp h3).2
    rw [CardSubtype.isCorrelatedWith_of_isOutlawSubtype _ hout, hnoCr, hnoKind] at hcorr
    cases hcorr
  · rw [hnoAddOutlaw s hright] at hout
    cases hout

/-- CR 205.3m / CR 613.1d / CR 700.12: Removing all creature types (`removeAllCreatureTypes = true`
with no added creature subtypes, in `.set` or `.add` mode) strips every outlaw subtype. -/
theorem apply_removeAllCreatureTypes_strips_outlaw (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .set ∨ m.mode = .add)
    (hrem : m.removeAllCreatureTypes = true)
    (hnoCrAdd : ∀ x ∈ m.subtypes, x.isCreatureType = false) :
    (m.apply ts subs sups).2.1.any CardSubtype.isOutlawSubtype = false := by
  apply Bool.eq_false_iff.mpr
  intro hany
  rcases array_any_iff_exists_mem.mp hany with ⟨s, hmem, hout⟩
  exact Game.typeSetMod_apply_removeAllCreatureTypes_strips_creature_subtypes
    m ts subs sups s hmode hrem hnoCrAdd (CardSubtype.isCreatureType_of_isOutlawSubtype hout) hmem

/-- CR 205.3i / CR 700.12: Removing all land types (`removeAllLandTypes := true`) in an additive
Layer-4 modification without removing `.creature`/`.kindred` or creature subtypes preserves
outlaw status. -/
theorem apply_add_removeAllLandTypes_preserves_outlaw (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hout : subs.any CardSubtype.isOutlawSubtype = true) :
    (({ mode := .add, removeAllLandTypes := true } : TypeSetMod).apply ts subs sups).2.1.any
        CardSubtype.isOutlawSubtype = true := by
  rcases array_any_iff_exists_mem.mp hout with ⟨s, hmem, hsOut⟩
  have hkeep : s ∈ (({ mode := .add, removeAllLandTypes := true } : TypeSetMod).apply
      ts subs sups).2.1 :=
    Game.typeSetMod_apply_additive_preserves_creature_subtype
      { mode := .add, removeAllLandTypes := true } ts subs sups s rfl rfl rfl rfl
      (CardSubtype.isCreatureType_of_isOutlawSubtype hsOut) hmem
  exact array_any_iff_exists_mem.mpr ⟨s, hkeep, hsOut⟩

end TypeSetMod

namespace Game

/-- CR 700.12 / CR 205.3d / CR 308.2 / CR 613.1d: Exact Layer-4 evaluation of `ObjectPred.outlaw`
in `evalObjPredL4`: evaluates the five-subtype disjunction on `effSubs` (retaining creature
subtypes iff `candL4.1` contains `.creature` or `.kindred`). -/
theorem evalObjPredL4_outlaw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    evalObjPredL4 g src srcCtrl cand candL4 ObjectPred.outlaw =
      (if candL4.1.contains .creature || candL4.1.contains .kindred then candL4.2.1
       else candL4.2.1.filter CardSubtype.isNoncreature).any CardSubtype.isOutlawSubtype := by
  unfold evalObjPredL4 ObjectPred.outlaw
  rw [evalObjPredL4With.eq_def]
  rfl

/-- CR 700.12 / CR 613.1d: Exact Layer-4 negation of `ObjectPred.outlaw` in `evalObjPredL4`. -/
theorem evalObjPredL4_not_outlaw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    evalObjPredL4 g src srcCtrl cand candL4 (.not ObjectPred.outlaw) =
      !((if candL4.1.contains .creature || candL4.1.contains .kindred then candL4.2.1
         else candL4.2.1.filter CardSubtype.isNoncreature).any CardSubtype.isOutlawSubtype) := by
  unfold evalObjPredL4
  rw [evalObjPredL4With.eq_def]
  exact congrArg (!·) (evalObjPredL4_outlaw g src srcCtrl cand candL4)

/-- CR 700.12 / CR 613.1d: In Layer 4, any creature with an outlaw subtype satisfies
`ObjectPred.outlaw`. -/
theorem evalObjPredL4_outlaw_of_creature_sub (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (hcr : candL4.1.contains .creature = true) {s : CardSubtype}
    (hmem : s ∈ candL4.2.1) (hout : s.isOutlawSubtype = true) :
    evalObjPredL4 g src srcCtrl cand candL4 ObjectPred.outlaw = true := by
  rw [evalObjPredL4_outlaw]
  simp only [hcr, Bool.true_or, ↓reduceIte]
  exact array_any_iff_exists_mem.mpr ⟨s, hmem, hout⟩

/-- CR 700.12 / CR 308.2 / CR 613.1d: In Layer 4, any Kindred object (even a noncreature
Kindred permanent/spell/card) with an outlaw subtype satisfies `ObjectPred.outlaw`. -/
theorem evalObjPredL4_outlaw_of_kindred_sub (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (hkind : candL4.1.contains .kindred = true) {s : CardSubtype}
    (hmem : s ∈ candL4.2.1) (hout : s.isOutlawSubtype = true) :
    evalObjPredL4 g src srcCtrl cand candL4 ObjectPred.outlaw = true := by
  rw [evalObjPredL4_outlaw]
  simp only [hkind, Bool.or_true, ↓reduceIte]
  exact array_any_iff_exists_mem.mpr ⟨s, hmem, hout⟩

/-- CR 205.3d / CR 308.2 / CR 700.12: In Layer 4, a non-creature, non-kindred object can never
satisfy `ObjectPred.outlaw` because all five outlaw subtypes are creature subtypes. -/
theorem evalObjPredL4_outlaw_false_of_nonCreature_nonKindred (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (hnoCr : candL4.1.contains .creature = false)
    (hnoKind : candL4.1.contains .kindred = false) :
    evalObjPredL4 g src srcCtrl cand candL4 ObjectPred.outlaw = false := by
  rw [evalObjPredL4_outlaw]
  simp only [hnoCr, hnoKind, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hany
  rcases array_any_iff_exists_mem.mp hany with ⟨s, hmem, hout⟩
  have hnoncr := (Array.mem_filter.mp hmem).2
  rw [CardSubtype.isNoncreature_of_isOutlawSubtype hout] at hnoncr
  cases hnoncr

/-- CR 700.12 exclusivity in Layer 4: An object lacking all five outlaw subtypes never satisfies
`ObjectPred.outlaw`. -/
theorem evalObjPredL4_outlaw_false_of_none (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (hnone : ∀ s ∈ candL4.2.1, s.isOutlawSubtype = false) :
    evalObjPredL4 g src srcCtrl cand candL4 ObjectPred.outlaw = false := by
  rw [evalObjPredL4_outlaw]
  apply Bool.eq_false_iff.mpr
  intro hany
  rcases array_any_iff_exists_mem.mp hany with ⟨s, hmem, hout⟩
  have hmemRaw : s ∈ candL4.2.1 := by
    split at hmem
    · exact hmem
    · exact (Array.mem_filter.mp hmem).1
  rw [hnone s hmemRaw] at hout
  cases hout

/-- CR 702.73a / CR 700.12: In every non-battlefield zone (hand, graveyard, library, stack,
exile, command), a face-up creature or Kindred object with Changeling has all five outlaw
subtypes (and hence satisfies `any isOutlawSubtype = true`). -/
theorem evalLayer4NonBattlefield_outlaw_of_changeling (g : Game) (o : GameObject)
    (hfd : isFaceDownMasked o = false)
    (hch : (g.baseCard o).hasSimpleKeyword .changeling = true)
    (htype : (g.evalLayer4NonBattlefield o).types.contains .creature = true ∨
      (g.evalLayer4NonBattlefield o).types.contains .kindred = true) :
    (g.evalLayer4NonBattlefield o).subtypes.any CardSubtype.isOutlawSubtype = true ∧
    ∀ s : CardSubtype, s.isOutlawSubtype = true →
      s ∈ (g.evalLayer4NonBattlefield o).subtypes := by
  have hall : ∀ s : CardSubtype, s.isOutlawSubtype = true →
      s ∈ (g.evalLayer4NonBattlefield o).subtypes := fun s hs =>
    evalLayer4NonBattlefield_mem_of_changeling g o s hfd hch htype
      (CardSubtype.valid_of_isOutlawSubtype hs) (CardSubtype.isCreatureType_of_isOutlawSubtype hs)
  exact ⟨array_any_iff_exists_mem.mpr ⟨.assassin, hall .assassin CardSubtype.assassin_isOutlawSubtype,
    CardSubtype.assassin_isOutlawSubtype⟩, hall⟩

/-- CR 205.3d / CR 308.2 / CR 700.12: In any non-battlefield zone, an object whose evaluated
types contain neither `.creature` nor `.kindred` has none of the five outlaw subtypes. -/
theorem evalLayer4NonBattlefield_nonCreature_nonKindred_no_outlaw (g : Game) (o : GameObject)
    (hnoCr : (g.evalLayer4NonBattlefield o).types.contains .creature = false)
    (hnoKind : (g.evalLayer4NonBattlefield o).types.contains .kindred = false) :
    (g.evalLayer4NonBattlefield o).subtypes.any CardSubtype.isOutlawSubtype = false := by
  apply Bool.eq_false_iff.mpr
  intro hany
  rcases array_any_iff_exists_mem.mp hany with ⟨s, hmem, hout⟩
  exact evalLayer4NonBattlefield_no_creature_subtypes_of_noncreature_nonkindred
    g o s hnoCr hnoKind (CardSubtype.isCreatureType_of_isOutlawSubtype hout) hmem

/-- CR 702.73a / CR 700.12: On the battlefield with no Layer-4 continuous effects, a face-up
creature or Kindred permanent with Changeling has all five outlaw subtypes. -/
theorem evalLayer4Full_battlefield_outlaw_of_changeling_clean (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false) (hnotBestow : isBestowAura o = false)
    (hnoRec : o.attachedTo = none)
    (hch : (g.fastBaseCard g.layerSummary.hasCopy o).hasSimpleKeyword .changeling = true)
    (hnoLm : (g.fastBaseCard g.layerSummary.hasCopy o).hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hnoOwnStat : (g.fastBaseCard g.layerSummary.hasCopy o).staticAbilities = #[])
    (hnoType : g.layerSummary.hasType = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        ((g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities = #[] ∧
         (src.id != o.id || !(g.fastBaseCard g.layerSummary.hasCopy src).hasSimpleKeyword
           (.mechanic .livingMetal)) = true))
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (htype : (g.fastBaseCard g.layerSummary.hasCopy o).types.contains .creature = true ∨
      (g.fastBaseCard g.layerSummary.hasCopy o).types.contains .kindred = true) :
    (g.subtypes o).any CardSubtype.isOutlawSubtype = true ∧
    ∀ s : CardSubtype, s.isOutlawSubtype = true → s ∈ g.subtypes o := by
  have hall : ∀ s : CardSubtype, s.isOutlawSubtype = true → s ∈ g.subtypes o := fun s hs =>
    (evalLayer4Full_battlefield_changeling_of_no_l4_effects g o hlki hbf hfd hnotBestow hnoRec
      hch hnoLm hnoOwnStat hnoType hbfNoStat hcmdNoStat htype s).1
      (CardSubtype.valid_of_isOutlawSubtype hs) (CardSubtype.isCreatureType_of_isOutlawSubtype hs)
  exact ⟨array_any_iff_exists_mem.mpr ⟨.assassin, hall .assassin CardSubtype.assassin_isOutlawSubtype,
    CardSubtype.assassin_isOutlawSubtype⟩, hall⟩

/-- CR 702.73a / CR 613.1d,f / CR 700.12: A battlefield Changeling creature or Kindred permanent
remains an outlaw even after losing Changeling or all abilities in Layer 6 (*Humility* /
*Dress Down*), because Changeling applied in Layer 4. -/
theorem evalLayer4Full_battlefield_changeling_outlaw_survives_layer6_removal
    (g : Game) (o : GameObject) (eid : EffectId) (sc : ObjectScope) (rem : AbilityRemoval)
    (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false) (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false) (hnotBestow : isBestowAura o = false)
    (hnoRec : o.attachedTo = none)
    (hnoCopy : g.layerSummary.hasCopy = false) (hnoType : g.layerSummary.hasType = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hch : o.printed.hasSimpleKeyword .changeling = true)
    (hnoLm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hnoOwnStat : o.printed.staticAbilities = #[])
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        ((g.fastBaseCard false src).staticAbilities = #[] ∧
         (src.id != o.id || !(g.fastBaseCard false src).hasSimpleKeyword
           (.mechanic .livingMetal)) = true))
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (htype : o.printed.types.contains .creature = true ∨ o.printed.types.contains .kindred = true) :
    let g' : Game :=
      { g with activeEffects := g.activeEffects.push (eid, .layered sc (.abilities {} rem) d) }
    (g'.subtypes o).any CardSubtype.isOutlawSubtype = true := by
  intro g'
  have hmem : CardSubtype.assassin ∈ g'.subtypes o :=
    (evalLayer4Full_battlefield_changeling_survives_layer6_removal g o eid sc rem d
      hlki hbf hfd hnotBestow hnoRec hnoCopy hnoType hnotRoom hch hnoLm hnoOwnStat
      hbfNoStat hcmdNoStat htype .assassin CardSubtype.assassin_valid
      CardSubtype.assassin_isCreatureType).2.1
  exact array_any_iff_exists_mem.mpr ⟨.assassin, hmem, CardSubtype.assassin_isOutlawSubtype⟩

/-- CR 205.3d / CR 308.2 / CR 700.12: Any battlefield permanent whose Layer-4 card types include
neither `.creature` nor `.kindred` has none of the five outlaw subtypes. -/
theorem evalLayer4Full_battlefield_nonCreature_nonKindred_no_outlaw (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hbf : o.isOnBattlefield = true)
    (hnoCr : (g.evalLayer4Full o).types.contains .creature = false)
    (hnoKind : (g.evalLayer4Full o).types.contains .kindred = false) :
    (g.subtypes o).any CardSubtype.isOutlawSubtype = false := by
  apply Bool.eq_false_iff.mpr
  intro hany
  rcases array_any_iff_exists_mem.mp hany with ⟨s, hmem, hout⟩
  exact evalLayer4Full_battlefield_no_creature_subtypes_of_noncreature_nonkindred
    g o s hlki hbf hnoCr hnoKind (CardSubtype.isCreatureType_of_isOutlawSubtype hout) hmem

end Game

/-! ### 3. CR 700.12 & CR 700.12a Unified `EvalExpr.evalObjectPredWith` (Live, LKI, All Zones,
Negation, Conjunctions & Battlefield-Only Controlled Outlaws) -/

namespace EvalExpr

/-- CR 700.12: Exact evaluation of `ObjectPred.outlaw` under `evalObjectPredFuel` for any
positive fuel `fuel + 1`. -/
theorem evalObjectPredFuel_outlaw (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) (fuel : Nat) :
    evalObjectPredFuel ops g env v ObjectPred.outlaw hoist (fuel + 1) =
      (viewSubtypes (boardState g env) v).any CardSubtype.isOutlawSubtype := by
  rw [ObjectPred.outlaw_eq, evalObjectPredFuel.eq_def]
  rfl

/-- CR 700.12: Exact unified characterization of `EvalExpr.evalObjectPredWith` on
`ObjectPred.outlaw` across both live objects and LKI snapshots in all zones. -/
theorem evalObjectPredWith_outlaw (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v ObjectPred.outlaw hoist =
      (viewSubtypes (boardState g env) v).any CardSubtype.isOutlawSubtype := by
  unfold evalObjectPredWith
  have hfuel : defaultEvalFuel = (defaultEvalFuel - 1) + 1 := rfl
  rw [hfuel]
  exact evalObjectPredFuel_outlaw ops g env v hoist (defaultEvalFuel - 1)

/-- CR 700.12: Evaluating `ObjectPred.outlaw` is independent of Layer 5–7 `CharacteristicOps`
(colors, keywords, P/T) and `HoistedPredCtx`, depending purely on Layer-4 subtypes. -/
theorem evalObjectPredWith_outlaw_ops_indep (ops1 ops2 : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist1 hoist2 : HoistedPredCtx) :
    evalObjectPredWith ops1 g env v ObjectPred.outlaw hoist1 =
      evalObjectPredWith ops2 g env v ObjectPred.outlaw hoist2 := by
  rw [evalObjectPredWith_outlaw, evalObjectPredWith_outlaw]

/-- CR 700.12: Live-object characterization of `ObjectPred.outlaw`. -/
theorem evalObjectPredWith_live_outlaw (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (o : GameObject) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.live o) ObjectPred.outlaw hoist =
      ((boardState g env).subtypes o).any CardSubtype.isOutlawSubtype := by
  rw [evalObjectPredWith_outlaw]; rfl

/-- CR 700.12: When `env.lookBackState? = none`, live outlaw evaluation reads directly from `g`. -/
theorem evalObjectPredWith_live_outlaw_no_lookBack (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hlb : env.lookBackState? = none)
    (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.live o) ObjectPred.outlaw hoist =
      (g.subtypes o).any CardSubtype.isOutlawSubtype := by
  rw [evalObjectPredWith_live_outlaw]
  simp [boardState, hlb]

/-- CR 700.12 / CR 608.2h: Exact characterization of `ObjectPred.outlaw` on an LKI `EventObject`
snapshot. -/
theorem evalObjectPredWith_lki_outlaw (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (eo : EventObject) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.lki eo) ObjectPred.outlaw hoist =
      eo.subtypes.any CardSubtype.isOutlawSubtype := by
  rw [evalObjectPredWith_outlaw]; rfl

/-- CR 700.12: Exact negation characterization for `ObjectPred.not ObjectPred.outlaw`
(e.g. *Shoot the Sheriff*, *Caught in the Crossfire*). -/
theorem evalObjectPredWith_not_outlaw (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v (.not ObjectPred.outlaw) hoist =
      !((viewSubtypes (boardState g env) v).any CardSubtype.isOutlawSubtype) := by
  unfold evalObjectPredWith
  have hfuel : defaultEvalFuel = (defaultEvalFuel - 2) + 2 := rfl
  rw [hfuel, evalObjectPredFuel.eq_def]
  exact congrArg (!·) (evalObjectPredFuel_outlaw ops g env v hoist (defaultEvalFuel - 2))

/-- CR 700.12: Live negation characterization for `ObjectPred.not ObjectPred.outlaw`. -/
theorem evalObjectPredWith_live_not_outlaw (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (o : GameObject) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.live o) (.not ObjectPred.outlaw) hoist =
      !(((boardState g env).subtypes o).any CardSubtype.isOutlawSubtype) := by
  rw [evalObjectPredWith_not_outlaw]; rfl

/-- CR 700.12 / CR 608.2h: LKI negation characterization for `ObjectPred.not ObjectPred.outlaw`. -/
theorem evalObjectPredWith_lki_not_outlaw (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (eo : EventObject) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.lki eo) (.not ObjectPred.outlaw) hoist =
      !(eo.subtypes.any CardSubtype.isOutlawSubtype) := by
  rw [evalObjectPredWith_not_outlaw]; rfl

theorem evalObjectPredWith_outlaw_of_mem (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) {s : CardSubtype}
    (hmem : s ∈ viewSubtypes (boardState g env) v) (hout : s.isOutlawSubtype = true) :
    evalObjectPredWith ops g env v ObjectPred.outlaw hoist = true := by
  rw [evalObjectPredWith_outlaw]
  exact array_any_iff_exists_mem.mpr ⟨s, hmem, hout⟩

theorem evalObjectPredWith_outlaw_of_assassin (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx)
    (h : CardSubtype.assassin ∈ viewSubtypes (boardState g env) v) :
    evalObjectPredWith ops g env v ObjectPred.outlaw hoist = true :=
  evalObjectPredWith_outlaw_of_mem ops g env v hoist h CardSubtype.assassin_isOutlawSubtype

theorem evalObjectPredWith_outlaw_of_mercenary (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx)
    (h : CardSubtype.mercenary ∈ viewSubtypes (boardState g env) v) :
    evalObjectPredWith ops g env v ObjectPred.outlaw hoist = true :=
  evalObjectPredWith_outlaw_of_mem ops g env v hoist h CardSubtype.mercenary_isOutlawSubtype

theorem evalObjectPredWith_outlaw_of_pirate (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx)
    (h : CardSubtype.pirate ∈ viewSubtypes (boardState g env) v) :
    evalObjectPredWith ops g env v ObjectPred.outlaw hoist = true :=
  evalObjectPredWith_outlaw_of_mem ops g env v hoist h CardSubtype.pirate_isOutlawSubtype

theorem evalObjectPredWith_outlaw_of_rogue (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx)
    (h : CardSubtype.rogue ∈ viewSubtypes (boardState g env) v) :
    evalObjectPredWith ops g env v ObjectPred.outlaw hoist = true :=
  evalObjectPredWith_outlaw_of_mem ops g env v hoist h CardSubtype.rogue_isOutlawSubtype

theorem evalObjectPredWith_outlaw_of_warlock (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx)
    (h : CardSubtype.warlock ∈ viewSubtypes (boardState g env) v) :
    evalObjectPredWith ops g env v ObjectPred.outlaw hoist = true :=
  evalObjectPredWith_outlaw_of_mem ops g env v hoist h CardSubtype.warlock_isOutlawSubtype

/-- CR 700.12 exclusivity: An object lacking all five outlaw subtypes is not an outlaw. -/
theorem evalObjectPredWith_outlaw_false_of_none (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx)
    (hnone : ∀ s ∈ viewSubtypes (boardState g env) v, s.isOutlawSubtype = false) :
    evalObjectPredWith ops g env v ObjectPred.outlaw hoist = false := by
  rw [evalObjectPredWith_outlaw]
  apply Bool.eq_false_iff.mpr
  intro hany
  rcases array_any_iff_exists_mem.mp hany with ⟨s, hmem, hout⟩
  rw [hnone s hmem] at hout
  cases hout

/-- CR 700.12 (*Shoot the Sheriff*): Exact evaluation of `"non-outlaw creature"`
(`.all #[.not ObjectPred.outlaw, .hasType .creature]`). -/
theorem evalObjectPredWith_nonOutlaw_creature (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v (.all #[.not ObjectPred.outlaw, .hasType .creature]) hoist =
      (!((viewSubtypes (boardState g env) v).any CardSubtype.isOutlawSubtype) &&
        (viewTypes (boardState g env) v).contains .creature) := by
  unfold evalObjectPredWith
  have hfuel : defaultEvalFuel = (defaultEvalFuel - 3) + 3 := rfl
  rw [hfuel, evalObjectPredFuel.eq_def]
  change (#[ObjectPred.not ObjectPred.outlaw, .hasType .creature] : Array ObjectPred).all
      (fun q => evalObjectPredFuel ops g env v q hoist ((defaultEvalFuel - 3) + 2)) = _
  rw [← Array.all_toList]
  change ([ObjectPred.not ObjectPred.outlaw, .hasType .creature] : List ObjectPred).all
      (fun q => evalObjectPredFuel ops g env v q hoist ((defaultEvalFuel - 3) + 2)) = _
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  have h1 : evalObjectPredFuel ops g env v (.not ObjectPred.outlaw) hoist
      ((defaultEvalFuel - 3) + 2) =
      !((viewSubtypes (boardState g env) v).any CardSubtype.isOutlawSubtype) := by
    rw [evalObjectPredFuel.eq_def]
    exact congrArg (!·) (evalObjectPredFuel_outlaw ops g env v hoist (defaultEvalFuel - 3))
  have h2 : evalObjectPredFuel ops g env v (.hasType .creature) hoist
      ((defaultEvalFuel - 3) + 2) = (viewTypes (boardState g env) v).contains .creature := by
    rw [evalObjectPredFuel.eq_def]; rfl
  rw [h1, h2]

/-- CR 700.12 (*Caught in the Crossfire*, *Back in Town*): Exact evaluation of `"outlaw creature"`
(`.all #[ObjectPred.outlaw, .hasType .creature]`). -/
theorem evalObjectPredWith_outlaw_creature (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v (.all #[ObjectPred.outlaw, .hasType .creature]) hoist =
      ((viewSubtypes (boardState g env) v).any CardSubtype.isOutlawSubtype &&
        (viewTypes (boardState g env) v).contains .creature) := by
  unfold evalObjectPredWith
  have hfuel : defaultEvalFuel = (defaultEvalFuel - 2) + 2 := rfl
  rw [hfuel, evalObjectPredFuel.eq_def]
  change (#[ObjectPred.outlaw, .hasType .creature] : Array ObjectPred).all
      (fun q => evalObjectPredFuel ops g env v q hoist ((defaultEvalFuel - 2) + 1)) = _
  rw [← Array.all_toList]
  change ([ObjectPred.outlaw, .hasType .creature] : List ObjectPred).all
      (fun q => evalObjectPredFuel ops g env v q hoist ((defaultEvalFuel - 2) + 1)) = _
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [evalObjectPredFuel_outlaw]
  have h2 : evalObjectPredFuel ops g env v (.hasType .creature) hoist
      ((defaultEvalFuel - 2) + 1) = (viewTypes (boardState g env) v).contains .creature := by
    rw [evalObjectPredFuel.eq_def]; rfl
  rw [h2]

/-- CR 700.12 / CR 112.1 (*Double Down*, *Discreet Retreat*): Exact evaluation of `"outlaw spell"`
(`.all #[ObjectPred.outlaw, .isKind .spell]`). -/
theorem evalObjectPredWith_outlaw_spell (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v (.all #[ObjectPred.outlaw, .isKind .spell]) hoist =
      ((viewSubtypes (boardState g env) v).any CardSubtype.isOutlawSubtype &&
        evalObjectPredFuel ops g env v (.isKind .spell) hoist (defaultEvalFuel - 1)) := by
  unfold evalObjectPredWith
  have hfuel : defaultEvalFuel = (defaultEvalFuel - 2) + 2 := rfl
  rw [hfuel, evalObjectPredFuel.eq_def]
  change (#[ObjectPred.outlaw, .isKind .spell] : Array ObjectPred).all
      (fun q => evalObjectPredFuel ops g env v q hoist ((defaultEvalFuel - 2) + 1)) = _
  rw [← Array.all_toList]
  change ([ObjectPred.outlaw, .isKind .spell] : List ObjectPred).all
      (fun q => evalObjectPredFuel ops g env v q hoist ((defaultEvalFuel - 2) + 1)) = _
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [evalObjectPredFuel_outlaw]
  rfl

/-- CR 700.12 / CR 700.12a: Exact evaluation of `.all #[ObjectPred.outlaw, .controlledBy .you]`
on a live object with `env.lookBackState? = none`. -/
theorem evalObjectPredFuel_outlaw_controlledBy_you (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hlb : env.lookBackState? = none)
    (hoist : HoistedPredCtx) (fuel : Nat) :
    evalObjectPredFuel ops g env (.live o)
        (.all #[ObjectPred.outlaw, .controlledBy .you]) hoist (fuel + 4) =
      ((g.subtypes o).any CardSubtype.isOutlawSubtype &&
        (g.controllerOf o).any (fun p => g.stillInGame p && p == env.controller)) := by
  rw [evalObjectPredFuel.eq_def]
  change (#[ObjectPred.outlaw, .controlledBy .you] : Array ObjectPred).all
      (fun q => evalObjectPredFuel ops g env (.live o) q hoist (fuel + 3)) = _
  rw [← Array.all_toList]
  change ([ObjectPred.outlaw, .controlledBy .you] : List ObjectPred).all
      (fun q => evalObjectPredFuel ops g env (.live o) q hoist (fuel + 3)) = _
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [evalObjectPredFuel_outlaw]
  have hctrl :
      evalObjectPredFuel ops g env (.live o) (.controlledBy .you) hoist (fuel + 3) =
        (g.controllerOf o).any (fun p => g.stillInGame p && p == env.controller) := by
    rw [evalObjectPredFuel.eq_def]
    simp only [boardState, hlb, Option.getD_none, viewController?, ObjectView.isLive, Bool.not_true]
    cases hco : g.controllerOf o with
    | none => rfl
    | some p =>
      simp only [Option.any_some]
      rw [matchesPlayerFilterFuel.eq_def]
      simp only [boardState, hlb, Option.getD_none, Bool.false_or, PlayerFilter.you,
        matchesPlayerRelation]
      rw [evalPlayerPredFuel.eq_def]
      cases hst : g.stillInGame p <;> simp [boardState, hlb, hst, evalPlayerPredLeaf]
  rw [hctrl]
  simp [boardState, hlb, viewSubtypes]

/-- CR 700.12 / CR 700.12a: Exact evaluation of `evalObjectPredWith` on
`.all #[ObjectPred.outlaw, .controlledBy .you]` for a live object with no look-back override. -/
theorem evalObjectPredWith_outlaw_controlledBy_you (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hlb : env.lookBackState? = none)
    (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.live o)
        (.all #[ObjectPred.outlaw, .controlledBy .you]) hoist =
      ((g.subtypes o).any CardSubtype.isOutlawSubtype &&
        (g.controllerOf o).any (fun p => g.stillInGame p && p == env.controller)) := by
  unfold evalObjectPredWith
  have hfuel : defaultEvalFuel = (defaultEvalFuel - 4) + 4 := rfl
  rw [hfuel]
  exact evalObjectPredFuel_outlaw_controlledBy_you ops g env o hlb hoist (defaultEvalFuel - 4)

/-- CR 700.12 / CR 608.2h: A frozen LKI `GameObject` (`o.isLkiSnapshot = true`) evaluates
`ObjectPred.outlaw` directly from its frozen `printed.subtypes`. -/
theorem evalObjectPredWith_live_lkiSnapshot_outlaw (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hlki : o.isLkiSnapshot = true)
    (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.live o) ObjectPred.outlaw hoist =
      o.printed.subtypes.any CardSubtype.isOutlawSubtype := by
  rw [evalObjectPredWith_live_outlaw]
  have hsub : (boardState g env).subtypes o = o.printed.subtypes := by
    unfold Game.subtypes Game.evalLayer4 Game.evalLayer4Full
    simp [hlki]
  rw [hsub]

/-! #### CR 700.12a Battlefield-Only Controlled Outlaws (`"outlaws you control"`) -/

private theorem predMentionsPhasedOut_outlaw_ctrl :
    predMentionsPhasedOut (.all #[ObjectPred.outlaw, .controlledBy .you]) = false := by
  rw [predMentionsPhasedOut.eq_def]
  have h1 : predMentionsPhasedOut ObjectPred.outlaw = false := by
    rw [ObjectPred.outlaw_eq, predMentionsPhasedOut.eq_def]
  have h2 : predMentionsPhasedOut (.controlledBy .you) = false := by
    rw [predMentionsPhasedOut.eq_def]
  change (Array.attach #[ObjectPred.outlaw, .controlledBy .you]).any
      (fun p => predMentionsPhasedOut p.1) = false
  rw [← Array.any_toList]
  have hlist : ∀ (xs : List { x : ObjectPred // x ∈ #[ObjectPred.outlaw, .controlledBy .you] }),
      xs.any (fun p => predMentionsPhasedOut p.1) =
        (xs.map Subtype.val).any predMentionsPhasedOut := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih => simp only [List.any_cons, List.map_cons, ih]
  rw [hlist]
  have hmap : (Array.attach #[ObjectPred.outlaw, .controlledBy .you]).toList.map Subtype.val =
      [ObjectPred.outlaw, .controlledBy .you] := by simp
  rw [hmap]
  simp [h1, h2]

private theorem attachedToHostExprs_outlaw_ctrl :
    attachedToHostExprs (.all #[ObjectPred.outlaw, .controlledBy .you]) = #[] := by
  rw [attachedToHostExprs.eq_def]
  have h1 : attachedToHostExprs ObjectPred.outlaw = #[] := by
    rw [ObjectPred.outlaw_eq, attachedToHostExprs.eq_def]
  have h2 : attachedToHostExprs (.controlledBy .you) = #[] := by
    rw [attachedToHostExprs.eq_def]
  change (Array.attach #[ObjectPred.outlaw, .controlledBy .you]).foldl
      (fun a p => a ++ attachedToHostExprs p.1) #[] = #[]
  rw [← Array.foldl_toList]
  have hfold : ∀ (xs : List { x : ObjectPred // x ∈ #[ObjectPred.outlaw, .controlledBy .you] })
      (init : Array ObjectExpr),
      xs.foldl (fun a p => a ++ attachedToHostExprs p.1) init =
        (xs.map Subtype.val).foldl (fun a p => a ++ attachedToHostExprs p) init := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x rest ih => intro init; simp only [List.foldl_cons, List.map_cons]; exact ih _
  rw [hfold]
  have hmap : (Array.attach #[ObjectPred.outlaw, .controlledBy .you]).toList.map Subtype.val =
      [ObjectPred.outlaw, .controlledBy .you] := by simp
  rw [hmap]
  simp [h1, h2]

private theorem predHasHoistableRefs_outlaw_ctrl :
    predHasHoistableRefs (.all #[ObjectPred.outlaw, .controlledBy .you]) = false := by
  rw [predHasHoistableRefs.eq_def]
  have h1 : predHasHoistableRefs ObjectPred.outlaw = false := by
    rw [ObjectPred.outlaw_eq, predHasHoistableRefs.eq_def]
  have h2 : predHasHoistableRefs (.controlledBy .you) = false := by
    rw [predHasHoistableRefs.eq_def]
  change (Array.attach #[ObjectPred.outlaw, .controlledBy .you]).any
      (fun p => predHasHoistableRefs p.1) = false
  rw [← Array.any_toList]
  have hlist : ∀ (xs : List { x : ObjectPred // x ∈ #[ObjectPred.outlaw, .controlledBy .you] }),
      xs.any (fun p => predHasHoistableRefs p.1) =
        (xs.map Subtype.val).any predHasHoistableRefs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih => simp only [List.any_cons, List.map_cons, ih]
  rw [hlist]
  have hmap : (Array.attach #[ObjectPred.outlaw, .controlledBy .you]).toList.map Subtype.val =
      [ObjectPred.outlaw, .controlledBy .you] := by simp
  rw [hmap]
  simp [h1, h2]

private theorem collectInZonesCandidates_battlefield_clean (ops : CharacteristicOps) (st : Game)
    (env : EvalEnv) (owners : Array PlayerId) (hlki : env.lkiObjects = #[]) :
    collectInZonesCandidates ops st env #[.battlefield] false owners false #[] #[] =
      ((st.battlefield.filter ops.ok).map ObjectView.live, false) := by
  unfold collectInZonesCandidates
  rw [hlki]
  have hforIn : ∀ (xs : List GameObject) (init : Array ObjectView),
      (forIn (m := Id) xs init fun o acc =>
        if ops.ok o = true then ForInStep.yield (acc.push (.live o))
        else ForInStep.yield acc) =
      init ++ (xs.filter ops.ok).toArray.map ObjectView.live := by
    intro xs
    induction xs with
    | nil => intro init; simp [pure]
    | cons x rest ih =>
      intro init
      simp only [List.forIn_cons]
      cases hok : ops.ok x with
      | true =>
        simp only [↓reduceIte, bind]
        rw [ih (init.push (.live x))]
        apply Array.toList_inj.mp
        simp [hok]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind]
        rw [ih init]
        simp [hok]
  have hloop :
      (forIn (m := Id) st.battlefield (#[] : Array ObjectView) fun o acc =>
        if ops.ok o = true then ForInStep.yield (acc.push (.live o))
        else ForInStep.yield acc) =
      (st.battlefield.filter ops.ok).map ObjectView.live := by
    rw [← Array.forIn_toList, hforIn st.battlefield.toList #[]]
    apply Array.toList_inj.mp
    simp
  simp only [Id.run, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
    bind, pure, Array.filter_empty, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Array.contains_empty, Bool.and_false, Bool.not_false, Bool.and_true,
    Array.any_empty, Bool.true_or]
  rw [Array.forIn_toList]
  exact congrArg (fun a => (a, false)) hloop

/-- CR 700.12 & CR 700.12a: Exact evaluation of `"outlaws you control"`
(`.inZones .battlefield (.all #[ObjectPred.outlaw, .controlledBy .you])`) when
`env.lookBackState? = none` and `env.lkiObjects = #[]`: filters `g.battlefield` (phased-in
battlefield permanents only) to those satisfying `ops.ok`, having an outlaw subtype, and
controlled by living `env.controller`. -/
theorem evalObjectsWith_outlawsYouControl_eq (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[]) :
    evalObjectsWith ops g env
        (.inZones .battlefield (.all #[ObjectPred.outlaw, .controlledBy .you])) =
      ((g.battlefield.filter ops.ok).map ObjectView.live).filter fun v =>
        match v with
        | .live o =>
          (g.subtypes o).any CardSubtype.isOutlawSubtype &&
            (g.controllerOf o).any (fun p => g.stillInGame p && p == env.controller)
        | .lki _ => false := by
  unfold evalObjectsWith
  have hfuel : defaultEvalFuel = (defaultEvalFuel - 6) + 6 := rfl
  rw [hfuel, evalObjectsFuel.eq_def]
  change evalInZonesFuel ops g env #[.battlefield] false ((boardState g env).players.map (·.id))
      (.all #[ObjectPred.outlaw, .controlledBy .you]) (fun _ => true) ((defaultEvalFuel - 6) + 5) = _
  rw [evalInZonesFuel.eq_def]
  have hcb : (#[ZoneKind.battlefield].contains .battlefield) = true := by
    unfold Array.contains
    rw [← Array.any_toList]
    rfl
  simp only [boardState, hlb, Option.getD_none, predMentionsPhasedOut_outlaw_ctrl, Bool.not_false,
    attachedToHostExprs_outlaw_ctrl, hcb, Array.isEmpty_empty, ↓reduceIte, Bool.true_and]
  rw [collectInZonesCandidates_battlefield_clean ops g env _ hlki]
  dsimp only
  cases hemp : ((g.battlefield.filter ops.ok).map ObjectView.live).isEmpty with
  | true =>
    have hEq : (g.battlefield.filter ops.ok).map ObjectView.live = #[] :=
      Array.isEmpty_iff.mp hemp
    rw [hEq]
    simp
  | false =>
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte, predHasHoistableRefs_outlaw_ctrl,
      Bool.and_false, Bool.not_false, Array.size_singleton, beq_self_eq_true,
      Bool.true_or, Bool.and_true]
    have hpredEq : ∀ v ∈ ((g.battlefield.filter ops.ok).map ObjectView.live),
        evalObjectPredFuel ops g env v (.all #[ObjectPred.outlaw, .controlledBy .you]) {}
            ((defaultEvalFuel - 6) + 4) =
          match v with
          | .live o =>
            (g.subtypes o).any CardSubtype.isOutlawSubtype &&
              (g.controllerOf o).any (fun p => g.stillInGame p && p == env.controller)
          | .lki _ => false := by
      intro v hv
      rcases Array.mem_map.mp hv with ⟨o, _, rfl⟩
      exact evalObjectPredFuel_outlaw_controlledBy_you ops g env o hlb {} (defaultEvalFuel - 6)
    apply Array.toList_inj.mp
    simp only [Array.toList_filter]
    have hlist : ∀ (xs : List ObjectView) (p q : ObjectView → Bool),
        (∀ x ∈ xs, p x = q x) → xs.filter p = xs.filter q := by
      intro xs p q hpq
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.filter_cons, hpq x List.mem_cons_self]
        rw [ih (fun y hy => hpq y (List.mem_cons_of_mem x hy))]
    exact hlist ((g.battlefield.filter ops.ok).map ObjectView.live).toList
      (fun v => evalObjectPredFuel ops g env v (.all #[ObjectPred.outlaw, .controlledBy .you]) {}
        ((defaultEvalFuel - 6) + 4))
      (fun v => match v with
        | .live o =>
          (g.subtypes o).any CardSubtype.isOutlawSubtype &&
            (g.controllerOf o).any (fun p => g.stillInGame p && p == env.controller)
        | .lki _ => false)
      (fun v hv => hpredEq v (Array.mem_toList_iff.mp hv))

/-- CR 700.12 & CR 700.12a: Exact membership characterization of `"outlaws you control"`:
a view `v` is returned iff `v = .live o` for a phased-in battlefield permanent `o ∈ g.battlefield`
satisfying `ops.ok o`, controlled by living `env.controller`, and having at least one of the five
outlaw creature subtypes. -/
theorem evalObjectsWith_outlawsYouControl_mem_iff (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (v : ObjectView) :
    v ∈ evalObjectsWith ops g env
        (.inZones .battlefield (.all #[ObjectPred.outlaw, .controlledBy .you])) ↔
      ∃ o ∈ g.battlefield, v = .live o ∧ ops.ok o = true ∧
        (g.subtypes o).any CardSubtype.isOutlawSubtype = true ∧
        (g.controllerOf o).any (fun p => g.stillInGame p && p == env.controller) = true := by
  rw [evalObjectsWith_outlawsYouControl_eq ops g env hlb hlki]
  constructor
  · intro hv
    have ⟨hmem, hpred⟩ := Array.mem_filter.mp hv
    rcases Array.mem_map.mp hmem with ⟨o, hoFilt, rfl⟩
    have ⟨hoBf, hok⟩ := Array.mem_filter.mp hoFilt
    have ⟨hout, hctrl⟩ := Bool.and_eq_true _ _ |>.mp hpred
    exact ⟨o, hoBf, rfl, hok, hout, hctrl⟩
  · rintro ⟨o, hoBf, rfl, hok, hout, hctrl⟩
    apply Array.mem_filter.mpr
    refine ⟨Array.mem_map.mpr ⟨o, Array.mem_filter.mpr ⟨hoBf, hok⟩, rfl⟩, ?_⟩
    simp [hout, hctrl]

/-- CR 700.12a: Every object matched by `"outlaws you control"` is a live, phased-in permanent on
`Zone.battlefield` (never a stack outlaw spell, graveyard/exile/hand/library outlaw card, or
phased-out outlaw permanent). -/
theorem evalObjectsWith_outlawsYouControl_only_battlefield_permanents (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (v : ObjectView)
    (hv : v ∈ evalObjectsWith ops g env
      (.inZones .battlefield (.all #[ObjectPred.outlaw, .controlledBy .you]))) :
    ∃ o ∈ g.objects, v = .live o ∧ o.zone = .battlefield ∧ o.status.phasedOut = false ∧
      (g.subtypes o).any CardSubtype.isOutlawSubtype = true := by
  rcases (evalObjectsWith_outlawsYouControl_mem_iff ops g env hlb hlki v).mp hv with
    ⟨o, hoBf, rfl, _, hout, _⟩
  unfold Game.battlefield at hoBf
  have ⟨hoZone, hnotPhased⟩ := Array.mem_filter.mp hoBf
  have hphFalse : o.status.phasedOut = false := by
    cases h : o.status.phasedOut
    · rfl
    · rw [h] at hnotPhased; cases hnotPhased
  have hkindBf : ∀ z : Zone, (z.kind == .battlefield) = true → z = .battlefield := by
    intro z hz
    cases z <;> first | rfl | (simp [Zone.kind] at hz; exact absurd hz (by decide))
  have hfindMem : ∀ (id : ObjectId), g.findObject? id = some o → o ∈ g.objects := by
    intro id hf
    unfold Game.findObject? at hf
    cases hidx : g.findObjectIdx? id with
    | none => simp [hidx] at hf
    | some i =>
      have hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
      simp only [hidx, Array.getElem?_eq_getElem hi, Option.some.injEq] at hf
      rw [← hf]
      exact Array.getElem_mem hi
  have hoMem : o ∈ g.objects ∧ o.zone = .battlefield := by
    unfold Game.zoneObjects at hoZone
    dsimp only at hoZone
    split at hoZone
    · split at hoZone
      · rcases Array.mem_filterMap.mp hoZone with ⟨id, _, hres⟩
        cases hfo : g.findObject? id with
        | none => simp [hfo] at hres
        | some o' =>
          simp only [hfo] at hres
          split at hres
          · rename_i hzk
            cases hres
            exact ⟨hfindMem id hfo, hkindBf o.zone hzk⟩
          · cases hres
      · have ⟨hin, hzk⟩ := Array.mem_filter.mp hoZone
        exact ⟨hin, hkindBf o.zone hzk⟩
    · have ⟨hin, hzk⟩ := Array.mem_filter.mp hoZone
      exact ⟨hin, hkindBf o.zone hzk⟩
  exact ⟨o, hoMem.1, rfl, hoMem.2, hphFalse, hout⟩

/-- CR 700.12a: A noncreature Kindred permanent on the battlefield controlled by `env.controller`
with an outlaw subtype (e.g. a Kindred Artifact — Rogue) IS included in `"outlaws you control"`
(because CR 700.12a covers all outlaw permanents, not only outlaw creatures). -/
theorem evalObjectsWith_outlawsYouControl_includes_kindred_permanent (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (o : GameObject) (hoBf : o ∈ g.battlefield) (hok : ops.ok o = true)
    (hctrl : g.controllerOf o = some env.controller) (hliving : g.stillInGame env.controller = true)
    {s : CardSubtype} (hsub : s ∈ g.subtypes o) (hout : s.isOutlawSubtype = true) :
    ObjectView.live o ∈ evalObjectsWith ops g env
        (.inZones .battlefield (.all #[ObjectPred.outlaw, .controlledBy .you])) := by
  refine (evalObjectsWith_outlawsYouControl_mem_iff ops g env hlb hlki (.live o)).mpr
    ⟨o, hoBf, rfl, hok, array_any_iff_exists_mem.mpr ⟨s, hsub, hout⟩, ?_⟩
  simp only [hctrl, Option.any_some, hliving, Bool.true_and]
  cases env.controller with
  | mk idx => exact beq_self_eq_true idx

/-- CR 700.12 / OTJ Ruling 10496 single-counting bound: Every battlefield permanent appears at most
once in `"outlaws you control"` even if it has two or all five outlaw creature types. -/
theorem evalObjectsWith_outlawsYouControl_size_le_battlefield (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[]) :
    (evalObjectsWith ops g env
        (.inZones .battlefield (.all #[ObjectPred.outlaw, .controlledBy .you]))).size ≤
      g.battlefield.size := by
  rw [evalObjectsWith_outlawsYouControl_eq ops g env hlb hlki]
  calc
    (((g.battlefield.filter ops.ok).map ObjectView.live).filter _).size
        ≤ ((g.battlefield.filter ops.ok).map ObjectView.live).size := Array.size_filter_le
    _ = (g.battlefield.filter ops.ok).size := Array.size_map
    _ ≤ g.battlefield.size := Array.size_filter_le

/-! ### 4. CR 700.12 Runtime Full & Layer 5–7 Static/Trigger Evaluators -/

/-- CR 700.12: Full post-Layer-7 `EvalExpr.evalObjectPred` on `ObjectPred.outlaw`. -/
theorem evalObjectPred_outlaw (g : Game) (env : EvalEnv) (v : ObjectView) :
    evalObjectPred g env v ObjectPred.outlaw =
      (viewSubtypes (boardState g env) v).any CardSubtype.isOutlawSubtype :=
  evalObjectPredWith_outlaw fullOps g env v {}

/-- CR 700.12: Full post-Layer-7 `EvalExpr.evalObjectPred` on a live object with no look-back
override. -/
theorem evalObjectPred_live_outlaw (g : Game) (env : EvalEnv) (o : GameObject)
    (hlb : env.lookBackState? = none) :
    evalObjectPred g env (.live o) ObjectPred.outlaw =
      (g.subtypes o).any CardSubtype.isOutlawSubtype :=
  evalObjectPredWith_live_outlaw_no_lookBack fullOps g env o hlb {}

/-- CR 700.12 / CR 608.2h: Full post-Layer-7 `EvalExpr.evalObjectPred` on an LKI `EventObject`. -/
theorem evalObjectPred_lki_outlaw (g : Game) (env : EvalEnv) (eo : EventObject) :
    evalObjectPred g env (.lki eo) ObjectPred.outlaw =
      eo.subtypes.any CardSubtype.isOutlawSubtype :=
  evalObjectPredWith_lki_outlaw fullOps g env eo {}

/-- CR 700.12: Full post-Layer-7 `EvalExpr.evalObjectPred` on `ObjectPred.not ObjectPred.outlaw`. -/
theorem evalObjectPred_not_outlaw (g : Game) (env : EvalEnv) (v : ObjectView) :
    evalObjectPred g env v (.not ObjectPred.outlaw) =
      !((viewSubtypes (boardState g env) v).any CardSubtype.isOutlawSubtype) :=
  evalObjectPredWith_not_outlaw fullOps g env v {}

end EvalExpr

namespace Game

/-- CR 700.12: `Game.evalStaticPredCore` on `ObjectPred.outlaw`. -/
theorem evalStaticPredCore_outlaw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (colorOf : GameObject → ColorSet) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) :
    g.evalStaticPredCore src srcCtrl target ObjectPred.outlaw colorOf ok ptOf? kwOf?
        triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility? =
      (g.subtypes target).any CardSubtype.isOutlawSubtype := by
  unfold evalStaticPredCore
  exact EvalExpr.evalObjectPredWith_live_outlaw_no_lookBack _ g _ target rfl {}

/-- CR 700.12: Layer-5 `Game.evalStaticPredL5` on `ObjectPred.outlaw`. -/
theorem evalStaticPredL5_outlaw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) :
    g.evalStaticPredL5 src srcCtrl target ObjectPred.outlaw ok ptOf? kwOf?
        triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility? =
      (g.subtypes target).any CardSubtype.isOutlawSubtype := by
  unfold evalStaticPredL5
  exact evalStaticPredCore_outlaw g src srcCtrl target g.colors ok ptOf? kwOf?
    triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility?

/-- CR 700.12: Full post-Layer-7 `Game.evalStaticPredFull` on `ObjectPred.outlaw`. -/
theorem evalStaticPredFull_outlaw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (ok : GameObject → Bool := fun _ => true) :
    g.evalStaticPredFull src srcCtrl target ObjectPred.outlaw ok =
      (g.subtypes target).any CardSubtype.isOutlawSubtype := by
  unfold evalStaticPredFull
  exact evalStaticPredL5_outlaw g src srcCtrl target ok _ _ _ _ _ _ _

/-- CR 700.12 / CR 603.2: Trigger predicate evaluator `Game.evalTriggerPred` on
`ObjectPred.outlaw`, covering both plain triggers and `TriggerMatchCtx`-bound triggers. -/
theorem evalTriggerPred_outlaw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target ObjectPred.outlaw triggerSubject? matchCtx? =
      (g.subtypes target).any CardSubtype.isOutlawSubtype := by
  unfold evalTriggerPred
  cases matchCtx? with
  | none =>
    exact evalStaticPredL5_outlaw g src srcCtrl target (fun _ => true) _ _ _ _ _ _ _
  | some _ =>
    exact EvalExpr.evalObjectPredWith_live_outlaw_no_lookBack _ g _ target rfl {}

/-- CR 700.12 / CR 603.2: Trigger predicate evaluator `Game.evalTriggerPred` on
`ObjectPred.not ObjectPred.outlaw`. -/
theorem evalTriggerPred_not_outlaw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.not ObjectPred.outlaw) triggerSubject? matchCtx? =
      !((g.subtypes target).any CardSubtype.isOutlawSubtype) := by
  unfold evalTriggerPred
  cases matchCtx? with
  | none =>
    unfold evalStaticPredL5 evalStaticPredCore
    rw [EvalExpr.evalObjectPredWith_live_not_outlaw]
    rfl
  | some _ =>
    dsimp only
    rw [EvalExpr.evalObjectPredWith_live_not_outlaw]
    rfl

/-- CR 700.12 / CR 613.1f: Layer-6 dependency-aware `evalStaticPredMaybeTargetKw` resolves
`ObjectPred.outlaw` deterministically (`some ...`) without depending on the target's Layer-6
keywords (covering e.g. *At Knifepoint*, *Hellspur Posse Boss*, *Vihaan, Goldwaker*). -/
theorem evalStaticPredMaybeTargetKw_outlaw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    g.evalStaticPredMaybeTargetKw src srcCtrl target ObjectPred.outlaw ok ptOf?
        peerKwOf? peerHasKwExtra? =
      some ((g.subtypes target).any CardSubtype.isOutlawSubtype) := by
  rw [ObjectPred.outlaw_eq, evalStaticPredMaybeTargetKw.eq_def]
  dsimp only
  rw [predMentionsKeyword_isKind .outlaw]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact congrArg some (evalStaticPredL5_outlaw g src srcCtrl target ok ptOf? _ _ _ _ _ _)

/-- CR 700.12 / CR 613.1f: Layer-6 dependency-aware `evalStaticPredMaybeTargetKw` resolves
`ObjectPred.not ObjectPred.outlaw` deterministically (`some (!...)`). -/
theorem evalStaticPredMaybeTargetKw_not_outlaw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    g.evalStaticPredMaybeTargetKw src srcCtrl target (.not ObjectPred.outlaw) ok ptOf?
        peerKwOf? peerHasKwExtra? =
      some !((g.subtypes target).any CardSubtype.isOutlawSubtype) := by
  rw [evalStaticPredMaybeTargetKw.eq_def]
  dsimp only
  rw [evalStaticPredMaybeTargetKw_outlaw g src srcCtrl target ok ptOf? peerKwOf? peerHasKwExtra?]
  rfl

/-! ### 5. CR 700.12 / CR 708.2a Face-Down Masking & CR 608.2h `Game.snapshot` Agreement -/

/-- CR 708.2a / CR 700.12: Any face-down masked permanent or spell (`isFaceDownMasked o = true`,
whether a 2/2 Morph/Manifest/Disguise/Cloak creature or a face-down Forest land) has no outlaw
subtypes in its Layer 1 copiable values. -/
theorem copiableValues_faceDownMasked_not_outlaw (g : Game) (o : GameObject)
    (hfd : isFaceDownMasked o = true) :
    (g.copiableValues o).subtypes.any CardSubtype.isOutlawSubtype = false := by
  unfold copiableValues
  simp only [hfd, ↓reduceIte]
  cases o.status.faceDownForest with
  | true =>
    simp only [↓reduceIte]
    apply Bool.eq_false_iff.mpr
    intro hany
    rcases array_any_iff_exists_mem.mp hany with ⟨s, hmem, hout⟩
    have hlist : s ∈ [CardSubtype.forest] := by simpa using hmem
    simp only [List.mem_singleton] at hlist
    subst hlist
    exact (CardSubtype.outlaw_subtypes_not_mem_landSubtypes hout).2.2
      (by unfold CardSubtype.basicLandSubtypes; simp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases o.status.faceDownCyberman with
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_false_iff.mpr
      intro hany
      rcases array_any_iff_exists_mem.mp hany with ⟨s, hmem, hout⟩
      have hlist : s ∈ [CardSubtype.ofName "Cyberman"] := by simpa using hmem
      simp only [List.mem_singleton] at hlist
      have heng : s.englishName = "Cyberman" := by rw [hlist, CardSubtype.ofName_englishName]
      rcases (CardSubtype.isOutlawSubtype_iff s).mp hout with rfl | rfl | rfl | rfl | rfl
      · rw [CardSubtype.assassin_englishName] at heng; exact absurd heng (by decide)
      · rw [CardSubtype.mercenary_englishName] at heng; exact absurd heng (by decide)
      · rw [CardSubtype.pirate_englishName] at heng; exact absurd heng (by decide)
      · rw [CardSubtype.rogue_englishName] at heng; exact absurd heng (by decide)
      · rw [CardSubtype.warlock_englishName] at heng; exact absurd heng (by decide)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp

/-- CR 708.2a / CR 700.12: Any face-down masked permanent or spell has no outlaw subtypes in
`Game.baseCard`. -/
theorem baseCard_faceDownMasked_not_outlaw (g : Game) (o : GameObject)
    (hfd : isFaceDownMasked o = true) :
    (g.baseCard o).subtypes.any CardSubtype.isOutlawSubtype = false := by
  unfold baseCard
  have hsd : o.status.faceDown = true := by
    unfold isFaceDownMasked at hfd
    exact (Bool.and_eq_true _ _ |>.mp hfd).1
  simp only [hsd, Bool.not_true, Bool.and_false, Bool.false_and]
  exact copiableValues_faceDownMasked_not_outlaw g o hfd

/-- CR 708.2a / CR 700.12: A face-down 2/2 creature spell on the stack (`isFaceDownMasked o = true`,
`o.status.faceDownForest = false`, `isBestowAura o = false`) evaluates in
`evalLayer4NonBattlefield` with empty subtypes (never an outlaw), regardless of whether its
hidden front face is an Assassin, Mercenary, Pirate, Rogue, Warlock, or Changeling. -/
theorem evalLayer4NonBattlefield_faceDownMasked_not_outlaw (g : Game) (o : GameObject)
    (hfd : isFaceDownMasked o = true) (hfor : o.status.faceDownForest = false)
    (hcyb : o.status.faceDownCyberman = false)
    (hnb : isBestowAura o = false) :
    (g.evalLayer4NonBattlefield o).subtypes = #[] ∧
    (g.evalLayer4NonBattlefield o).subtypes.any CardSubtype.isOutlawSubtype = false := by
  unfold evalLayer4NonBattlefield
  have hsd : o.status.faceDown = true := by
    unfold isFaceDownMasked at hfd
    exact (Bool.and_eq_true _ _ |>.mp hfd).1
  have hbc : g.baseCard o =
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2),
        keywords := if o.status.faceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[] } := by
    unfold baseCard copiableValues
    simp only [hsd, Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte, hfd, hfor, hcyb,
      Bool.false_eq_true]
  simp only [hfd, ↓reduceIte, hnb, Bool.not_true, Bool.false_and, Bool.false_eq_true]
  rw [hbc]
  have hsubsEmpty : (if (g.evalLayer3 o).isEmpty then (#[] : Array CardSubtype)
      else (#[] : Array CardSubtype).map (TextChange.applySubtype (g.evalLayer3 o))) = #[] := by
    cases (g.evalLayer3 o).isEmpty <;> simp
  simp only [hsubsEmpty, Bool.true_or, ↓reduceIte, Array.foldl_empty, Array.filter_empty]
  split <;> simp

/-- CR 708.2a / CR 700.12: A face-down 2/2 permanent on the battlefield
(`o.isOnBattlefield = true`, `o.status.faceDown = true`, `o.status.faceDownForest = false`,
`o.isLkiSnapshot = false`, `isBestowAura o = false`) with no pending Layer-4 continuous effects
has empty subtypes and is not an outlaw (making it a non-outlaw creature, e.g. a legal target
for *Shoot the Sheriff*). -/
theorem evalLayer4Full_battlefield_faceDown_clean_not_outlaw (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hbf : o.isOnBattlefield = true)
    (hsd : o.status.faceDown = true) (hfor : o.status.faceDownForest = false)
    (hcyb : o.status.faceDownCyberman = false)
    (hnb : isBestowAura o = false)
    (hpend : (g.evalLayer4Prepare o none).pending = #[]) :
    (g.evalLayer4Full o).subtypes = #[] ∧
    (g.subtypes o).any CardSubtype.isOutlawSubtype = false := by
  have hsub : (g.evalLayer4Full o).subtypes = #[] := by
    unfold evalLayer4Full
    simp only [hlki, hbf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold evalLayer4Finish evalLayer4FinishWith
    rw [hpend]
    simp only [Array.isEmpty_empty, ↓reduceIte]
    unfold evalLayer4Prepare evalLayer4PrepareWith
    have hzone : o.zone = .battlefield := by
      unfold GameObject.isOnBattlefield at hbf
      cases hoz : o.zone <;> rw [hoz] at hbf <;>
        first | rfl | exact Bool.noConfusion (Bool.and_eq_true _ _ |>.mp hbf).1
    have hfd : isFaceDownMasked o = true := by
      unfold isFaceDownMasked
      rw [hsd, hzone]; decide
    have hfbc : g.fastBaseCard (none.getD g.layerSummary).hasCopy o =
        { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2),
          keywords := if o.status.faceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[] } := by
      unfold fastBaseCard baseCard copiableValues
      simp [hsd, hfd, hfor, hcyb]
    dsimp only
    simp only [hfbc, hsd, Bool.true_or, ↓reduceIte, hnb, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, Array.foldl_empty]
    have hsubsEmpty :
        (if (if (none.getD g.layerSummary).hasText then g.evalLayer3 o else #[]).isEmpty
         then (#[] : Array CardSubtype)
         else (#[] : Array CardSubtype).map
           (TextChange.applySubtype (if (none.getD g.layerSummary).hasText then g.evalLayer3 o else #[]))) = #[] := by
      cases (if (none.getD g.layerSummary).hasText then g.evalLayer3 o else #[]).isEmpty <;> simp
    have hchFalse :
        ({ name := "", types := #[CardType.creature], power := some (.fixed 2), toughness := some (.fixed 2),
           keywords := if o.status.faceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[] } : CardDef).hasSimpleKeyword .changeling = false := by
      cases o.status.faceDownWard
      · simp [CardDef.hasSimpleKeyword, KeywordAbility.hasSimple]
      · simp [CardDef.hasSimpleKeyword, KeywordAbility.hasSimple]; rfl
    have hAnyEmpty : ∀ (f : StaticAbility → Bool), (#[] : Array StaticAbility).any f = false :=
      fun _ => by simp
    simp only [hsubsEmpty, hchFalse, hAnyEmpty, Bool.false_or, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  refine ⟨hsub, ?_⟩
  unfold Game.subtypes Game.evalLayer4
  dsimp only
  rw [hsub]
  simp

/-- CR 700.12 / CR 608.2h / OTJ Ruling 10726: Evaluating `ObjectPred.outlaw` on
`ObjectView.lki (g.snapshot o)` matches `(g.evalLayer4Full o).subtypes.any isOutlawSubtype`
(determining outlaw status from the permanent's creature types as it last existed on the
battlefield). -/
theorem evalObjectPredWith_lki_snapshot_outlaw (ops : EvalExpr.CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hoist : EvalExpr.HoistedPredCtx) :
    EvalExpr.evalObjectPredWith ops g env (.lki (g.snapshot o)) ObjectPred.outlaw hoist =
      (g.evalLayer4Full o).subtypes.any CardSubtype.isOutlawSubtype := by
  rw [EvalExpr.evalObjectPredWith_lki_outlaw]
  unfold Game.snapshot
  rfl

/-- CR 700.12 / CR 608.2h: For any frozen LKI `GameObject` (`o.isLkiSnapshot = true`), evaluating
`ObjectPred.outlaw` on `ObjectView.lki (g.snapshot o)` agrees identically with evaluating it on
`ObjectView.live o`. -/
theorem evalObjectPredWith_lki_snapshot_eq_live_lkiSnapshot_outlaw (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (o : GameObject) (hlki : o.isLkiSnapshot = true)
    (hoist : EvalExpr.HoistedPredCtx) :
    EvalExpr.evalObjectPredWith ops g env (.lki (g.snapshot o)) ObjectPred.outlaw hoist =
      EvalExpr.evalObjectPredWith ops g env (.live o) ObjectPred.outlaw hoist := by
  rw [evalObjectPredWith_lki_snapshot_outlaw,
    EvalExpr.evalObjectPredWith_live_lkiSnapshot_outlaw ops g env o hlki]
  unfold evalLayer4Full
  simp [hlki]

end Game

end Mtg.Engine
