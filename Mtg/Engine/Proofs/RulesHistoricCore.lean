import Mtg.Engine.Card.ExprTraverse
import Mtg.Engine.Game.Layers.EvalExpr
import Mtg.Engine.Game.Layers.Layer5
import Mtg.Engine.Game.Layers.Layer6Helpers
import Mtg.Engine.Game.Layers.Layer7
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Game.EvalExpr
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.CardAstExprTransform

/-!
# CR 700.6 "Historic" Core Formal Proofs (`Mtg.Engine.Proofs.RulesHistoricCore`)

Non-precompiled `Mtg.Engine.GameCore`-tier kernel-checked proof suite covering
**CR 700.6** (*"The term historic refers to an object that has the legendary
supertype, the artifact card type, or the Saga subtype."*) across Card AST,
CR 205.3d/h subtype correlation, Layer-3 text changes, Layer-4 type evaluation,
`EvalExpr` live/LKI evaluation, Layer 5–7 static/trigger evaluators, CR 708.2a
face-down masking, `Game.countsTowardStoried` / `storiedPermanentCount`, and
`Game.snapshot` live-vs-LKI consistency:

- **CR 700.6 / CR 205.3d,h / CR 612.2 / CR 613.1c (AST, Saga Metadata, Fold/Transform & Layer-3 Text Changes)**:
  - `ObjectPred.historic_eq`, `ObjectPred.storied_eq_historic`,
    `CardSubtype.saga_englishName`, `CardSubtype.saga_kind`,
    `CardSubtype.saga_isNoncreature`, `CardSubtype.saga_isCreatureType`,
    `CardSubtype.saga_isBasicLandType`, `CardSubtype.saga_isCorrelatedWith`,
    `CardSubtype.saga_not_mem_allCreatureSubtypes`,
    `CardSubtype.saga_not_mem_allLandSubtypes`,
    `CardSubtype.saga_not_mem_allNonbasicLandSubtypes`,
    `CardSubtype.saga_not_mem_basicLandSubtypes`,
    `HasTextChange.applyTextChanges_empty_historic`,
    `HasTextChange.applyTextChanges_empty_not_historic`,
    `HasTextChange.applyTextChanges_saga_of_ne`,
    `HasTextChange.applyTextChanges_saga_of_color_or_creature_or_land`,
    `HasTextChange.applyTextChanges_subtypeRef_saga_of_ne`,
    `HasTextChange.applyTextChanges_subtypeRef_saga_of_color_or_creature_or_land`,
    `default_foldObjectPred_historic`, `id_mapObjectPred_historic`.
- **CR 700.6 / CR 205.1a / CR 205.3d / CR 205.4 / CR 613.1d (Layer 4 `TypeSetMod.apply` & `evalObjPredL4`)**:
  - `TypeSetMod.apply_add_adds_artifact`, `TypeSetMod.apply_add_adds_legendary`,
    `TypeSetMod.apply_add_adds_saga`, `TypeSetMod.apply_set_nonEnchantment_strips_saga`,
    `TypeSetMod.apply_add_removeEnchantment_strips_saga`,
    `TypeSetMod.apply_set_removeArtifact_drops_artifact`,
    `TypeSetMod.apply_set_removeLegendary_drops_legendary`,
    `TypeSetMod.apply_add_removeAllCreatureTypes_preserves_saga`,
    `TypeSetMod.apply_add_removeAllLandTypes_preserves_saga`,
    `Game.evalObjPredL4_historic`, `Game.evalObjPredL4_not_historic`,
    `Game.evalObjPredL4_historic_of_artifact`, `Game.evalObjPredL4_historic_of_legendary`,
    `Game.evalObjPredL4_historic_of_saga`, `Game.evalObjPredL4_historic_false_of_none`,
    `Game.evalObjPredL4_historic_independent_of_creature_kindred`.
- **CR 700.6 / CR 109.1 / CR 400.1 / CR 608.2h / CR 613.1 (Unified `EvalExpr.evalObjectPredWith` — Live, LKI, All Zones, Negation & Conjunctions)**:
  - `EvalExpr.evalObjectPredFuel_historic`, `EvalExpr.evalObjectPredWith_historic`,
    `EvalExpr.evalObjectPredWith_historic_ops_indep`,
    `EvalExpr.evalObjectPredWith_live_historic`,
    `EvalExpr.evalObjectPredWith_live_historic_no_lookBack`,
    `EvalExpr.evalObjectPredWith_lki_historic`,
    `EvalExpr.evalObjectPredWith_not_historic`,
    `EvalExpr.evalObjectPredWith_live_not_historic`,
    `EvalExpr.evalObjectPredWith_lki_not_historic`,
    `EvalExpr.evalObjectPredWith_historic_of_artifact`,
    `EvalExpr.evalObjectPredWith_historic_of_legendary`,
    `EvalExpr.evalObjectPredWith_historic_of_saga`,
    `EvalExpr.evalObjectPredWith_historic_false_of_none`,
    `EvalExpr.evalObjectPredWith_historic_spell`,
    `EvalExpr.evalObjectPredWith_nonland_not_historic`,
    `EvalExpr.evalObjectPredWith_live_lkiSnapshot_historic`.
- **CR 700.6 / CR 604 / CR 613.1e–g (Layer 5–7 Static/Trigger Evaluators & `countsTowardStoried` Single-Counting)**:
  - `EvalExpr.evalObjectPred_historic`, `EvalExpr.evalObjectPred_live_historic`,
    `EvalExpr.evalObjectPred_lki_historic`,
    `Game.evalStaticPredCore_historic`, `Game.evalStaticPredL5_historic`,
    `Game.evalStaticPredFull_historic`, `Game.evalTriggerPred_historic`,
    `Game.evalStaticPredMaybeTargetKw_historic`,
    `Game.evalStaticPredMaybeTargetKw_not_historic`,
    `Game.countsTowardStoried_eq_evalObjectPred_historic`,
    `Game.countsTowardStoried_offBattlefield_false`,
    `Game.countsTowardStoried_multi_historic`,
    `Game.storiedPermanentCount_le_permanentsOf_size`.
- **CR 700.6 / CR 708.2a / CR 608.2h (Face-Down Masking, Off-Battlefield Evaluation & `Game.snapshot` Agreement)**:
  - `Game.copiableValues_faceDownMasked_not_historic`,
    `Game.baseCard_faceDownMasked_not_historic`,
    `Game.evalLayer4NonBattlefield_faceDownMasked_not_historic`,
    `Game.evalLayer4Full_battlefield_faceDown_clean_not_historic`,
    `Game.evalObjectPredWith_lki_snapshot_historic`,
    `Game.evalObjectPredWith_lki_snapshot_eq_live_lkiSnapshot`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqCardTypeHist : LawfulBEq CardType where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqSupertypeHist : LawfulBEq Supertype where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqCardSubtypeHist : LawfulBEq CardSubtype where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i id1 id2
    change (id1 == id2) = true at h
    exact congrArg CardSubtype.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk id => exact beq_self_eq_true id

private local instance instLawfulBEqSubtypeCategoryHist : LawfulBEq SubtypeCategory where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

/-! ### 1. CR 700.6 AST Definition, `CardSubtype.saga` Metadata, Fold/Transform & Layer-3 `HasTextChange` -/

namespace ObjectPred

/-- CR 700.6: `ObjectPred.historic` is the exact disjunction of having the artifact card type,
the legendary supertype, or the Saga subtype. -/
theorem historic_eq :
    ObjectPred.historic =
      .any #[.hasType .artifact, .hasSupertype .legendary, .hasSubtype (.literal .saga)] := rfl

/-- `ObjectPred.storied` is definitionally identical to `ObjectPred.historic`. -/
theorem storied_eq_historic : ObjectPred.storied = ObjectPred.historic := rfl

end ObjectPred

namespace CardSubtype

/-- Canonical English name of `CardSubtype.saga`. -/
theorem saga_englishName : CardSubtype.saga.englishName = "Saga" := by
  unfold saga
  exact ofName_englishName "Saga" _

private theorem saga_valid : CardSubtype.saga.Valid := by
  unfold saga
  exact ofName_valid "Saga" _

private theorem saga_ne_of_englishName_ne (s : CardSubtype) (h : s.englishName ≠ "Saga") :
    s ≠ CardSubtype.saga := by
  intro hEq
  rw [hEq, saga_englishName] at h
  exact h rfl

private theorem saga_ne_plains : CardSubtype.saga ≠ CardSubtype.plains :=
  (saga_ne_of_englishName_ne CardSubtype.plains (by
    have h : CardSubtype.plains.englishName = "Plains" := by
      unfold plains; exact ofName_englishName "Plains" _
    rw [h]; decide)).symm

private theorem saga_ne_island : CardSubtype.saga ≠ CardSubtype.island :=
  (saga_ne_of_englishName_ne CardSubtype.island (by
    have h : CardSubtype.island.englishName = "Island" := by
      unfold island; exact ofName_englishName "Island" _
    rw [h]; decide)).symm

private theorem saga_ne_swamp : CardSubtype.saga ≠ CardSubtype.swamp :=
  (saga_ne_of_englishName_ne CardSubtype.swamp (by
    have h : CardSubtype.swamp.englishName = "Swamp" := by
      unfold swamp; exact ofName_englishName "Swamp" _
    rw [h]; decide)).symm

private theorem saga_ne_mountain : CardSubtype.saga ≠ CardSubtype.mountain :=
  (saga_ne_of_englishName_ne CardSubtype.mountain (by
    have h : CardSubtype.mountain.englishName = "Mountain" := by
      unfold mountain; exact ofName_englishName "Mountain" _
    rw [h]; decide)).symm

private theorem saga_ne_forest : CardSubtype.saga ≠ CardSubtype.forest :=
  (saga_ne_of_englishName_ne CardSubtype.forest (by
    have h : CardSubtype.forest.englishName = "Forest" := by
      unfold forest; exact ofName_englishName "Forest" _
    rw [h]; decide)).symm

/-- CR 205.3h: `Saga` is an enchantment subtype (`CardSubtype.saga.kind = .enchantment`). -/
theorem saga_kind : CardSubtype.saga.kind = .enchantment := by
  have hv : CardSubtype.saga.Valid := saga_valid
  have hname : (CardSubtype.saga.entry hv).name = "Saga" := by
    have h := saga_englishName
    unfold englishName at h
    simp only [hv, ↓reduceDIte] at h
    exact h
  have hmem : CardSubtype.saga.entry hv ∈ subtypeEntries := Array.getElem_mem hv
  rcases mem_subtypeEntries_kind hmem with ⟨names, hgrp, hin⟩
  rw [hname] at hin
  unfold kind
  simp only [hv, ↓reduceDIte]
  unfold subtypeGroups at hgrp
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hgrp
  rcases hgrp with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ |
    ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · exact absurd hin (by decide)
  · exact hk
  · exact absurd hin (by decide)
  · exact absurd hin (by
      simp only [planeswalkerTypes, List.mem_append]
      rintro ((h | h) | h) <;> exact absurd h (by decide))
  · exact absurd hin (by decide)
  · exact absurd hin (by
      simp only [creatureTypes, List.mem_append]
      rintro (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
        exact absurd h (by decide))
  · exact absurd hin (by
      simp only [planarTypes, List.mem_append]
      rintro ((h | h) | h) <;> exact absurd h (by decide))
  · exact absurd hin (by decide)
  · exact absurd hin (by decide)
  · exact absurd hin (by decide)

/-- CR 205.3h: `Saga` is a noncreature subtype (`isNoncreature = true`). -/
theorem saga_isNoncreature : CardSubtype.saga.isNoncreature = true := by
  unfold isNoncreature
  rw [saga_kind]
  decide

/-- CR 205.3h: `Saga` is not a creature type (`isCreatureType = false`). -/
theorem saga_isCreatureType : CardSubtype.saga.isCreatureType = false := by
  unfold isCreatureType
  rw [saga_kind]
  decide

/-- CR 205.3h–i: `Saga` is not a basic land type (`isBasicLandType = false`). -/
theorem saga_isBasicLandType : CardSubtype.saga.isBasicLandType = false := by
  unfold isBasicLandType basicLandManaColor?
  have h1 : (CardSubtype.saga == plains) = false := beq_false_of_ne saga_ne_plains
  have h2 : (CardSubtype.saga == island) = false := beq_false_of_ne saga_ne_island
  have h3 : (CardSubtype.saga == swamp) = false := beq_false_of_ne saga_ne_swamp
  have h4 : (CardSubtype.saga == mountain) = false := beq_false_of_ne saga_ne_mountain
  have h5 : (CardSubtype.saga == forest) = false := beq_false_of_ne saga_ne_forest
  simp [h1, h2, h3, h4, h5]

/-- CR 205.3d / 205.3h: `Saga` is correlated with a card-type list iff that list contains
`CardType.enchantment`. -/
theorem saga_isCorrelatedWith (ts : Array CardType) :
    CardSubtype.isCorrelatedWith ts .saga = ts.contains .enchantment := by
  unfold CardSubtype.isCorrelatedWith
  rw [saga_kind]

/-- CR 205.3h / 702.73a: `Saga` is never in `CardSubtype.allCreatureSubtypes`, so Changeling
or all-creature-type effects never grant the Saga subtype. -/
theorem saga_not_mem_allCreatureSubtypes : CardSubtype.saga ∉ CardSubtype.allCreatureSubtypes := by
  intro hmem
  unfold CardSubtype.allCreatureSubtypes at hmem
  rw [Array.mem_filterMap] at hmem
  rcases hmem with ⟨e, heMem, heCond⟩
  split at heCond
  · rename_i hkind
    have hsubEq : e.subtype = .saga := Option.some.inj heCond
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
    have hcr : e.subtype.kind = .creature := by
      unfold CardSubtype.kind
      simp only [hvalid, ↓reduceDIte, hentry]
      exact beq_iff_eq.mp hkind
    rw [hsubEq, saga_kind] at hcr
    cases hcr
  · cases heCond

/-- CR 205.3h–i: `Saga` is never in `CardSubtype.allLandSubtypes`. -/
theorem saga_not_mem_allLandSubtypes : CardSubtype.saga ∉ CardSubtype.allLandSubtypes := by
  intro hmem
  unfold CardSubtype.allLandSubtypes at hmem
  rw [Array.mem_filterMap] at hmem
  rcases hmem with ⟨e, heMem, heCond⟩
  split at heCond
  · rename_i hcond
    have hkind : (e.kind == .land) = true :=
      (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hcond).1).1
    have hsubEq : e.subtype = .saga := Option.some.inj heCond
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
    rw [hsubEq, saga_kind] at hl
    cases hl
  · cases heCond

/-- CR 205.3h–i: `Saga` is never in `CardSubtype.allNonbasicLandSubtypes`. -/
theorem saga_not_mem_allNonbasicLandSubtypes :
    CardSubtype.saga ∉ CardSubtype.allNonbasicLandSubtypes := by
  intro hmem
  unfold allNonbasicLandSubtypes at hmem
  exact saga_not_mem_allLandSubtypes (Array.mem_filter.mp hmem).1

/-- CR 205.3h–i: `Saga` is never in `CardSubtype.basicLandSubtypes`. -/
theorem saga_not_mem_basicLandSubtypes : CardSubtype.saga ∉ CardSubtype.basicLandSubtypes := by
  intro hmem
  unfold basicLandSubtypes at hmem
  have hlist : CardSubtype.saga ∈ [plains, island, swamp, mountain, forest] :=
    Array.mem_toList_iff.mpr hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
  rcases hlist with h | h | h | h | h
  · exact saga_ne_plains h
  · exact saga_ne_island h
  · exact saga_ne_swamp h
  · exact saga_ne_mountain h
  · exact saga_ne_forest h

end CardSubtype

namespace HasTextChange

/-- CR 612.2 / 613.1c: Empty Layer-3 text changes leave `ObjectPred.historic` unchanged. -/
theorem applyTextChanges_empty_historic :
    HasTextChange.applyTextChanges #[] ObjectPred.historic = ObjectPred.historic := rfl

/-- CR 612.2 / 613.1c: Empty Layer-3 text changes leave `ObjectPred.not ObjectPred.historic`
unchanged. -/
theorem applyTextChanges_empty_not_historic :
    HasTextChange.applyTextChanges #[] (ObjectPred.not ObjectPred.historic) =
      ObjectPred.not ObjectPred.historic := rfl

/-- CR 612.2: Any Layer-3 text-change list containing no `.replaceCreatureType .saga _` leaves
`CardSubtype.saga` unchanged. -/
theorem applyTextChanges_saga_of_ne (tcs : Array TextChange)
    (h : ∀ tc ∈ tcs, ∀ fromSub toSub, tc = .replaceCreatureType fromSub toSub → fromSub ≠ .saga) :
    HasTextChange.applyTextChanges tcs CardSubtype.saga = CardSubtype.saga := by
  change (if tcs.isEmpty then CardSubtype.saga
    else tcs.foldl (fun cur tc =>
      match tc with
      | .replaceCreatureType fromSub toSub => if cur == fromSub then toSub else cur
      | .replaceColorWord _ _ => cur) CardSubtype.saga) = CardSubtype.saga
  split
  · rfl
  · rw [← Array.foldl_toList]
    have hlist : ∀ (xs : List TextChange),
        (∀ tc ∈ xs, ∀ fromSub toSub, tc = .replaceCreatureType fromSub toSub → fromSub ≠ .saga) →
        xs.foldl (fun cur tc =>
          match tc with
          | .replaceCreatureType fromSub toSub => if cur == fromSub then toSub else cur
          | .replaceColorWord _ _ => cur) CardSubtype.saga = CardSubtype.saga := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons tc rest ih =>
        intro hall
        simp only [List.foldl_cons]
        cases tc with
        | replaceColorWord _ _ =>
          exact ih (fun x hx => hall x (by simp [hx]))
        | replaceCreatureType fromSub toSub =>
          have hne : fromSub ≠ .saga := hall _ (by simp) fromSub toSub rfl
          have hbeq : (CardSubtype.saga == fromSub) = false := beq_false_of_ne hne.symm
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          exact ih (fun x hx => hall x (by simp [hx]))
    exact hlist tcs.toList (fun tc htc => h tc (Array.mem_toList_iff.mp htc))

/-- CR 612.2 / 205.3h: Valid Layer-3 text changes (color-word replacements, creature-type
replacements, and land-type replacements) leave `CardSubtype.saga` unchanged because `Saga` is
an enchantment subtype (`CardSubtype.saga.kind = .enchantment`). -/
theorem applyTextChanges_saga_of_color_or_creature_or_land (tcs : Array TextChange)
    (h : ∀ tc ∈ tcs, match tc with
      | .replaceCreatureType fromSub _ =>
        fromSub.kind = .creature ∨ fromSub.kind = .land ∨ fromSub.kind = .basicLand
      | .replaceColorWord _ _ => True) :
    HasTextChange.applyTextChanges tcs CardSubtype.saga = CardSubtype.saga := by
  apply applyTextChanges_saga_of_ne
  intro tc hmem fromSub toSub hEq
  have hk := h tc hmem
  rw [hEq] at hk
  dsimp only at hk
  intro hfs
  rw [hfs, CardSubtype.saga_kind] at hk
  rcases hk with hk | hk | hk <;> cases hk

/-- CR 612.2 / 613.1c: Any Layer-3 text-change list containing no `.replaceCreatureType .saga _`
leaves `SubtypeRef.literal CardSubtype.saga` unchanged. -/
theorem applyTextChanges_subtypeRef_saga_of_ne (tcs : Array TextChange)
    (h : ∀ tc ∈ tcs, ∀ fromSub toSub, tc = .replaceCreatureType fromSub toSub → fromSub ≠ .saga) :
    HasTextChange.applyTextChanges tcs (SubtypeRef.literal CardSubtype.saga) =
      SubtypeRef.literal CardSubtype.saga := by
  have hsaga : HasTextChange.applyTextChanges tcs CardSubtype.saga = CardSubtype.saga :=
    applyTextChanges_saga_of_ne tcs h
  cases hemp : tcs.isEmpty with
  | true =>
    have hEq : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst hEq; rfl
  | false =>
    change (if tcs.isEmpty then SubtypeRef.literal CardSubtype.saga
      else SubtypeRef.literal (HasTextChange.applyTextChanges tcs CardSubtype.saga)) = _
    simp only [hemp, Bool.false_eq_true, ↓reduceIte, hsaga]

/-- CR 612.2 / 613.1c: Valid Layer-3 color-word, creature-type, and land-type text changes leave
`SubtypeRef.literal CardSubtype.saga` unchanged. -/
theorem applyTextChanges_subtypeRef_saga_of_color_or_creature_or_land (tcs : Array TextChange)
    (h : ∀ tc ∈ tcs, match tc with
      | .replaceCreatureType fromSub _ =>
        fromSub.kind = .creature ∨ fromSub.kind = .land ∨ fromSub.kind = .basicLand
      | .replaceColorWord _ _ => True) :
    HasTextChange.applyTextChanges tcs (SubtypeRef.literal CardSubtype.saga) =
      SubtypeRef.literal CardSubtype.saga := by
  apply applyTextChanges_subtypeRef_saga_of_ne
  intro tc hmem fromSub toSub hEq
  have hk := h tc hmem
  rw [hEq] at hk
  dsimp only at hk
  intro hfs
  rw [hfs, CardSubtype.saga_kind] at hk
  rcases hk with hk | hk | hk <;> cases hk

end HasTextChange

/-- Default `ExprFold` leaves its accumulator unchanged on `ObjectPred.historic`. -/
theorem default_foldObjectPred_historic {α : Type} (acc : α) :
    ({} : ExprFold α).foldObjectPred acc ObjectPred.historic = acc :=
  ExprFold.default_foldObjectPred acc ObjectPred.historic

/-- Identity `ExprTransform` maps `ObjectPred.historic` to itself. -/
theorem id_mapObjectPred_historic :
    ({} : ExprTransform).mapObjectPred ObjectPred.historic = ObjectPred.historic :=
  ExprTransform.id_mapObjectPred ObjectPred.historic

/-! ### 2. CR 700.6 / CR 205.1a / CR 205.3d / CR 613.1d Layer-4 Type Modifications & `evalObjPredL4` -/

namespace TypeSetMod

private theorem mem_pushDedup_right {α : Type} [BEq α] [LawfulBEq α]
    (acc elems : Array α) {x : α} (hx : x ∈ elems) :
    x ∈ elems.foldl (fun a y => if a.contains y then a else a.push y) acc := by
  rw [← Array.foldl_toList]
  have hmem : x ∈ elems.toList := Array.mem_toList_iff.mpr hx
  have hgen : ∀ (xs : List α) (a : Array α),
      (x ∈ a ∨ x ∈ xs) →
      x ∈ xs.foldl (fun a y => if a.contains y then a else a.push y) a := by
    intro xs
    induction xs with
    | nil =>
      intro a h
      rcases h with ha | hnil
      · exact ha
      · cases hnil
    | cons y ys ih =>
      intro a h
      simp only [List.foldl_cons]
      apply ih
      rcases h with ha | hcons
      · left
        split
        · exact ha
        · exact Array.mem_push_of_mem y ha
      · rcases List.mem_cons.mp hcons with rfl | hys
        · left
          split
          · rename_i hcont
            exact Array.contains_iff_mem.mp hcont
          · exact Array.mem_push_self
        · right; exact hys
  exact hgen elems.toList acc (Or.inr hmem)

/-- CR 700.6 / 613.1d: An additive Layer-4 `TypeSetMod` (`mode = .add`) adding `.artifact`
produces `.artifact` in the resulting card types. -/
theorem apply_add_adds_artifact (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .add) (hart : CardType.artifact ∈ m.types) :
    (m.apply ts subs sups).1.contains .artifact = true := by
  unfold TypeSetMod.apply
  rw [hmode]
  exact Array.contains_iff_mem.mpr (mem_pushDedup_right _ m.types hart)

/-- CR 700.6 / 613.1d: An additive Layer-4 `TypeSetMod` (`mode = .add`) adding `.legendary`
produces `.legendary` in the resulting supertypes. -/
theorem apply_add_adds_legendary (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .add) (hleg : Supertype.legendary ∈ m.supertypes) :
    (m.apply ts subs sups).2.2.contains .legendary = true := by
  unfold TypeSetMod.apply
  rw [hmode]
  exact Array.contains_iff_mem.mpr (mem_pushDedup_right _ m.supertypes hleg)

/-- CR 700.6 / 613.1d: An additive Layer-4 `TypeSetMod` (`mode = .add`) adding `.saga`
produces `.saga` in the resulting subtypes. -/
theorem apply_add_adds_saga (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .add) (hsaga : CardSubtype.saga ∈ m.subtypes) :
    (m.apply ts subs sups).2.1.contains .saga = true := by
  unfold TypeSetMod.apply
  rw [hmode]
  exact Array.contains_iff_mem.mpr (Array.mem_append_right _ hsaga)

/-- CR 205.1a / 205.3d / 700.6: A Layer-4 `.set` effect that sets card types without
`.enchantment` (and sets no explicit subtypes) strips the `Saga` subtype via correlation. -/
theorem apply_set_nonEnchantment_strips_saga (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .set) (hsubs : m.subtypes = #[])
    (hnoEnch : (m.apply ts subs sups).1.contains .enchantment = false) :
    (m.apply ts subs sups).2.1.contains .saga = false := by
  unfold TypeSetMod.apply at hnoEnch ⊢
  rw [hmode] at hnoEnch ⊢
  simp only [hsubs, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hmem
  have hmemArr := Array.contains_iff_mem.mp hmem
  let ts1 := if m.types.isEmpty then ts else m.types
  let ts' := if m.removeTypes.isEmpty then ts1 else ts1.filter (!m.removeTypes.contains ·)
  let base := subs.filter (CardSubtype.isCorrelatedWith ts')
  let subs1 := if m.removeAllLandTypes then base.filter (·.kind != .land) else base
  let subs2 := if m.removeAllCreatureTypes then subs1.filter (·.kind != .creature) else subs1
  have hsub2 : CardSubtype.saga ∈ subs2 := by
    by_cases hrem : m.removeSubtypes.isEmpty = true
    · simp only [hrem, ↓reduceIte] at hmemArr; exact hmemArr
    · simp only [hrem] at hmemArr; exact (Array.mem_filter.mp hmemArr).1
  have hsub1 : CardSubtype.saga ∈ subs1 := by
    by_cases hcr : m.removeAllCreatureTypes = true
    · simp only [subs2, hcr, ↓reduceIte] at hsub2; exact (Array.mem_filter.mp hsub2).1
    · simp only [subs2, hcr] at hsub2; exact hsub2
  have hsub0 : CardSubtype.saga ∈ base := by
    by_cases hl : m.removeAllLandTypes = true
    · simp only [subs1, hl, ↓reduceIte] at hsub1; exact (Array.mem_filter.mp hsub1).1
    · simp only [subs1, hl] at hsub1; exact hsub1
  have hcorr := (Array.mem_filter.mp hsub0).2
  rw [CardSubtype.saga_isCorrelatedWith] at hcorr
  exact absurd hcorr (by rw [hnoEnch]; decide)

/-- CR 205.3d / 700.6: An additive Layer-4 effect that removes `.enchantment` (without re-adding
`.enchantment` or `.saga`) strips the `Saga` subtype via correlation. -/
theorem apply_add_removeEnchantment_strips_saga (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .add) (hremNe : m.removeTypes.isEmpty = false)
    (hnoEnch : (m.apply ts subs sups).1.contains .enchantment = false)
    (hnoAddSaga : CardSubtype.saga ∉ m.subtypes) :
    (m.apply ts subs sups).2.1.contains .saga = false := by
  unfold TypeSetMod.apply at hnoEnch ⊢
  rw [hmode] at hnoEnch ⊢
  simp only [hremNe, Bool.false_eq_true, ↓reduceIte] at hnoEnch ⊢
  apply Bool.eq_false_iff.mpr
  intro hmem
  have hmemArr := Array.contains_iff_mem.mp hmem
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
    rw [CardSubtype.saga_isCorrelatedWith] at hcorr
    exact absurd hcorr (by rw [hnoEnch]; decide)
  · exact hnoAddSaga hright

/-- CR 700.6 / 613.1d: Removing `.artifact` via `.set` drops `.artifact` from resulting types. -/
theorem apply_set_removeArtifact_drops_artifact (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .set) (hrem : CardType.artifact ∈ m.removeTypes) :
    (m.apply ts subs sups).1.contains .artifact = false := by
  unfold TypeSetMod.apply
  rw [hmode]
  have hne : m.removeTypes.isEmpty = false := by
    cases hemp : m.removeTypes.isEmpty with
    | false => rfl
    | true =>
      have h0 : m.removeTypes = #[] := Array.isEmpty_iff.mp hemp
      rw [h0] at hrem; exact absurd hrem (by simp)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hmem
  have hfilt := Array.mem_filter.mp (Array.contains_iff_mem.mp hmem)
  have hcont : m.removeTypes.contains CardType.artifact = true :=
    Array.contains_iff_mem.mpr hrem
  have hbad := hfilt.2
  rw [hcont] at hbad
  cases hbad

/-- CR 700.6 / 613.1d: Removing `.legendary` via `.set` drops `.legendary` from resulting
supertypes. -/
theorem apply_set_removeLegendary_drops_legendary (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .set) (hrem : Supertype.legendary ∈ m.removeSupertypes) :
    (m.apply ts subs sups).2.2.contains .legendary = false := by
  unfold TypeSetMod.apply
  rw [hmode]
  have hne : m.removeSupertypes.isEmpty = false := by
    cases hemp : m.removeSupertypes.isEmpty with
    | false => rfl
    | true =>
      have h0 : m.removeSupertypes = #[] := Array.isEmpty_iff.mp hemp
      rw [h0] at hrem; exact absurd hrem (by simp)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hmem
  have hfilt := Array.mem_filter.mp (Array.contains_iff_mem.mp hmem)
  have hcont : m.removeSupertypes.contains Supertype.legendary = true :=
    Array.contains_iff_mem.mpr hrem
  have hbad := hfilt.2
  rw [hcont] at hbad
  cases hbad

/-- CR 205.3h / 700.6: Removing all creature types (`removeAllCreatureTypes := true`) in an
additive Layer-4 modification without removing `.enchantment` or `.saga` preserves `Saga`. -/
theorem apply_add_removeAllCreatureTypes_preserves_saga (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype) (hsaga : CardSubtype.saga ∈ subs) :
    (({ mode := .add, removeAllCreatureTypes := true } : TypeSetMod).apply ts subs sups).2.1.contains .saga = true := by
  unfold TypeSetMod.apply
  simp only [Array.isEmpty_empty, ↓reduceIte, Array.append_empty]
  exact Array.contains_iff_mem.mpr
    (Array.mem_filter.mpr ⟨hsaga, by rw [CardSubtype.saga_kind]; decide⟩)

/-- CR 205.3h / 700.6: Removing all land types (`removeAllLandTypes := true`) in an additive
Layer-4 modification without removing `.enchantment` or `.saga` preserves `Saga`. -/
theorem apply_add_removeAllLandTypes_preserves_saga (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype) (hsaga : CardSubtype.saga ∈ subs) :
    (({ mode := .add, removeAllLandTypes := true } : TypeSetMod).apply ts subs sups).2.1.contains .saga = true := by
  unfold TypeSetMod.apply
  simp only [Array.isEmpty_empty, ↓reduceIte, Bool.false_eq_true, Array.append_empty]
  exact Array.contains_iff_mem.mpr
    (Array.mem_filter.mpr ⟨hsaga, by rw [CardSubtype.saga_kind]; decide⟩)

end TypeSetMod

namespace Game

private theorem effSubs_contains_saga (ts : Array CardType) (subs : Array CardSubtype) :
    (if ts.contains .creature || ts.contains .kindred then subs
     else subs.filter CardSubtype.isNoncreature).contains .saga = subs.contains .saga := by
  split
  · rfl
  · apply Bool.eq_iff_iff.mpr
    rw [Array.contains_iff_mem, Array.contains_iff_mem, Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, CardSubtype.saga_isNoncreature⟩⟩

/-- CR 700.6 / CR 613.1d: Exact Layer-4 evaluation of `ObjectPred.historic` in `evalObjPredL4`,
independent of whether the candidate has the creature or kindred card type because `Saga` is a
noncreature subtype (`CardSubtype.saga.isNoncreature = true`). -/
theorem evalObjPredL4_historic (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    evalObjPredL4 g src srcCtrl cand candL4 ObjectPred.historic =
      (candL4.1.contains .artifact || candL4.2.2.contains .legendary || candL4.2.1.contains .saga) := by
  unfold evalObjPredL4
  rw [ObjectPred.historic_eq]
  rw [evalObjPredL4With.eq_def]
  change (Array.attach #[ObjectPred.hasType .artifact, .hasSupertype .legendary,
      .hasSubtype (.literal .saga)]).any
      (fun ⟨p, _⟩ => evalObjPredL4With g (fun p => g.partySizeL4 p none) src srcCtrl cand candL4 p) = _
  rw [← Array.any_toList]
  have htoList : (Array.attach #[ObjectPred.hasType .artifact, .hasSupertype .legendary,
      .hasSubtype (.literal .saga)]).toList.map Subtype.val =
      [ObjectPred.hasType .artifact, .hasSupertype .legendary, .hasSubtype (.literal .saga)] := by
    simp
  have hany : ∀ (xs : List { x : ObjectPred // x ∈ (#[ObjectPred.hasType .artifact,
      .hasSupertype .legendary, .hasSubtype (.literal .saga)] : Array ObjectPred) }),
      xs.any (fun p => evalObjPredL4With g (fun p => g.partySizeL4 p none) src srcCtrl cand candL4 p.1) =
        (xs.map Subtype.val).any (fun p => evalObjPredL4With g (fun p => g.partySizeL4 p none) src srcCtrl cand candL4 p) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih => simp [ih]
  rw [hany, htoList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  have h1 : evalObjPredL4With g (fun p => g.partySizeL4 p none) src srcCtrl cand candL4 (.hasType .artifact) =
      candL4.1.contains .artifact := by
    rw [evalObjPredL4With.eq_def]
  have h2 : evalObjPredL4With g (fun p => g.partySizeL4 p none) src srcCtrl cand candL4 (.hasSupertype .legendary) =
      candL4.2.2.contains .legendary := by
    rw [evalObjPredL4With.eq_def]
  have h3 : evalObjPredL4With g (fun p => g.partySizeL4 p none) src srcCtrl cand candL4 (.hasSubtype (.literal .saga)) =
      candL4.2.1.contains .saga := by
    rw [evalObjPredL4With.eq_def]
    exact effSubs_contains_saga candL4.1 candL4.2.1
  rw [h1, h2, h3, Bool.or_assoc]

/-- CR 700.6 / CR 613.1d: Exact Layer-4 evaluation of `ObjectPred.not ObjectPred.historic`. -/
theorem evalObjPredL4_not_historic (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    evalObjPredL4 g src srcCtrl cand candL4 (.not ObjectPred.historic) =
      !(candL4.1.contains .artifact || candL4.2.2.contains .legendary || candL4.2.1.contains .saga) := by
  unfold evalObjPredL4
  rw [evalObjPredL4With.eq_def]
  exact congrArg (!·) (evalObjPredL4_historic g src srcCtrl cand candL4)

/-- CR 700.6: An artifact satisfies `evalObjPredL4 ... ObjectPred.historic`. -/
theorem evalObjPredL4_historic_of_artifact (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (h : candL4.1.contains .artifact = true) :
    evalObjPredL4 g src srcCtrl cand candL4 ObjectPred.historic = true := by
  rw [evalObjPredL4_historic, h]; rfl

/-- CR 700.6: A legendary object satisfies `evalObjPredL4 ... ObjectPred.historic`. -/
theorem evalObjPredL4_historic_of_legendary (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (h : candL4.2.2.contains .legendary = true) :
    evalObjPredL4 g src srcCtrl cand candL4 ObjectPred.historic = true := by
  rw [evalObjPredL4_historic, h]; simp

/-- CR 700.6: A Saga satisfies `evalObjPredL4 ... ObjectPred.historic`. -/
theorem evalObjPredL4_historic_of_saga (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (h : candL4.2.1.contains .saga = true) :
    evalObjPredL4 g src srcCtrl cand candL4 ObjectPred.historic = true := by
  rw [evalObjPredL4_historic, h]; simp

/-- CR 700.6: An object that is neither an artifact, nor legendary, nor a Saga fails
`evalObjPredL4 ... ObjectPred.historic`. -/
theorem evalObjPredL4_historic_false_of_none (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (hArt : candL4.1.contains .artifact = false)
    (hLeg : candL4.2.2.contains .legendary = false)
    (hSaga : candL4.2.1.contains .saga = false) :
    evalObjPredL4 g src srcCtrl cand candL4 ObjectPred.historic = false := by
  rw [evalObjPredL4_historic, hArt, hLeg, hSaga]; rfl

/-- CR 700.6 / CR 205.3h: Because `Saga` is a noncreature subtype, changing card types in
`candL4` without changing `.artifact` membership leaves `evalObjPredL4 ... ObjectPred.historic`
unchanged (in particular, adding or removing `.creature` or `.kindred` has no effect). -/
theorem evalObjPredL4_historic_independent_of_creature_kindred (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (cand : GameObject) (ts1 ts2 : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hArt : ts1.contains .artifact = ts2.contains .artifact) :
    evalObjPredL4 g src srcCtrl cand (ts1, subs, sups) ObjectPred.historic =
      evalObjPredL4 g src srcCtrl cand (ts2, subs, sups) ObjectPred.historic := by
  rw [evalObjPredL4_historic, evalObjPredL4_historic, hArt]

end Game

/-! ### 3. CR 700.6 Unified `EvalExpr.evalObjectPredWith` Characterizations (Live, LKI, All Zones) -/

namespace EvalExpr

/-- CR 700.6: Evaluating `ObjectPred.historic` with fuel ≥ 2 reduces directly to checking
whether `v` has card type `.artifact`, supertype `.legendary`, or subtype `.saga` in
`boardState g env`, completely independently of `ops` and `hoist`. -/
theorem evalObjectPredFuel_historic (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) (fuel : Nat) :
    evalObjectPredFuel ops g env v ObjectPred.historic hoist (fuel + 2) =
      ((viewTypes (boardState g env) v).contains .artifact ||
        (viewSupertypes (boardState g env) v).contains .legendary ||
        viewHasSubtype (boardState g env) v .saga) := by
  rw [ObjectPred.historic_eq]
  rw [evalObjectPredFuel.eq_def]
  change (#[ObjectPred.hasType .artifact, .hasSupertype .legendary,
      .hasSubtype (.literal .saga)] : Array ObjectPred).any
      (fun q => evalObjectPredFuel ops g env v q hoist (fuel + 1)) = _
  rw [← Array.any_toList]
  change ([ObjectPred.hasType .artifact, .hasSupertype .legendary,
      .hasSubtype (.literal .saga)] : List ObjectPred).any
      (fun q => evalObjectPredFuel ops g env v q hoist (fuel + 1)) = _
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  have h1 : evalObjectPredFuel ops g env v (.hasType .artifact) hoist (fuel + 1) =
      (viewTypes (boardState g env) v).contains .artifact := by
    rw [evalObjectPredFuel.eq_def]; rfl
  have h2 : evalObjectPredFuel ops g env v (.hasSupertype .legendary) hoist (fuel + 1) =
      (viewSupertypes (boardState g env) v).contains .legendary := by
    rw [evalObjectPredFuel.eq_def]; rfl
  have h3 : evalObjectPredFuel ops g env v (.hasSubtype (.literal .saga)) hoist (fuel + 1) =
      viewHasSubtype (boardState g env) v .saga := by
    rw [evalObjectPredFuel.eq_def]; rfl
  rw [h1, h2, h3, Bool.or_assoc]

/-- CR 700.6: Exact universal characterization of `evalObjectPredWith ... ObjectPred.historic`
for any `CharacteristicOps`, game `g`, environment `env`, object view `v` (live in any zone or
LKI snapshot), and hoisted context `hoist`. -/
theorem evalObjectPredWith_historic (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v ObjectPred.historic hoist =
      ((viewTypes (boardState g env) v).contains .artifact ||
        (viewSupertypes (boardState g env) v).contains .legendary ||
        viewHasSubtype (boardState g env) v .saga) :=
  evalObjectPredFuel_historic ops g env v hoist (defaultEvalFuel - 2)

/-- CR 700.6 / CR 613.1: Historic status depends only on Layer 1–4 types, supertypes, and
subtypes, so `evalObjectPredWith ... ObjectPred.historic` is invariant under arbitrary changes
to `CharacteristicOps` (Layer-5 colors, Layer-6 keywords/abilities, Layer-7 P/T) and `hoist`. -/
theorem evalObjectPredWith_historic_ops_indep (ops1 ops2 : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist1 hoist2 : HoistedPredCtx) :
    evalObjectPredWith ops1 g env v ObjectPred.historic hoist1 =
      evalObjectPredWith ops2 g env v ObjectPred.historic hoist2 := by
  rw [evalObjectPredWith_historic, evalObjectPredWith_historic]

/-- CR 700.6 / CR 109.1 / CR 400.1: Exact characterization of `ObjectPred.historic` on any live
`GameObject` in any zone (battlefield permanent, stack spell, card in hand/graveyard/library/
exile/command/ante/outside, token, or copy). -/
theorem evalObjectPredWith_live_historic (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (o : GameObject) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.live o) ObjectPred.historic hoist =
      let st := boardState g env
      (st.isArtifact o || st.isLegendary o || st.hasSubtype o .saga) := by
  rw [evalObjectPredWith_historic]
  rfl

/-- CR 700.6: When `env.lookBackState? = none`, live historic evaluation reads directly from `g`. -/
theorem evalObjectPredWith_live_historic_no_lookBack (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hlb : env.lookBackState? = none)
    (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.live o) ObjectPred.historic hoist =
      (g.isArtifact o || g.isLegendary o || g.hasSubtype o .saga) := by
  rw [evalObjectPredWith_live_historic]
  simp [boardState, hlb]

/-- CR 700.6 / CR 608.2h: Exact characterization of `ObjectPred.historic` on an LKI `EventObject`
snapshot. -/
theorem evalObjectPredWith_lki_historic (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (eo : EventObject) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.lki eo) ObjectPred.historic hoist =
      (eo.types.contains .artifact || eo.supertypes.contains .legendary || eo.subtypes.contains .saga) := by
  rw [evalObjectPredWith_historic]
  rfl

/-- CR 700.6: Exact negation characterization for `ObjectPred.not ObjectPred.historic`
(e.g. `"that's not historic"`, *Desynchronization*). -/
theorem evalObjectPredWith_not_historic (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v (.not ObjectPred.historic) hoist =
      !((viewTypes (boardState g env) v).contains .artifact ||
        (viewSupertypes (boardState g env) v).contains .legendary ||
        viewHasSubtype (boardState g env) v .saga) := by
  unfold evalObjectPredWith
  have hfuel : defaultEvalFuel = (defaultEvalFuel - 3) + 3 := rfl
  rw [hfuel, evalObjectPredFuel.eq_def]
  exact congrArg (!·) (evalObjectPredFuel_historic ops g env v hoist (defaultEvalFuel - 3))

/-- CR 700.6: Live negation characterization for `ObjectPred.not ObjectPred.historic`. -/
theorem evalObjectPredWith_live_not_historic (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (o : GameObject) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.live o) (.not ObjectPred.historic) hoist =
      let st := boardState g env
      !(st.isArtifact o || st.isLegendary o || st.hasSubtype o .saga) := by
  rw [evalObjectPredWith_not_historic]
  rfl

/-- CR 700.6 / CR 608.2h: LKI negation characterization for `ObjectPred.not ObjectPred.historic`. -/
theorem evalObjectPredWith_lki_not_historic (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (eo : EventObject) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.lki eo) (.not ObjectPred.historic) hoist =
      !(eo.types.contains .artifact || eo.supertypes.contains .legendary || eo.subtypes.contains .saga) := by
  rw [evalObjectPredWith_not_historic]
  rfl

/-- CR 700.6: Having the artifact card type is sufficient for `ObjectPred.historic`. -/
theorem evalObjectPredWith_historic_of_artifact (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx)
    (h : (viewTypes (boardState g env) v).contains .artifact = true) :
    evalObjectPredWith ops g env v ObjectPred.historic hoist = true := by
  rw [evalObjectPredWith_historic, h]; rfl

/-- CR 700.6: Having the legendary supertype is sufficient for `ObjectPred.historic`. -/
theorem evalObjectPredWith_historic_of_legendary (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx)
    (h : (viewSupertypes (boardState g env) v).contains .legendary = true) :
    evalObjectPredWith ops g env v ObjectPred.historic hoist = true := by
  rw [evalObjectPredWith_historic, h]; simp

/-- CR 700.6: Having the Saga subtype is sufficient for `ObjectPred.historic`. -/
theorem evalObjectPredWith_historic_of_saga (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx)
    (h : viewHasSubtype (boardState g env) v .saga = true) :
    evalObjectPredWith ops g env v ObjectPred.historic hoist = true := by
  rw [evalObjectPredWith_historic, h]; simp

/-- CR 700.6 exclusivity: An object lacking the artifact card type, the legendary supertype,
and the Saga subtype is not historic (regardless of any other types, supertypes, or subtypes). -/
theorem evalObjectPredWith_historic_false_of_none (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx)
    (hArt : (viewTypes (boardState g env) v).contains .artifact = false)
    (hLeg : (viewSupertypes (boardState g env) v).contains .legendary = false)
    (hSaga : viewHasSubtype (boardState g env) v .saga = false) :
    evalObjectPredWith ops g env v ObjectPred.historic hoist = false := by
  rw [evalObjectPredWith_historic, hArt, hLeg, hSaga]; rfl

/-- CR 700.6 / CR 112.1: Exact evaluation of the conjunction `"historic spell"`
(`.all #[ObjectPred.historic, .isKind .spell]`). -/
theorem evalObjectPredWith_historic_spell (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v (.all #[ObjectPred.historic, .isKind .spell]) hoist =
      (((viewTypes (boardState g env) v).contains .artifact ||
        (viewSupertypes (boardState g env) v).contains .legendary ||
        viewHasSubtype (boardState g env) v .saga) &&
        evalObjectPredFuel ops g env v (.isKind .spell) hoist (defaultEvalFuel - 1)) := by
  unfold evalObjectPredWith
  have hfuel : defaultEvalFuel = (defaultEvalFuel - 3) + 3 := rfl
  rw [hfuel, evalObjectPredFuel.eq_def]
  change (#[ObjectPred.historic, .isKind .spell] : Array ObjectPred).all
      (fun q => evalObjectPredFuel ops g env v q hoist ((defaultEvalFuel - 3) + 2)) = _
  rw [← Array.all_toList]
  change ([ObjectPred.historic, .isKind .spell] : List ObjectPred).all
      (fun q => evalObjectPredFuel ops g env v q hoist ((defaultEvalFuel - 3) + 2)) = _
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [evalObjectPredFuel_historic]
  rfl

/-- CR 700.6: Exact evaluation of `"nonland permanent that's not historic"`
(`.all #[.not (.hasType .land), .not ObjectPred.historic]`, e.g. *Desynchronization*). -/
theorem evalObjectPredWith_nonland_not_historic (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v
        (.all #[.not (.hasType .land), .not ObjectPred.historic]) hoist =
      (!(viewTypes (boardState g env) v).contains .land &&
        !((viewTypes (boardState g env) v).contains .artifact ||
          (viewSupertypes (boardState g env) v).contains .legendary ||
          viewHasSubtype (boardState g env) v .saga)) := by
  unfold evalObjectPredWith
  have hfuel : defaultEvalFuel = (defaultEvalFuel - 4) + 4 := rfl
  rw [hfuel, evalObjectPredFuel.eq_def]
  change (#[ObjectPred.not (.hasType .land), .not ObjectPred.historic] : Array ObjectPred).all
      (fun q => evalObjectPredFuel ops g env v q hoist ((defaultEvalFuel - 4) + 3)) = _
  rw [← Array.all_toList]
  change ([ObjectPred.not (.hasType .land), .not ObjectPred.historic] : List ObjectPred).all
      (fun q => evalObjectPredFuel ops g env v q hoist ((defaultEvalFuel - 4) + 3)) = _
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  have h1 : evalObjectPredFuel ops g env v (.not (.hasType .land)) hoist ((defaultEvalFuel - 4) + 3) =
      !(viewTypes (boardState g env) v).contains .land := by
    rw [evalObjectPredFuel.eq_def]
    dsimp only
    rw [evalObjectPredFuel.eq_def]; rfl
  have h2 : evalObjectPredFuel ops g env v (.not ObjectPred.historic) hoist ((defaultEvalFuel - 4) + 3) =
      !((viewTypes (boardState g env) v).contains .artifact ||
        (viewSupertypes (boardState g env) v).contains .legendary ||
        viewHasSubtype (boardState g env) v .saga) := by
    rw [evalObjectPredFuel.eq_def]
    dsimp only
    exact congrArg (!·) (evalObjectPredFuel_historic ops g env v hoist (defaultEvalFuel - 4))
  rw [h1, h2]

/-- CR 700.6 / CR 608.2h: A frozen LKI `GameObject` (`o.isLkiSnapshot = true`) evaluates
`ObjectPred.historic` directly from its frozen `printed` types, supertypes, and subtypes. -/
theorem evalObjectPredWith_live_lkiSnapshot_historic (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hlki : o.isLkiSnapshot = true)
    (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env (.live o) ObjectPred.historic hoist =
      (o.printed.types.contains .artifact || o.printed.supertypes.contains .legendary ||
        o.printed.subtypes.contains .saga) := by
  rw [evalObjectPredWith_live_historic]
  dsimp only
  have hArt : (boardState g env).isArtifact o = o.printed.types.contains .artifact := by
    unfold Game.isArtifact Game.hasType Game.types
    simp [hlki]
  have hLeg : (boardState g env).isLegendary o = o.printed.supertypes.contains .legendary := by
    unfold Game.isLegendary Game.hasSupertype Game.supertypes
    simp [hlki]
  have hSaga : (boardState g env).hasSubtype o .saga = o.printed.subtypes.contains .saga := by
    unfold Game.hasSubtype Game.subtypes Game.evalLayer4 Game.evalLayer4Full
    simp [hlki]
  rw [hArt, hLeg, hSaga]

/-! ### 4. CR 700.6 Runtime Full, Layer 5–7 Static/Trigger Evaluators & `countsTowardStoried` -/

/-- CR 700.6: Full post-Layer-7 `EvalExpr.evalObjectPred` on `ObjectPred.historic`. -/
theorem evalObjectPred_historic (g : Game) (env : EvalEnv) (v : ObjectView) :
    evalObjectPred g env v ObjectPred.historic =
      ((viewTypes (boardState g env) v).contains .artifact ||
        (viewSupertypes (boardState g env) v).contains .legendary ||
        viewHasSubtype (boardState g env) v .saga) :=
  evalObjectPredWith_historic fullOps g env v {}

/-- CR 700.6: Full post-Layer-7 `EvalExpr.evalObjectPred` on a live object with no look-back
override. -/
theorem evalObjectPred_live_historic (g : Game) (env : EvalEnv) (o : GameObject)
    (hlb : env.lookBackState? = none) :
    evalObjectPred g env (.live o) ObjectPred.historic =
      (g.isArtifact o || g.isLegendary o || g.hasSubtype o .saga) :=
  evalObjectPredWith_live_historic_no_lookBack fullOps g env o hlb {}

/-- CR 700.6 / CR 608.2h: Full post-Layer-7 `EvalExpr.evalObjectPred` on an LKI `EventObject`. -/
theorem evalObjectPred_lki_historic (g : Game) (env : EvalEnv) (eo : EventObject) :
    evalObjectPred g env (.lki eo) ObjectPred.historic =
      (eo.types.contains .artifact || eo.supertypes.contains .legendary || eo.subtypes.contains .saga) :=
  evalObjectPredWith_lki_historic fullOps g env eo {}

end EvalExpr

namespace Game

/-- CR 700.6: `Game.evalStaticPredCore` on `ObjectPred.historic`. -/
theorem evalStaticPredCore_historic (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (colorOf : GameObject → ColorSet) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) :
    g.evalStaticPredCore src srcCtrl target ObjectPred.historic colorOf ok ptOf? kwOf?
        triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility? =
      (g.isArtifact target || g.isLegendary target || g.hasSubtype target .saga) := by
  unfold evalStaticPredCore
  exact EvalExpr.evalObjectPredWith_live_historic_no_lookBack _ g _ target rfl {}

/-- CR 700.6: Layer-5 `Game.evalStaticPredL5` on `ObjectPred.historic`. -/
theorem evalStaticPredL5_historic (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) :
    g.evalStaticPredL5 src srcCtrl target ObjectPred.historic ok ptOf? kwOf?
        triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility? =
      (g.isArtifact target || g.isLegendary target || g.hasSubtype target .saga) := by
  unfold evalStaticPredL5
  exact evalStaticPredCore_historic g src srcCtrl target g.colors ok ptOf? kwOf?
    triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility?

/-- CR 700.6: Full post-Layer-7 `Game.evalStaticPredFull` on `ObjectPred.historic`. -/
theorem evalStaticPredFull_historic (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (ok : GameObject → Bool := fun _ => true) :
    g.evalStaticPredFull src srcCtrl target ObjectPred.historic ok =
      (g.isArtifact target || g.isLegendary target || g.hasSubtype target .saga) := by
  unfold evalStaticPredFull
  exact evalStaticPredL5_historic g src srcCtrl target ok _ _ _ _ _ _ _

/-- CR 700.6 / CR 603.2: Trigger predicate evaluator `Game.evalTriggerPred` on
`ObjectPred.historic`, covering both plain triggers and `TriggerMatchCtx`-bound triggers. -/
theorem evalTriggerPred_historic (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target ObjectPred.historic triggerSubject? matchCtx? =
      (g.isArtifact target || g.isLegendary target || g.hasSubtype target .saga) := by
  unfold evalTriggerPred
  cases matchCtx? with
  | none =>
    exact evalStaticPredL5_historic g src srcCtrl target (fun _ => true) _ _ _ _ _ _ _
  | some mc =>
    exact EvalExpr.evalObjectPredWith_live_historic_no_lookBack _ g _ target rfl {}

/-- CR 700.6 / CR 613.1f: Layer-6 dependency-aware `evalStaticPredMaybeTargetKw` resolves
`ObjectPred.historic` deterministically (`some ...`) without depending on the target's Layer-6
keywords. -/
theorem evalStaticPredMaybeTargetKw_historic (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    g.evalStaticPredMaybeTargetKw src srcCtrl target ObjectPred.historic ok ptOf?
        peerKwOf? peerHasKwExtra? =
      some (g.isArtifact target || g.isLegendary target || g.hasSubtype target .saga) := by
  rw [ObjectPred.historic_eq]
  rw [evalStaticPredMaybeTargetKw.eq_def]
  change (Array.attach #[ObjectPred.hasType .artifact, .hasSupertype .legendary,
      .hasSubtype (.literal .saga)]).foldl (fun acc ⟨q, _⟩ =>
        match acc with
        | some true => some true
        | _ =>
          match g.evalStaticPredMaybeTargetKw src srcCtrl target q ok ptOf? peerKwOf? peerHasKwExtra? with
          | some true => some true
          | some false => acc
          | none => none) (some false) = _
  rw [← Array.foldl_toList]
  have hfold : ∀ (xs : List { x : ObjectPred // x ∈ (#[ObjectPred.hasType .artifact,
      .hasSupertype .legendary, .hasSubtype (.literal .saga)] : Array ObjectPred) }) (init : Option Bool),
      xs.foldl (fun acc q =>
        match acc with
        | some true => some true
        | _ =>
          match g.evalStaticPredMaybeTargetKw src srcCtrl target q.1 ok ptOf? peerKwOf? peerHasKwExtra? with
          | some true => some true
          | some false => acc
          | none => none) init =
      (xs.map Subtype.val).foldl (fun acc q =>
        match acc with
        | some true => some true
        | _ =>
          match g.evalStaticPredMaybeTargetKw src srcCtrl target q ok ptOf? peerKwOf? peerHasKwExtra? with
          | some true => some true
          | some false => acc
          | none => none) init := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x rest ih => intro init; simp only [List.foldl_cons, List.map_cons]; exact ih _
  rw [hfold]
  have hmap : (Array.attach #[ObjectPred.hasType .artifact, .hasSupertype .legendary,
      .hasSubtype (.literal .saga)]).toList.map Subtype.val =
      [ObjectPred.hasType .artifact, .hasSupertype .legendary, .hasSubtype (.literal .saga)] := by
    simp
  rw [hmap]
  simp only [List.foldl_cons, List.foldl_nil]
  have h1 : g.evalStaticPredMaybeTargetKw src srcCtrl target (.hasType .artifact) ok ptOf?
      peerKwOf? peerHasKwExtra? = some (g.isArtifact target) := by
    rw [evalStaticPredMaybeTargetKw.eq_def]
    dsimp only
    rw [predMentionsKeyword_hasType .artifact]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    have hf : EvalExpr.defaultEvalFuel = (EvalExpr.defaultEvalFuel - 1) + 1 := rfl
    rw [hf, EvalExpr.evalObjectPredFuel.eq_def]; rfl
  have h2 : g.evalStaticPredMaybeTargetKw src srcCtrl target (.hasSupertype .legendary) ok ptOf?
      peerKwOf? peerHasKwExtra? = some (g.isLegendary target) := by
    rw [evalStaticPredMaybeTargetKw.eq_def]
    dsimp only
    rw [predMentionsKeyword_hasSupertype .legendary]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    have hf : EvalExpr.defaultEvalFuel = (EvalExpr.defaultEvalFuel - 1) + 1 := rfl
    rw [hf, EvalExpr.evalObjectPredFuel.eq_def]; rfl
  have h3 : g.evalStaticPredMaybeTargetKw src srcCtrl target (.hasSubtype (.literal .saga)) ok ptOf?
      peerKwOf? peerHasKwExtra? = some (g.hasSubtype target .saga) := by
    rw [evalStaticPredMaybeTargetKw.eq_def]
    dsimp only
    rw [predMentionsKeyword_hasSubtype_literal .saga]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    have hf : EvalExpr.defaultEvalFuel = (EvalExpr.defaultEvalFuel - 1) + 1 := rfl
    rw [hf, EvalExpr.evalObjectPredFuel.eq_def]; rfl
  rw [h1, h2, h3]
  cases g.isArtifact target <;> cases g.isLegendary target <;> cases g.hasSubtype target .saga <;> rfl

/-- CR 700.6 / CR 613.1f: Layer-6 dependency-aware `evalStaticPredMaybeTargetKw` resolves
`ObjectPred.not ObjectPred.historic` deterministically (`some (!...)`). -/
theorem evalStaticPredMaybeTargetKw_not_historic (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    g.evalStaticPredMaybeTargetKw src srcCtrl target (.not ObjectPred.historic) ok ptOf?
        peerKwOf? peerHasKwExtra? =
      some !(g.isArtifact target || g.isLegendary target || g.hasSubtype target .saga) := by
  rw [evalStaticPredMaybeTargetKw.eq_def]
  dsimp only
  rw [evalStaticPredMaybeTargetKw_historic g src srcCtrl target ok ptOf? peerKwOf? peerHasKwExtra?]
  rfl

/-- CR 700.6: On any battlefield permanent `o`, `Game.countsTowardStoried` agrees identically with
`EvalExpr.evalObjectPred g env (.live o) ObjectPred.historic` (commuting the legendary/artifact
disjunction). -/
theorem countsTowardStoried_eq_evalObjectPred_historic (g : Game) (env : EvalEnv)
    (o : GameObject) (hbf : o.isOnBattlefield = true) (hlb : env.lookBackState? = none) :
    g.countsTowardStoried o = EvalExpr.evalObjectPred g env (.live o) ObjectPred.historic := by
  unfold countsTowardStoried
  rw [EvalExpr.evalObjectPred_live_historic g env o hlb, hbf, Bool.true_and]
  cases g.isLegendary o <;> cases g.isArtifact o <;> cases g.hasSubtype o .saga <;> rfl

/-- `Game.countsTowardStoried` is `false` for any object not currently on the battlefield
(including phased-out permanents and non-battlefield cards/spells). -/
theorem countsTowardStoried_offBattlefield_false (g : Game) (o : GameObject)
    (hoff : o.isOnBattlefield = false) :
    g.countsTowardStoried o = false := by
  unfold countsTowardStoried
  simp [hoff]

/-- CR 700.6 multi-qualification: An object that is simultaneously legendary, an artifact, and a
Saga evaluates `countsTowardStoried` to `true` (a single boolean match). -/
theorem countsTowardStoried_multi_historic (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true)
    (hLeg : g.isLegendary o = true) (hArt : g.isArtifact o = true)
    (hSaga : g.hasSubtype o .saga = true) :
    g.countsTowardStoried o = true := by
  unfold countsTowardStoried
  simp [hbf, hLeg, hArt, hSaga]

/-- CR 700.6 single-counting bound: Every controlled permanent contributes at most 1 to
`Game.storiedPermanentCount`, even if it satisfies two or all three historic criteria. -/
theorem storiedPermanentCount_le_permanentsOf_size (g : Game) (p : PlayerId) :
    g.storiedPermanentCount p ≤ (g.permanentsOf p).size := by
  unfold storiedPermanentCount
  exact Array.size_filter_le

/-! ### 5. CR 700.6 / CR 708.2a Face-Down Masking & CR 608.2h `Game.snapshot` Agreement -/

/-- CR 708.2a / CR 700.6: Any face-down masked permanent or spell (`isFaceDownMasked o = true`,
whether a 2/2 Morph/Manifest/Disguise/Cloak creature or a face-down Forest land) has no
artifact card type, no legendary supertype, and no Saga subtype in its Layer 1 copiable values. -/
theorem copiableValues_faceDownMasked_not_historic (g : Game) (o : GameObject)
    (hfd : isFaceDownMasked o = true)
    (hnc : o.status.faceDownCyberman = false := by rfl) :
    (g.copiableValues o).types.contains .artifact = false ∧
    (g.copiableValues o).supertypes.contains .legendary = false ∧
    (g.copiableValues o).subtypes.contains .saga = false := by
  unfold copiableValues
  simp only [hfd, ↓reduceIte]
  cases o.status.faceDownForest with
  | true =>
    simp only [↓reduceIte]
    refine ⟨by simp, by simp, ?_⟩
    apply Bool.eq_false_iff.mpr
    intro hmem
    have hlist : CardSubtype.saga ∈ [CardSubtype.forest] :=
      Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmem)
    simp only [List.mem_singleton] at hlist
    exact CardSubtype.saga_not_mem_basicLandSubtypes (by
      rw [hlist]; unfold CardSubtype.basicLandSubtypes; simp)
  | false =>
    simp only [hnc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simp, by simp, by simp⟩

/-- CR 708.2a / CR 700.6: Any non-Cyberman face-down masked permanent or spell has no artifact
card type, no legendary supertype, and no Saga subtype in `Game.baseCard`. -/
theorem baseCard_faceDownMasked_not_historic (g : Game) (o : GameObject)
    (hfd : isFaceDownMasked o = true)
    (hnc : o.status.faceDownCyberman = false := by rfl) :
    (g.baseCard o).types.contains .artifact = false ∧
    (g.baseCard o).supertypes.contains .legendary = false ∧
    (g.baseCard o).subtypes.contains .saga = false := by
  unfold baseCard
  have hsd : o.status.faceDown = true := by
    unfold isFaceDownMasked at hfd
    exact (Bool.and_eq_true _ _ |>.mp hfd).1
  simp only [hsd, Bool.not_true, Bool.and_false, Bool.false_and]
  exact copiableValues_faceDownMasked_not_historic g o hfd hnc

/-- CR 708.2a / CR 700.6: A face-down creature spell on the stack (`isFaceDownMasked o = true`,
`o.status.faceDownForest = false`, `o.status.faceDownCyberman = false`, `isBestowAura o = false`)
evaluates in `evalLayer4NonBattlefield` with no artifact card type, no legendary supertype, and
no Saga subtype, regardless of whether its hidden front face is legendary, an artifact, or a Saga. -/
theorem evalLayer4NonBattlefield_faceDownMasked_not_historic (g : Game) (o : GameObject)
    (hfd : isFaceDownMasked o = true) (hfor : o.status.faceDownForest = false)
    (hnc : o.status.faceDownCyberman = false := by rfl)
    (hnb : isBestowAura o = false) :
    (g.evalLayer4NonBattlefield o).types.contains .artifact = false ∧
    (g.evalLayer4NonBattlefield o).supertypes.contains .legendary = false ∧
    (g.evalLayer4NonBattlefield o).subtypes.contains .saga = false := by
  unfold evalLayer4NonBattlefield
  have hsd : o.status.faceDown = true := by
    unfold isFaceDownMasked at hfd
    exact (Bool.and_eq_true _ _ |>.mp hfd).1
  have hbc : g.baseCard o =
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2),
        keywords := if o.status.faceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[] } := by
    unfold baseCard copiableValues
    simp only [hsd, Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte, hfd, hfor, hnc,
      Bool.false_eq_true]
  simp only [hfd, ↓reduceIte, hnb, Bool.not_true, Bool.false_and, Bool.false_eq_true]
  rw [hbc]
  have hsubsEmpty : (if (g.evalLayer3 o).isEmpty then (#[] : Array CardSubtype)
      else (#[] : Array CardSubtype).map (TextChange.applySubtype (g.evalLayer3 o))) = #[] := by
    cases (g.evalLayer3 o).isEmpty <;> simp
  simp only [hsubsEmpty]
  exact ⟨by simp, by simp, by simp⟩

/-- CR 708.2a / CR 700.6 / CR 701.54c: A face-down permanent on the battlefield
(`o.isOnBattlefield = true`, `o.status.faceDown = true`, `o.status.faceDownForest = false`,
`o.isLkiSnapshot = false`, `isBestowAura o = false`) that is not a legendary Ring-bearer
(`g.isLegendaryRingBearer o = false`) and has no pending Layer-4 continuous effects
(`(g.evalLayer4Prepare o).pending = #[]`) is not historic, regardless of whether its printed
front face is an artifact, legendary, or a Saga. -/
theorem evalLayer4Full_battlefield_faceDown_clean_not_historic (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hbf : o.isOnBattlefield = true)
    (hsd : o.status.faceDown = true) (hfor : o.status.faceDownForest = false)
    (hnc : o.status.faceDownCyberman = false := by rfl)
    (hnb : isBestowAura o = false)
    (hnotRb : g.isLegendaryRingBearer o = false)
    (hpend : (g.evalLayer4Prepare o none).pending = #[]) :
    (g.evalLayer4Full o).types.contains .artifact = false ∧
    (g.evalLayer4Full o).supertypes.contains .legendary = false ∧
    (g.evalLayer4Full o).subtypes.contains .saga = false := by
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
    simp [hsd, hfd, hfor, hnc]
  dsimp only
  simp only [hfbc, hsd, hnotRb, Bool.true_or, ↓reduceIte, hnb, Bool.not_true, Bool.false_and,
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
    · simp [CardDef.hasSimpleKeyword, KeywordAbility.hasSimple]
      rfl
  have hAnyEmpty : ∀ (f : StaticAbility → Bool), (#[] : Array StaticAbility).any f = false :=
    fun _ => by simp
  simp only [hsubsEmpty, hchFalse, hAnyEmpty, Bool.false_or, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨by simp, by simp, by simp⟩

/-- CR 700.6 / CR 608.2h / CR 113.7a: Evaluating `ObjectPred.historic` on `ObjectView.lki (g.snapshot o)`
matches `Game.evalLayer4Full o` directly across all three CR 700.6 criteria. -/
theorem evalObjectPredWith_lki_snapshot_historic (ops : EvalExpr.CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hoist : EvalExpr.HoistedPredCtx) :
    EvalExpr.evalObjectPredWith ops g env (.lki (g.snapshot o)) ObjectPred.historic hoist =
      ((g.evalLayer4Full o).types.contains .artifact ||
        (g.evalLayer4Full o).supertypes.contains .legendary ||
        (g.evalLayer4Full o).subtypes.contains .saga) := by
  rw [EvalExpr.evalObjectPredWith_lki_historic]
  unfold Game.snapshot
  rfl

/-- CR 700.6 / CR 608.2h: For any frozen LKI `GameObject` (`o.isLkiSnapshot = true`), evaluating
`ObjectPred.historic` on `ObjectView.lki (g.snapshot o)` agrees identically with evaluating it
on `ObjectView.live o`. -/
theorem evalObjectPredWith_lki_snapshot_eq_live_lkiSnapshot (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (o : GameObject) (hlki : o.isLkiSnapshot = true)
    (hoist : EvalExpr.HoistedPredCtx) :
    EvalExpr.evalObjectPredWith ops g env (.lki (g.snapshot o)) ObjectPred.historic hoist =
      EvalExpr.evalObjectPredWith ops g env (.live o) ObjectPred.historic hoist := by
  rw [evalObjectPredWith_lki_snapshot_historic,
    EvalExpr.evalObjectPredWith_live_lkiSnapshot_historic ops g env o hlki]
  unfold evalLayer4Full
  simp [hlki]

end Game

end Mtg.Engine
