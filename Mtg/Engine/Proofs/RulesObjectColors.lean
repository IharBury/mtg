import Mtg.Engine.Card.ExprTraverse
import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesFiveColors

/-!
# CR 105.2 Object Color Classification Formal Proofs (`Mtg.Engine.Proofs.RulesObjectColors`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 105.2**
and its subrules **105.2a–c** (6 November 2026 Comprehensive Rules):

> **105.2.** An object can be one or more of the five colors, or it can be no
> color at all. An object is the color or colors of the mana symbols in its mana
> cost, regardless of the color of its frame. An object's color or colors may
> also be defined by a color indicator or a characteristic-defining ability.
> See rule 202.2.
> **105.2a.** A monocolored object is exactly one of the five colors.
> **105.2b.** A multicolored object is two or more of the five colors.
> **105.2c.** A colorless object has no color.

*(Scope note: hybrid Phyrexian mana symbols such as `{G/W/P}` are not yet
modeled in `ManaSymbol` — see CR 107.4 / CR 202.2 — so this suite is scoped to
the modeled mana symbols alongside color indicators, color-defining CDAs, Layer-5
color effects, and downstream runtime consumers. Color-indicator parsing/union
and `baseColorsL5` CDA overriding are further proved in
`Proofs/RulesColorIndicator.lean` (`Game.baseColorsL5_colorCda_overrides_colorIndicator`),
and `ManaObjectPred.isMonocoloredOfColor` rejection of colorless/multicolored
spells is proved in `Proofs/RulesChooseColor.lean`
(`ManaObjectPred.satisfies_monocoloredOfColor_{colorless,multicolored}_false`).)*

The suite is organized into seven sections:

1. **Core `ColorSet` Classification Algebra, Exclusive Tripartition &
   `sharesColor` / Layer-3 / Layer-5 Laws (`Color.lean`, `Card/Primitives.lean`,
   CR 105.2 / 105.2a–c / 612.2 / 613.1c,e)**:
   - `ColorSet.isColorless_not_monocolored`,
     `ColorSet.isColorless_not_multicolored`,
     `ColorSet.isMonocolored_not_multicolored`,
     `ColorSet.colorless_mono_multi_exclusive`,
     `ColorSet.not_isColorless_iff_mono_or_multi`,
     `ColorSet.not_isColorless_iff_exists_color`,
     `ColorSet.isColorless_iff_toList_nil`,
     `ColorSet.isMonocolored_iff_exists_singleton`,
     `ColorSet.isMonocolored_iff_toList_length_one`,
     `ColorSet.isMulticolored_iff_exists_two_distinct`,
     `ColorSet.isMulticolored_iff_toList_length_ge_two`,
     `ColorSet.all32`, `ColorSet.all32_length`, `ColorSet.all32_complete`,
     `ColorSet.all32_nodup`, `ColorSet.all32_classification_counts`,
     `ColorSet.sharesColor_self_iff_not_colorless`,
     `ColorSet.sharesColor_empty_self_false`,
     `ColorSet.sharesColor_singleton_iff`,
     `ColorSet.sharesColor_monocolored_iff_eq`,
     `ColorSet.sharesColor_union_left`,
     `ColorSet.union_isColorless_iff`,
     `ColorSet.union_isMulticolored_of_distinct_singletons`,
     `ColorSet.diff_self_isColorless`,
     `ColorSet.insert_not_isColorless`,
     `ColorSet.insert_isMulticolored_of_ne`,
     `ColorSet.toString_colorless`, `ColorSet.toString_singleton`,
     `ColorSet.applyTextChanges_isColorless_iff`,
     `ColorSet.applyTextChanges_preserves_monocolored`,
     `ColorSet.applyTextChanges_count_le`,
     `ColorSet.applyTextChanges_multicolored_collapse_to_monocolored`,
     `ColorSetMod.apply_set_empty_isColorless`,
     `ColorSetMod.apply_set_singleton_isMonocolored`,
     `ColorSetMod.apply_set_multicolored`,
     `ColorSetMod.apply_add_singleton_on_empty_isMonocolored`,
     `ColorSetMod.apply_add_distinct_isMulticolored`,
     `ColorSetMod.apply_remove_all_isColorless`.

2. **Printed Mana Costs, `CardDef.colors`, Labels & AST Invariance
   (`Mana.lean`, `Card/CardDef.lean`, `Card/ManaTypes.lean`, `Card/Expr.lean`,
   `Card/ExprTraverse.lean`, CR 105.2a–c / 202.2 / 204.2 / 702.114a)**:
   - `ManaSymbol.colorContribution_noncolored_isColorless`,
     `ManaSymbol.colorContribution_single_colored_isMonocolored`,
     `ManaSymbol.colorContribution_hybrid_isMulticolored_iff`,
     `ManaSymbol.colorContribution_hybrid_same_isMonocolored`,
     `ManaCost.colors_empty_isColorless`,
     `ManaCost.colors_zero_isColorless`,
     `ManaCost.colors_ofGeneric_isColorless`,
     `ManaCost.colors_colorless_sym_isColorless`,
     `ManaCost.colors_ofColor_isMonocolored`,
     `ManaCost.colors_ofGenericAndColor_isMonocolored`,
     `ManaCost.colors_ofHybrid_isMulticolored_iff`,
     `ManaCost.colors_ofColors_two_isMulticolored_iff`,
     `ManaCost.colors_ofColors_all_isMulticolored`,
     `CardDef.colors_noCost_noIndicator_isColorless`,
     `CardDef.colors_singleColor_isMonocolored`,
     `CardDef.colors_twoDistinctColors_isMulticolored`,
     `CardDef.colors_manaPlusDistinctIndicator_isMulticolored`,
     `CardDef.colors_devoid_always_isColorless`,
     `ManaObjectPred.label_isColorless`,
     `ManaObjectPred.label_isMulticolored`,
     `ManaObjectPred.label_isMonocoloredOfColor`,
     `ExprTransform.id_mapObjectPred_colorCount`,
     `ExprTransform.id_mapValueExpr_colorCountAmong`.

3. **Runtime Layer-5 Color Evaluation, Color CDAs, Face-Down Masking, Active
   Effects, `isColorlessNonland` & Snapshot Consistency (`Layers/Layer4.lean`,
   `Layers/Layer5.lean`, `Layers/Snapshot.lean`, CR 105.2 / 202.2 / 604.3 /
   613.1e / 613.3 / 708.2a)**:
   - `Game.colors_tripartition`,
     `Game.baseColorsL5_faceDownMasked_isColorless`,
     `Game.baseColorsL5_faceDownExiled_isColorless`,
     `Game.colors_faceDown_noL5_isColorless`,
     `Game.colors_clean_eq_printed`,
     `Game.colors_colorCda_noL5_eq`,
     `Game.colors_single_activeEffect_eq`,
     `Game.colors_activeEffect_set_empty_isColorless`,
     `Game.colors_activeEffect_set_singleton_isMonocolored`,
     `Game.colors_activeEffect_add_singleton_on_colorless_isMonocolored`,
     `Game.colors_activeEffect_add_distinct_isMulticolored`,
     `Game.colors_activeEffect_remove_all_isColorless`,
     `Game.isColorlessNonland_iff`,
     `Game.isColorlessNonland_false_of_monocolored`,
     `Game.isColorlessNonland_false_of_multicolored`,
     `Game.snapshot_colors_classification`.

4. **Runtime Expression & Layer-4 Evaluation (`Layers/EvalExprCore.lean`,
   `Layers/EvalExpr.lean`, `Layers/Layer4.lean`, CR 105.2a–c / 608.2h)**:
   - `EvalExpr.evalObjectPredWith_colorless_iff`,
     `EvalExpr.evalObjectPredWith_monocolored_iff`,
     `EvalExpr.evalObjectPredWith_multicolored_iff`,
     `EvalExpr.evalObjectPredWith_colored_iff`,
     `EvalExpr.evalObjectPredWith_color_tripartition`,
     `EvalExpr.evalObjectPredWith_colorless_hasColor_false`,
     `EvalExpr.evalObjectPredWith_monocolored_unique_color`,
     `EvalExpr.evalObjectPredWith_multicolored_two_distinct_colors`,
     `EvalExpr.evalObjectPredWith_shares_color_false_of_colorless`,
     `EvalExpr.evalObjectPredWith_shares_color_inZones_iff`,
     `EvalExpr.evalObjectPredWith_shares_color_inZones_false_of_others_colorless`,
     `EvalExpr.evalObjectPredWith_shares_color_inZones_true_of_shared_color`,
     `EvalExpr.evalValueFromObjViews_colorCountAmong_eq`,
     `EvalExpr.evalValueFromObjViews_colorCountAmong_bounds`,
     `EvalExpr.evalValueFromObjViews_colorCountAmong_all_colorless_zero`,
     `EvalExpr.evalValueFromObjViews_colorCountAmong_singleton`,
     `EvalExpr.evalValueWith_colorCountAmong`,
     `EvalExpr.evalValueWith_colorCountAmong_bounds`,
     `EvalExpr.evalValueWith_colorCountAmong_all_colorless_zero`,
     `EvalExpr.evalValueFromObjViews_aggregate_sum_colorCount_colorless_zero`,
     `EvalExpr.evalConditionWith_sharesColorWithTriggerMana_colorless_objs_false`,
     `Game.evalObjPredL4With_colorless_iff`,
     `Game.evalObjPredL4With_monocolored_iff`,
     `Game.evalObjPredL4With_multicolored_iff`,
     `Game.evalObjPredL4With_colored_iff`,
     `Game.evalObjPredL4With_color_tripartition`.

5. **Runtime Targeting, CR 105.2c `.shareCharacteristic .color`, Protection,
   Hexproof-From & Intimidate (`Targeting.lean`, `Layers/CombatQueries.lean`,
   CR 105.2a–c / 115.1 / 702.11d / 702.13b / 702.16)**:
   - `Game.satisfiesPreparedConstraintWith_shareColor_iff`,
     `Game.satisfiesPreparedConstraintWith_shareColor_false_of_any_colorless`,
     `Game.satisfiesPreparedConstraintWith_shareColor_pair_iff`,
     `Game.buildTargetAttrCache_shareColor_lookup`,
     `Game.satisfiesGroupConstraint_shareColor_iff`,
     `Game.satisfiesGroupConstraint_shareColor_false_of_any_colorless`,
     `Game.satisfiesGroupConstraint_shareColor_pair_colorless_false`,
     `Game.satisfiesGroupConstraint_shareColor_pair_iff`,
     `Game.legalTargetsForDomainLeaf_battlefield_colorCount_mem`,
     `Game.legalTargetsForDomainLeaf_colorlessNonland_mem`,
     `Game.matchesProtectionQuality_colorless_iff`,
     `Game.matchesProtectionQuality_allColors_iff`,
     `Game.matchesProtectionQuality_color_literal_false_of_colorless`,
     `Game.matchesProtectionQuality_colorless_iff_not_allColors`,
     `Game.matchesQualityFilter_multicolored_iff`,
     `Game.matchesQualityFilter_allColors_iff`,
     `Game.matchesQualityFilter_eachOfItsColors_iff_sharesColor`,
     `Game.matchesQualityFilter_eachOfItsColors_false_of_colorless_holder`,
     `Game.matchesQualityFilter_eachOfItsColors_false_of_colorless_src`,
     `Game.canBlock_intimidate_false_of_colorless_nonartifact_blocker`,
     `Game.canBlock_intimidate_false_of_colorless_attacker_nonartifact_blocker`.

6. **Runtime Mana Spending Restrictions (`Card/ManaTypes.lean`,
   `ManaAbilities/Defs.lean`, CR 105.2a–c / 106.6)**:
   - `ManaObjectPred.satisfies_isColorless_iff`,
     `ManaObjectPred.satisfies_isMulticolored_iff`,
     `ManaObjectPred.satisfies_isMonocoloredOfColor_iff`,
     `ManaObjectPred.satisfies_color_classes_exclusive`,
     `ManaSpendRestriction.allows_onlyForSpells_isColorless_iff`,
     `ManaSpendRestriction.allows_onlyForSpells_isMulticolored_iff`,
     `ManaSpendRestriction.allows_onlyForSpells_isMonocoloredOfColor_iff`,
     `Game.proposedManaSpend_spell_color_fields`,
     `Game.restrictionAllowsProposed_onlyForSpells_isColorless_iff`,
     `Game.restrictionAllowsProposed_onlyForSpells_isMulticolored_iff`,
     `Game.restrictionAllowsProposed_onlyForSpells_isMonocoloredOfColor_iff`,
     `Game.proposedManaSpend_activatedAbility_sourceIsColorless`,
     `Game.restrictionAllowsProposed_onlyForAbilities_isColorless_iff`.

7. **Concrete End-to-End Non-Vacuity Witnesses (CR 105.2 / 105.2a–c)**:
   - `Game.concrete_cr105_2_classification_and_eval_witness`,
   - `Game.concrete_cr105_2c_shareColor_and_targeting_witness`,
   - `Game.concrete_cr105_2_layer5_transitions_witness`,
   - `Game.concrete_cr105_2_protection_and_mana_spend_witness`.
-/

namespace Mtg.Engine

/-! ### Local `LawfulBEq` / `LawfulHashable` Instances & List/Array Helpers -/

private local instance instLawfulBEqColorOC : LawfulBEq Color where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private local instance instLawfulBEqColorSetOC : LawfulBEq ColorSet where
  eq_of_beq {a b} h := by
    cases a with | mk w1 u1 b1 r1 g1 =>
    cases b with | mk w2 u2 b2 r2 g2 =>
    cases w1 <;> cases w2 <;> try cases h
    all_goals cases u1 <;> cases u2 <;> try cases h
    all_goals cases b1 <;> cases b2 <;> try cases h
    all_goals cases r1 <;> cases r2 <;> try cases h
    all_goals cases g1 <;> cases g2 <;> first | rfl | cases h
  rfl {a} := by
    cases a with | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl

private local instance instLawfulBEqPlayerIdOC : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a with | mk ia =>
    cases b with | mk ib =>
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by cases a with | mk ia => exact beq_self_eq_true ia

private local instance instLawfulBEqObjectIdOC : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a with | mk ra =>
    cases b with | mk rb =>
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by cases a with | mk ra => exact beq_self_eq_true ra

private local instance instLawfulBEqTargetOC : LawfulBEq Target where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> try cases h
    · exact congrArg Target.player (eq_of_beq h)
    · exact congrArg Target.permanent (eq_of_beq h)
    · exact congrArg Target.card (eq_of_beq h)
  rfl {a} := by
    cases a with
    | player p => exact beq_self_eq_true p
    | permanent id => exact beq_self_eq_true id
    | card id => exact beq_self_eq_true id

private local instance instLawfulHashableTargetOC : LawfulHashable Target where
  hash_eq a b h := by
    have heq : a = b := eq_of_beq h
    rw [heq]

private theorem int_ofNat_beq_zero_oc (n : Nat) :
    ((Int.ofNat n == Int.ofNat 0) = (n == 0)) := by
  cases n <;> rfl

private theorem int_ofNat_beq_one_oc (n : Nat) :
    ((Int.ofNat n == Int.ofNat 1) = (n == 1)) := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

private theorem int_ofNat_ge_one_oc (n : Nat) :
    (decide (Int.ofNat n ≥ Int.ofNat 1) = (n != 0)) := by
  cases n with
  | zero => rfl
  | succ k =>
    have h : Int.ofNat 1 ≤ Int.ofNat (k + 1) := Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le k))
    change decide (Int.ofNat 1 ≤ Int.ofNat (k + 1)) = true
    exact decide_eq_true h

private theorem int_ofNat_ge_two_oc (n : Nat) :
    (decide (Int.ofNat n ≥ Int.ofNat 2) = decide (n ≥ 2)) := by
  cases n with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      have h1 : Int.ofNat 2 ≤ Int.ofNat (m + 1 + 1) :=
        Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)))
      have h2 : 2 ≤ m + 1 + 1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
      change decide (Int.ofNat 2 ≤ Int.ofNat (m + 1 + 1)) = decide (2 ≤ m + 1 + 1)
      rw [decide_eq_true h1, decide_eq_true h2]

private theorem forIn_array_toArray_id_oc {α β : Type} (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) xs.toArray init f = ForIn.forIn (m := Id) xs init f := by
  rw [← Array.forIn_toList]

private theorem forIn_list_nil_id_oc {α β : Type} (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) ([] : List α) init f = pure init := rfl

private theorem forIn_list_cons_id_oc {α β : Type} (x : α) (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) (x :: xs) init f =
      match (f x init).run with
      | .done b => pure b
      | .yield b => ForIn.forIn (m := Id) xs b f := by
  change forIn (x :: xs) init f = _
  rw [List.forIn_cons]
  rfl

private theorem forIn'_range_one_id_oc {β : Type} (n : Nat) (hn : n = 1) (init : β)
    (f : (i : Nat) → i ∈ [0:n] → β → Id (ForInStep β)) :
    ForIn'.forIn' (m := Id) [0:n] init f =
      match (f 0 (by subst hn; exact ⟨Nat.le_refl 0, Nat.zero_lt_one, by decide⟩) init).run with
      | .done b => pure b
      | .yield b => pure b := by
  subst hn
  change forIn' [0:1] init f = _
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.range'_succ, List.range'_zero, List.forIn'_cons, List.forIn'_nil, Bind.bind, Pure.pure]
  cases f 0 ⟨Nat.le_refl 0, Nat.zero_lt_one, by decide⟩ init <;> rfl

private theorem forIn_range_one_id_oc {β : Type} (init : β)
    (f : Nat → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) [0:1] init f =
      match (f 0 init).run with
      | .done b => pure b
      | .yield b => pure b := by
  change forIn [0:1] init f = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure]
  cases f 0 init <;> rfl

private theorem array_any_false_of_forall_oc {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) :
    xs.any p = false := by
  rw [Array.any_eq_false]
  intro i hi
  rw [h xs[i] (Array.getElem_mem hi)]
  decide

private theorem array_filter_singleton_01_oc {α : Type} (x : α) (p : α → Bool) :
    Array.filter p #[x] 0 1 = if p x then #[x] else #[] := by
  change #[x].filter p = if p x then #[x] else #[]
  rw [← Array.toList_inj, Array.toList_filter]
  cases h : p x <;> simp [h]

private theorem array_any_singleton_false_oc {α : Type} (x : α) (p : α → Bool) (hp : p x = false) :
    #[x].any p 0 1 = false := by
  change #[x].any p = false
  rw [← Array.any_toList]; simp [hp]

private theorem array_find?_singleton_true_oc {α : Type} (x : α) (p : α → Bool) (hp : p x = true) :
    #[x].find? p = some x := by
  unfold Array.find?
  simp [List.forIn_toArray, hp]

/-! ### 1. Core `ColorSet` Classification Algebra & Exclusive Tripartition (CR 105.2a–c) -/

namespace ColorSet

/-- CR 105.2a / 105.2c: No colorless object is monocolored. -/
theorem isColorless_not_monocolored (s : ColorSet) (h : s.isColorless = true) :
    s.isMonocolored = false := by
  have h0 : s.count = 0 := (isColorless_iff_count_zero s).mp h
  simp [isMonocolored, h0]

/-- CR 105.2b / 105.2c: No colorless object is multicolored. -/
theorem isColorless_not_multicolored (s : ColorSet) (h : s.isColorless = true) :
    s.isMulticolored = false := by
  have h0 : s.count = 0 := (isColorless_iff_count_zero s).mp h
  simp [isMulticolored, h0]

/-- CR 105.2a / 105.2b: No monocolored object is multicolored. -/
theorem isMonocolored_not_multicolored (s : ColorSet) (h : s.isMonocolored = true) :
    s.isMulticolored = false := by
  have h1 : s.count = 1 := (isMonocolored_iff s).mp h
  simp [isMulticolored, h1]

/-- CR 105.2 / 105.2a–c: Colorless, monocolored, and multicolored are pairwise
mutually exclusive classifications on `ColorSet`. -/
theorem colorless_mono_multi_exclusive (s : ColorSet) :
    ¬(s.isColorless = true ∧ s.isMonocolored = true) ∧
    ¬(s.isColorless = true ∧ s.isMulticolored = true) ∧
    ¬(s.isMonocolored = true ∧ s.isMulticolored = true) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hc, hm⟩; rw [isColorless_not_monocolored s hc] at hm; cases hm
  · rintro ⟨hc, hm⟩; rw [isColorless_not_multicolored s hc] at hm; cases hm
  · rintro ⟨h1, h2⟩; rw [isMonocolored_not_multicolored s h1] at h2; cases h2

/-- CR 105.2: An object is colored (`!isColorless`) if and only if it is
monocolored or multicolored. -/
theorem not_isColorless_iff_mono_or_multi (s : ColorSet) :
    s.isColorless = false ↔ s.isMonocolored = true ∨ s.isMulticolored = true := by
  constructor
  · intro hnc
    rcases partition_colorless_mono_multi s with ⟨hc, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
    · rw [hc] at hnc; cases hnc
    · exact Or.inl h1
    · exact Or.inr h2
  · intro h
    cases hc : s.isColorless with
    | false => rfl
    | true =>
      rcases h with h1 | h2
      · rw [isColorless_not_monocolored s hc] at h1; cases h1
      · rw [isColorless_not_multicolored s hc] at h2; cases h2

/-- CR 105.2 / 105.2c: An object is colored (`!isColorless`) if and only if it
has at least one of the five colors. -/
theorem not_isColorless_iff_exists_color (s : ColorSet) :
    s.isColorless = false ↔ ∃ c : Color, s.contains c = true := by
  constructor
  · intro hnc
    cases s with | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g
    all_goals first
      | (exact ⟨.white, rfl⟩)
      | (exact ⟨.blue, rfl⟩)
      | (exact ⟨.black, rfl⟩)
      | (exact ⟨.red, rfl⟩)
      | (exact ⟨.green, rfl⟩)
      | (simp [isColorless, count] at hnc)
  · rintro ⟨c, hc⟩
    cases hcl : s.isColorless with
    | false => rfl
    | true =>
      have hf := (isColorless_iff_forall_not_contains s).mp hcl c
      rw [hf] at hc; cases hc

/-- CR 105.2c: A `ColorSet` is colorless if and only if its color list is empty. -/
theorem isColorless_iff_toList_nil (s : ColorSet) :
    s.isColorless = true ↔ s.toList = [] := by
  cases s with | mk w u b r g =>
  cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

/-- CR 105.2a: A `ColorSet` is monocolored if and only if it equals
`ColorSet.singleton c` for some color `c`. -/
theorem isMonocolored_iff_exists_singleton (s : ColorSet) :
    s.isMonocolored = true ↔ ∃ c : Color, s = ColorSet.singleton c := by
  constructor
  · intro h
    cases s with | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g
    all_goals first
      | (exact ⟨.white, rfl⟩)
      | (exact ⟨.blue, rfl⟩)
      | (exact ⟨.black, rfl⟩)
      | (exact ⟨.red, rfl⟩)
      | (exact ⟨.green, rfl⟩)
      | (simp [isMonocolored, count] at h)
  · rintro ⟨c, rfl⟩
    exact singleton_monocolored c

/-- CR 105.2a: A `ColorSet` is monocolored if and only if `toList` has length `1`. -/
theorem isMonocolored_iff_toList_length_one (s : ColorSet) :
    s.isMonocolored = true ↔ s.toList.length = 1 := by
  cases s with | mk w u b r g =>
  cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

/-- CR 105.2b: A `ColorSet` is multicolored if and only if it contains two
distinct colors among the five colors. -/
theorem isMulticolored_iff_exists_two_distinct (s : ColorSet) :
    s.isMulticolored = true ↔
      ∃ c1 c2 : Color, c1 ≠ c2 ∧ s.contains c1 = true ∧ s.contains c2 = true := by
  constructor
  · intro h
    cases s with | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g
    all_goals first
      | (exact ⟨.white, .blue, by decide, rfl, rfl⟩)
      | (exact ⟨.white, .black, by decide, rfl, rfl⟩)
      | (exact ⟨.white, .red, by decide, rfl, rfl⟩)
      | (exact ⟨.white, .green, by decide, rfl, rfl⟩)
      | (exact ⟨.blue, .black, by decide, rfl, rfl⟩)
      | (exact ⟨.blue, .red, by decide, rfl, rfl⟩)
      | (exact ⟨.blue, .green, by decide, rfl, rfl⟩)
      | (exact ⟨.black, .red, by decide, rfl, rfl⟩)
      | (exact ⟨.black, .green, by decide, rfl, rfl⟩)
      | (exact ⟨.red, .green, by decide, rfl, rfl⟩)
      | (simp [isMulticolored, count] at h)
  · rintro ⟨c1, c2, hne, h1, h2⟩
    cases s with | mk w u b r g =>
    cases c1 <;> cases c2 <;> first
      | (exact False.elim (hne rfl))
      | (cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
         simp [contains, isMulticolored, count] at h1 h2 ⊢)

/-- CR 105.2b: A `ColorSet` is multicolored if and only if `toList` has length
at least `2`. -/
theorem isMulticolored_iff_toList_length_ge_two (s : ColorSet) :
    s.isMulticolored = true ↔ 2 ≤ s.toList.length := by
  cases s with | mk w u b r g =>
  cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

/-- Complete enumeration of all `2^5 = 32` color combinations in `ColorSet`
(CR 105.1 / 105.2). -/
def all32 : List ColorSet :=
  [false, true].flatMap fun w =>
  [false, true].flatMap fun u =>
  [false, true].flatMap fun b =>
  [false, true].flatMap fun r =>
  [false, true].map fun g =>
    { white := w, blue := u, black := b, red := r, green := g }

/-- CR 105.2: There are exactly `32` possible `ColorSet` combinations of the
five colors. -/
theorem all32_length : all32.length = 32 := rfl

/-- CR 105.2: Every `ColorSet` appears in `all32`. -/
theorem all32_complete (s : ColorSet) : s ∈ all32 := by
  cases s with | mk w u b r g =>
  cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

/-- CR 105.2: `all32` contains no duplicates. -/
theorem all32_nodup : all32.Nodup := by decide

/-- CR 105.2a–c: Across all 32 color combinations, exactly `1` is colorless,
`5` are monocolored, and `26` are multicolored (`1 + 5 + 26 = 32`). -/
theorem all32_classification_counts :
    (all32.filter isColorless).length = 1 ∧
    (all32.filter isMonocolored).length = 5 ∧
    (all32.filter isMulticolored).length = 26 := by
  decide

/-- CR 105.2c: An object shares a color with itself if and only if it is NOT
colorless (colorless is not a color, so a colorless object does not even share
a color with itself). -/
theorem sharesColor_self_iff_not_colorless (s : ColorSet) :
    s.sharesColor s = !s.isColorless := by
  cases s with | mk w u b r g =>
  cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

/-- CR 105.2c: Two colorless objects (`ColorSet.empty`) never share a color. -/
theorem sharesColor_empty_self_false :
    ColorSet.empty.sharesColor ColorSet.empty = false := rfl

/-- CR 105.2a: Two monocolored singletons share a color iff they are the same color. -/
theorem sharesColor_singleton_iff (c1 c2 : Color) :
    (ColorSet.singleton c1).sharesColor (ColorSet.singleton c2) = (c1 == c2) := by
  cases c1 <;> cases c2 <;> rfl

/-- CR 105.2a: Two monocolored `ColorSet`s share a color if and only if they
are equal. -/
theorem sharesColor_monocolored_iff_eq {a b : ColorSet}
    (ha : a.isMonocolored = true) (hb : b.isMonocolored = true) :
    a.sharesColor b = true ↔ a = b := by
  obtain ⟨c1, rfl⟩ := (isMonocolored_iff_exists_singleton a).mp ha
  obtain ⟨c2, rfl⟩ := (isMonocolored_iff_exists_singleton b).mp hb
  rw [sharesColor_singleton_iff]
  cases c1 <;> cases c2 <;> decide

private theorem union_contains_iff_oc (a b : ColorSet) (c : Color) :
    (a.union b).contains c = (a.contains c || b.contains c) := by
  cases c <;> rfl

/-- CR 105.2: `sharesColor` distributes over `ColorSet.union`. -/
theorem sharesColor_union_left (a b c : ColorSet) :
    (a.union b).sharesColor c = (a.sharesColor c || b.sharesColor c) := by
  apply Bool.eq_iff_iff.mpr
  rw [sharesColor_iff, Bool.or_eq_true, sharesColor_iff, sharesColor_iff]
  constructor
  · rintro ⟨col, hab, hc⟩
    rw [union_contains_iff_oc, Bool.or_eq_true] at hab
    rcases hab with ha | hb
    · exact Or.inl ⟨col, ha, hc⟩
    · exact Or.inr ⟨col, hb, hc⟩
  · rintro (⟨col, ha, hc⟩ | ⟨col, hb, hc⟩)
    · exact ⟨col, by rw [union_contains_iff_oc, ha]; rfl, hc⟩
    · exact ⟨col, by rw [union_contains_iff_oc, hb, Bool.or_true], hc⟩

/-- CR 105.2c: The union of two `ColorSet`s is colorless iff both are colorless. -/
theorem union_isColorless_iff (a b : ColorSet) :
    (a.union b).isColorless = (a.isColorless && b.isColorless) := by
  apply Bool.eq_iff_iff.mpr
  rw [isColorless_iff_forall_not_contains, Bool.and_eq_true,
      isColorless_iff_forall_not_contains, isColorless_iff_forall_not_contains]
  constructor
  · intro hall
    refine ⟨fun c => ?_, fun c => ?_⟩
    · have h := hall c; rw [union_contains_iff_oc, Bool.or_eq_false_iff] at h; exact h.1
    · have h := hall c; rw [union_contains_iff_oc, Bool.or_eq_false_iff] at h; exact h.2
  · rintro ⟨ha, hb⟩ c
    rw [union_contains_iff_oc, ha c, hb c]; rfl

/-- CR 105.2b: The union of two distinct singleton colors is multicolored. -/
theorem union_isMulticolored_of_distinct_singletons {c1 c2 : Color} (hne : c1 ≠ c2) :
    ((ColorSet.singleton c1).union (ColorSet.singleton c2)).isMulticolored = true := by
  cases c1 <;> cases c2 <;> first | exact False.elim (hne rfl) | decide

/-- CR 105.2c: Removing all of an object's colors yields a colorless `ColorSet`. -/
theorem diff_self_isColorless (s : ColorSet) : (s.diff s).isColorless = true := by
  cases s with | mk w u b r g =>
  cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

/-- CR 105.2: Inserting any of the five colors produces a non-colorless set. -/
theorem insert_not_isColorless (s : ColorSet) (c : Color) :
    (s.insert c).isColorless = false := by
  refine (not_isColorless_iff_exists_color (s.insert c)).mpr ⟨c, ?_⟩
  rw [insert_contains_iff, beq_self_eq_true, Bool.or_true]

/-- CR 105.2b: Inserting a color distinct from an existing color yields a
multicolored `ColorSet`. -/
theorem insert_isMulticolored_of_ne {s : ColorSet} {c1 c2 : Color}
    (hc1 : s.contains c1 = true) (hne : c1 ≠ c2) :
    (s.insert c2).isMulticolored = true := by
  refine (isMulticolored_iff_exists_two_distinct (s.insert c2)).mpr ?_
  exact ⟨c1, c2, hne,
    by rw [insert_contains_iff, hc1]; rfl,
    by rw [insert_contains_iff, beq_self_eq_true, Bool.or_true]⟩

/-- CR 105.2c: `ToString ColorSet` formats colorless as `"colorless"`. -/
theorem toString_colorless : toString ColorSet.empty = "colorless" := rfl

/-- CR 105.2a: `ToString ColorSet` formats each monocolored singleton as its
canonical WUBRG letter. -/
theorem toString_singleton (c : Color) :
    toString (ColorSet.singleton c) = c.letter := by
  cases c <;> rfl

/-- Helper: `ColorSet.ofList` contains `c` iff `c ∈ cs`. -/
private theorem ofList_contains_iff_oc (cs : List Color) (c : Color) :
    (ColorSet.ofList cs).contains c = true ↔ c ∈ cs := by
  suffices ∀ (acc : ColorSet) (l : List Color),
      (l.foldl ColorSet.insert acc).contains c = true ↔ acc.contains c = true ∨ c ∈ l by
    simpa [ColorSet.ofList, ColorSet.empty_contains_false] using this ColorSet.empty cs
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (acc.insert x), insert_contains_iff, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ((h | rfl) | hxs)
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hxs)
    · rintro (h | rfl | hxs)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hxs

private theorem insert_count_le_succ_oc (s : ColorSet) (c : Color) :
    (s.insert c).count ≤ s.count + 1 := by
  cases s with | mk w u b r g =>
  cases c <;> cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

private theorem foldl_insert_count_le_oc (acc : ColorSet) (l : List Color) :
    (l.foldl ColorSet.insert acc).count ≤ acc.count + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (acc.insert x)
    have h2 := insert_count_le_succ_oc acc x
    omega

private theorem toList_length_eq_count_oc (s : ColorSet) :
    s.toList.length = s.count := by
  cases s with | mk w u b r g =>
  cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

/-- CR 105.2c / 612.2 / 613.1c: Layer-3 text changes preserve colorlessness in
both directions (a colorless set stays colorless, and a colored set never becomes
colorless). -/
theorem applyTextChanges_isColorless_iff (tcs : Array TextChange) (s : ColorSet) :
    (HasTextChange.applyTextChanges tcs s).isColorless = s.isColorless := by
  cases hc : s.isColorless with
  | true =>
    rw [applyTextChanges_isColorless_preserves tcs hc]
    exact hc
  | false =>
    change (if tcs.isEmpty || s.isColorless then s
            else ColorSet.ofList (s.toList.map (HasTextChange.applyTextChanges tcs))).isColorless = false
    rw [hc, Bool.or_false]
    split
    · exact hc
    · obtain ⟨c, hsc⟩ := (not_isColorless_iff_exists_color s).mp hc
      have hmem : c ∈ s.toList := (mem_toList_iff s c).mpr hsc
      have hmem' : HasTextChange.applyTextChanges tcs c ∈
          s.toList.map (HasTextChange.applyTextChanges tcs) :=
        List.mem_map.mpr ⟨c, hmem, rfl⟩
      have hcont : (ColorSet.ofList (s.toList.map (HasTextChange.applyTextChanges tcs))).contains
          (HasTextChange.applyTextChanges tcs c) = true :=
        (ofList_contains_iff_oc _ _).mpr hmem'
      exact (not_isColorless_iff_exists_color _).mpr ⟨_, hcont⟩

/-- CR 105.2a / 612.2 / 613.1c: Any Layer-3 text change maps a monocolored
`ColorSet` to a monocolored `ColorSet`. -/
theorem applyTextChanges_preserves_monocolored (tcs : Array TextChange) (s : ColorSet)
    (hm : s.isMonocolored = true) :
    (HasTextChange.applyTextChanges tcs s).isMonocolored = true := by
  obtain ⟨c, rfl⟩ := (isMonocolored_iff_exists_singleton s).mp hm
  change (if tcs.isEmpty || (ColorSet.singleton c).isColorless then ColorSet.singleton c
          else ColorSet.ofList ((ColorSet.singleton c).toList.map (HasTextChange.applyTextChanges tcs))).isMonocolored = true
  rw [singleton_isColorless_false, Bool.or_false]
  split
  · exact singleton_monocolored c
  · have htl : (ColorSet.singleton c).toList = [c] := by cases c <;> rfl
    rw [htl]
    simp only [List.map_cons, List.map_nil, ColorSet.ofList, List.foldl_cons, List.foldl_nil]
    have hse : ColorSet.empty.insert (HasTextChange.applyTextChanges tcs c) =
        ColorSet.singleton (HasTextChange.applyTextChanges tcs c) := by
      cases HasTextChange.applyTextChanges tcs c <;> rfl
    rw [hse]
    exact singleton_monocolored _

/-- CR 105.2 / 612.2 / 613.1c: Layer-3 text changes never increase an object's
color count. -/
theorem applyTextChanges_count_le (tcs : Array TextChange) (s : ColorSet) :
    (HasTextChange.applyTextChanges tcs s).count ≤ s.count := by
  change (if tcs.isEmpty || s.isColorless then s
          else ColorSet.ofList (s.toList.map (HasTextChange.applyTextChanges tcs))).count ≤ s.count
  split
  · exact Nat.le_refl _
  · unfold ColorSet.ofList
    have h1 := foldl_insert_count_le_oc ColorSet.empty
      (s.toList.map (HasTextChange.applyTextChanges tcs))
    rw [empty_count, Nat.zero_add, List.length_map, toList_length_eq_count_oc] at h1
    exact h1

/-- CR 105.2a–b / 612.2 / 613.1c: Replacing one color word in a two-color
multicolored object with the other collapses it to a monocolored object. -/
theorem applyTextChanges_multicolored_collapse_to_monocolored {c1 c2 : Color} (hne : c1 ≠ c2) :
    let pair := (ColorSet.singleton c1).union (ColorSet.singleton c2)
    pair.isMulticolored = true ∧
    HasTextChange.applyTextChanges #[TextChange.replaceColorWord c1 c2] pair = ColorSet.singleton c2 ∧
    (HasTextChange.applyTextChanges #[TextChange.replaceColorWord c1 c2] pair).isMonocolored = true := by
  cases c1 <;> cases c2 <;> first | exact False.elim (hne rfl) | decide

end ColorSet

namespace ColorSetMod

/-- CR 105.2c / 613.1e: Setting an object's colors to `ColorSet.empty` makes it
colorless regardless of its prior colors. -/
theorem apply_set_empty_isColorless (cur rem : ColorSet) :
    (ColorSetMod.apply { mode := .set, colors := ColorSet.empty, removeColors := rem } cur).isColorless = true := by
  unfold ColorSetMod.apply
  dsimp only
  clear cur
  cases rem with | mk wr ur br rr gr =>
  cases wr <;> cases ur <;> cases br <;> cases rr <;> cases gr <;> decide

/-- CR 105.2a / 613.1e: Setting an object's colors to a singleton color (with no
removed colors) makes it monocolored regardless of its prior colors. -/
theorem apply_set_singleton_isMonocolored (c : Color) (cur : ColorSet) :
    (ColorSetMod.apply { mode := .set, colors := ColorSet.singleton c, removeColors := ColorSet.empty } cur).isMonocolored = true := by
  unfold ColorSetMod.apply
  dsimp only
  clear cur
  cases c <;> decide

/-- CR 105.2b / 613.1e: Setting an object's colors to a multicolored set (with
no removed colors) makes it multicolored regardless of its prior colors. -/
theorem apply_set_multicolored {cols : ColorSet} (h : cols.isMulticolored = true) (cur : ColorSet) :
    (ColorSetMod.apply { mode := .set, colors := cols, removeColors := ColorSet.empty } cur).isMulticolored = true := by
  have hdiff : ColorSet.diff cols ColorSet.empty = cols := by
    cases cols with | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl
  unfold ColorSetMod.apply
  simpa [hdiff] using h

/-- CR 105.2a,c / 613.1e: Adding one color to a colorless object makes it monocolored. -/
theorem apply_add_singleton_on_empty_isMonocolored (c : Color) :
    (ColorSetMod.apply { mode := .add, colors := ColorSet.singleton c, removeColors := ColorSet.empty } ColorSet.empty).isMonocolored = true := by
  unfold ColorSetMod.apply
  cases c <;> decide

/-- CR 105.2b / 613.1e: Adding a distinct color to a colored object makes it multicolored. -/
theorem apply_add_distinct_isMulticolored {cur : ColorSet} {c1 c2 : Color}
    (hc1 : cur.contains c1 = true) (hne : c1 ≠ c2) :
    (ColorSetMod.apply { mode := .add, colors := ColorSet.singleton c2, removeColors := ColorSet.empty } cur).isMulticolored = true := by
  unfold ColorSetMod.apply
  have hdiff : ∀ s : ColorSet, ColorSet.diff s ColorSet.empty = s := by
    intro s; cases s with | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl
  rw [hdiff]
  refine (ColorSet.isMulticolored_iff_exists_two_distinct _).mpr ?_
  have hmem1 : (cur.union (ColorSet.singleton c2)).contains c1 = true := by
    cases c1 <;> simp [ColorSet.union, ColorSet.contains] at hc1 ⊢ <;> simp [hc1]
  have hmem2 : (cur.union (ColorSet.singleton c2)).contains c2 = true := by
    cases c2 <;> simp [ColorSet.union, ColorSet.singleton, ColorSet.contains]
  exact ⟨c1, c2, hne, hmem1, hmem2⟩

private theorem diff_allColors_isColorless_oc (s : ColorSet) :
    (s.diff (ColorSet.ofList Color.all)).isColorless = true := by
  cases s with | mk w u b r g =>
  cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

/-- CR 105.2c / 613.1e: Removing all five colors yields a colorless object. -/
theorem apply_remove_all_isColorless (mode : SetOrAdd) (cols cur : ColorSet) :
    (ColorSetMod.apply { mode := mode, colors := cols, removeColors := ColorSet.ofList Color.all } cur).isColorless = true := by
  unfold ColorSetMod.apply
  exact diff_allColors_isColorless_oc _

end ColorSetMod

/-! ### 2. Printed Mana Costs, `CardDef.colors`, Labels & AST Invariance (CR 105.2a–c) -/

namespace ManaSymbol

/-- CR 105.2c / 202.2: Non-colored mana symbols (`{N}`, `{C}`, `{C/P}`, `{S}`,
`{D}`, `{L}`, `{X}`) contribute no color (colorless). -/
theorem colorContribution_noncolored_isColorless (n : Nat) :
    (ManaSymbol.generic n).colorContribution.isColorless = true ∧
    ManaSymbol.colorless.colorContribution.isColorless = true ∧
    ManaSymbol.phyrexianColorless.colorContribution.isColorless = true ∧
    ManaSymbol.snow.colorContribution.isColorless = true ∧
    ManaSymbol.landDrop.colorContribution.isColorless = true ∧
    ManaSymbol.legendary.colorContribution.isColorless = true ∧
    ManaSymbol.x.colorContribution.isColorless = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 105.2a / 202.2: Single-color symbols (`{c}`, `{C/c}`, `{2/c}`, `{c/P}`)
each contribute a monocolored `ColorSet`. -/
theorem colorContribution_single_colored_isMonocolored (c : Color) :
    (ManaSymbol.colored c).colorContribution.isMonocolored = true ∧
    (ManaSymbol.colorlessHybrid c).colorContribution.isMonocolored = true ∧
    (ManaSymbol.twobrid c).colorContribution.isMonocolored = true ∧
    (ManaSymbol.phyrexian c).colorContribution.isMonocolored = true := by
  cases c <;> decide

/-- CR 105.2b / 202.2: A two-color hybrid symbol `{a/b}` contributes a
multicolored `ColorSet` if and only if `a ≠ b`. -/
theorem colorContribution_hybrid_isMulticolored_iff (a b : Color) :
    (ManaSymbol.hybrid a b).colorContribution.isMulticolored = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- CR 105.2a / 202.2: A degenerate same-color hybrid `{c/c}` is monocolored. -/
theorem colorContribution_hybrid_same_isMonocolored (c : Color) :
    (ManaSymbol.hybrid c c).colorContribution.isMonocolored = true := by
  cases c <;> decide

end ManaSymbol

namespace ManaCost

/-- CR 105.2c / 202.2: No mana cost (`ManaCost.empty`) is colorless. -/
theorem colors_empty_isColorless : ManaCost.empty.colors.isColorless = true := rfl

/-- CR 105.2c / 202.2: Zero mana cost (`{0}`) is colorless. -/
theorem colors_zero_isColorless : ManaCost.zero.colors.isColorless = true := rfl

/-- CR 105.2c / 202.2: Any pure generic mana cost `{n}` is colorless. -/
theorem colors_ofGeneric_isColorless (n : Nat) :
    (ManaCost.ofGeneric n).colors.isColorless = true := by
  unfold ManaCost.ofGeneric
  split <;> rfl

/-- CR 105.2c / 202.2: A pure `{C}` mana cost is colorless. -/
theorem colors_colorless_sym_isColorless :
    ({ symbols := #[ManaSymbol.colorless] } : ManaCost).colors.isColorless = true := rfl

/-- CR 105.2a / 202.2: A single colored symbol cost `{c}` is monocolored. -/
theorem colors_ofColor_isMonocolored (c : Color) :
    (ManaCost.ofColor c).colors.isMonocolored = true := by
  cases c <;> decide

/-- CR 105.2a / 202.2: `{n}{c}` (generic plus a single colored symbol) is monocolored. -/
theorem colors_ofGenericAndColor_isMonocolored (n : Nat) (c : Color) :
    (ManaCost.ofGenericAndColor n c).colors.isMonocolored = true := by
  unfold ManaCost.ofGenericAndColor
  split
  · exact colors_ofColor_isMonocolored c
  · unfold ManaCost.colors
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil, ManaSymbol.colorContribution]
    cases c <;> rfl

/-- CR 105.2b / 202.2: A single hybrid cost `{a/b}` is multicolored iff `a ≠ b`. -/
theorem colors_ofHybrid_isMulticolored_iff (a b : Color) :
    (ManaCost.ofHybrid a b).colors.isMulticolored = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- CR 105.2b / 202.2: A two-colored-symbol cost `{c1}{c2}` is multicolored
if and only if `c1 ≠ c2`. -/
theorem colors_ofColors_two_isMulticolored_iff (c1 c2 : Color) :
    (ManaCost.ofColors [c1, c2]).colors.isMulticolored = true ↔ c1 ≠ c2 := by
  unfold ManaCost.ofColors ManaCost.colors
  rw [← Array.foldl_toList, Array.toList_map]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    ManaSymbol.colorContribution]
  cases c1 <;> cases c2 <;> decide

/-- CR 105.2b / 202.2: The five-color cost `{W}{U}{B}{R}{G}` is multicolored. -/
theorem colors_ofColors_all_isMulticolored :
    (ManaCost.ofColors Color.all).colors.isMulticolored = true := by
  rw [ManaCost.colors_ofColors_all]
  decide

end ManaCost

namespace CardDef

/-- CR 105.2c / 202.2: A standard single-faced card with a colorless mana cost
and no color indicator (e.g., lands and colorless artifacts) is colorless. -/
theorem colors_noCost_noIndicator_isColorless (c : CardDef)
    (hlki : c.lkiColors? = none) (hcopy : c.copyColors? = none)
    (hcost : c.manaCost.colors.isColorless = true) (hind : c.colorIndicator = none)
    (hsplit : c.splitFaces = #[]) :
    c.colors.isColorless = true := by
  unfold CardDef.colors
  rw [hlki, hcopy, hind, hsplit]
  simp only [Array.foldl_empty]
  split
  · rfl
  · exact hcost

/-- CR 105.2a / 202.2: A standard non-Devoid single-faced card with a
monocolored mana cost and no color indicator is monocolored. -/
theorem colors_singleColor_isMonocolored (c : CardDef)
    (hlki : c.lkiColors? = none) (hcopy : c.copyColors? = none)
    (hnoDev : KeywordAbility.hasDevoid c.keywords = false)
    (hcost : c.manaCost.colors.isMonocolored = true) (hind : c.colorIndicator = none)
    (hsplit : c.splitFaces = #[]) :
    c.colors.isMonocolored = true := by
  unfold CardDef.colors
  rw [hlki, hcopy, hnoDev, hind, hsplit]
  simpa using hcost

/-- CR 105.2b / 202.2: A standard non-Devoid single-faced card with a
multicolored mana cost is multicolored. -/
theorem colors_twoDistinctColors_isMulticolored (c : CardDef)
    (hlki : c.lkiColors? = none) (hcopy : c.copyColors? = none)
    (hnoDev : KeywordAbility.hasDevoid c.keywords = false)
    (hcost : c.manaCost.colors.isMulticolored = true) (hind : c.colorIndicator = none)
    (hsplit : c.splitFaces = #[]) :
    c.colors.isMulticolored = true := by
  unfold CardDef.colors
  rw [hlki, hcopy, hnoDev, hind, hsplit]
  simpa using hcost

/-- CR 105.2b / 202.2e / 204.2: A non-Devoid single-faced card whose mana cost
is color `c1` and whose color indicator is a distinct color `c2 ≠ c1` is
multicolored. -/
theorem colors_manaPlusDistinctIndicator_isMulticolored (c : CardDef) {c1 c2 : Color}
    (hlki : c.lkiColors? = none) (hcopy : c.copyColors? = none)
    (hnoDev : KeywordAbility.hasDevoid c.keywords = false)
    (hcost : c.manaCost.colors = ColorSet.singleton c1)
    (hind : c.colorIndicator = some (ColorSet.singleton c2))
    (hne : c1 ≠ c2)
    (hsplit : c.splitFaces = #[]) :
    c.colors.isMulticolored = true := by
  unfold CardDef.colors
  rw [hlki, hcopy, hnoDev, hcost, hind, hsplit]
  simpa using ColorSet.union_isMulticolored_of_distinct_singletons hne

/-- CR 105.2c / 702.114a: A single-faced card with Devoid (and no frozen LKI
override) is always colorless regardless of its mana cost or color indicator. -/
theorem colors_devoid_always_isColorless (c : CardDef)
    (hlki : c.lkiColors? = none)
    (hdev : KeywordAbility.hasDevoid c.keywords = true)
    (hsplit : c.splitFaces = #[]) :
    c.colors.isColorless = true := by
  unfold CardDef.colors
  rw [hlki]
  cases c.copyColors? with
  | some cs => simp [hdev, ColorSet.empty_isColorless]
  | none => simp [hdev, hsplit, ColorSet.empty_isColorless]

end CardDef

namespace ManaObjectPred

theorem label_isColorless : ManaObjectPred.isColorless.label = "colorless" := rfl
theorem label_isMulticolored : ManaObjectPred.isMulticolored.label = "multicolored" := rfl
theorem label_isMonocoloredOfColor (c : Color) :
    (ManaObjectPred.isMonocoloredOfColor c).label = s!"monocolored {c.englishName}" := rfl

end ManaObjectPred

namespace ExprTransform

/-- CR 105.2: Default `ExprTransform` preserves every `ObjectPred.colorCount` predicate. -/
theorem id_mapObjectPred_colorCount (op : CmpOp) (n : Nat) :
    ({} : ExprTransform).mapObjectPred (ObjectPred.colorCount op n) =
      ObjectPred.colorCount op n := by
  rw [ExprTransform.mapObjectPred.eq_def]
  rfl

/-- CR 105.2: Default `ExprTransform` preserves `ValueExpr.colorCountAmong` on
identity-preserved object expressions. -/
theorem id_mapValueExpr_colorCountAmong (objs : ObjectExpr)
    (h : ({} : ExprTransform).mapObjectExpr objs = objs) :
    ({} : ExprTransform).mapValueExpr (.colorCountAmong objs) = .colorCountAmong objs := by
  rw [ExprTransform.mapValueExpr]
  change ValueExpr.colorCountAmong (({} : ExprTransform).mapObjectExpr objs) = _
  rw [h]

end ExprTransform

/-! ### 3. Runtime Layer-5 Color Evaluation, Face-Down Masking & Snapshot Consistency -/

namespace Game

/-- CR 105.2 / 105.2a–c: In every game state `g`, every object `o`'s evaluated
Layer-5 colors (`g.colors o`) are exclusively colorless, monocolored, or
multicolored. -/
theorem colors_tripartition (g : Game) (o : GameObject) :
    ((g.colors o).isColorless = true ∧ (g.colors o).isMonocolored = false ∧ (g.colors o).isMulticolored = false) ∨
    ((g.colors o).isColorless = false ∧ (g.colors o).isMonocolored = true ∧ (g.colors o).isMulticolored = false) ∨
    ((g.colors o).isColorless = false ∧ (g.colors o).isMonocolored = false ∧ (g.colors o).isMulticolored = true) :=
  ColorSet.partition_colorless_mono_multi (g.colors o)

/-- CR 105.2c / 708.2a: A face-down permanent or spell (`isFaceDownMasked o`)
has colorless Layer-5 base colors. -/
theorem baseColorsL5_faceDownMasked_isColorless (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    (g.baseColorsL5 o).isColorless = true := by
  unfold baseColorsL5
  simp [hlki, hfd, ColorSet.empty_isColorless]

/-- CR 105.2c / 406.3a: A face-down exiled card (`isFaceDownExiled o`) has
colorless Layer-5 base colors. -/
theorem baseColorsL5_faceDownExiled_isColorless (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownExiled o = true) :
    (g.baseColorsL5 o).isColorless = true := by
  unfold baseColorsL5
  simp [hlki, hfd, ColorSet.empty_isColorless]

private theorem cmdColorStatic_eq_false_oc (g : Game)
    (hnoCmdStatic : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities.isEmpty = true) :
    ((g.zoneObjects .command).any fun src =>
      !src.printed.staticAbilities.isEmpty &&
        isCommandActiveCard src (if g.layerSummary.hasCopy then g.baseCard src else src.printed) &&
        src.printed.staticAbilities.any staticHasColorMod) = false := by
  rw [Array.any_eq_false]
  intro i hi
  have hmem : (g.zoneObjects .command)[i] ∈ g.zoneObjects .command := Array.getElem_mem hi
  simp [hnoCmdStatic _ hmem]

/-- CR 105.2c / 708.2a / 406.3a: With no active or static Layer-5 color effects,
any face-down object (battlefield, stack, or exiled) evaluates to colorless
(`isColorless = true`, `isMonocolored = false`, `isMulticolored = false`). -/
theorem colors_faceDown_noL5_isColorless (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = true ∨ isFaceDownExiled o = true)
    (hnoActive : g.layerSummary.hasColor = false)
    (hnoBfStatic : ∀ src ∈ g.battlefield, src.status.faceDown = true ∨
      (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities.isEmpty = true)
    (hnoCmdStatic : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities.isEmpty = true) :
    (g.colors o).isColorless = true ∧
    (g.colors o).isMonocolored = false ∧
    (g.colors o).isMulticolored = false := by
  have hbase : g.baseColorsL5 o = ColorSet.empty := by
    unfold baseColorsL5
    rcases hfd with hm | he
    · simp [hlki, hm]
    · simp [hlki, he]
  have hcmdFalse := cmdColorStatic_eq_false_oc g hnoCmdStatic
  have hcol : g.colors o = ColorSet.empty := by
    unfold colors evalLayer5Aux evalLayer5Step
    dsimp only
    rw [hlki, hnoActive, hcmdFalse, array_any_false_of_forall_oc g.battlefield _ (fun src hsrc => by
      rcases hnoBfStatic src hsrc with h1 | h2
      · simp [h1]
      · simp [h2]), hbase]
    rfl
  rw [hcol]
  exact ⟨rfl, rfl, rfl⟩

/-- CR 105.2 / 613.1e: In a clean state with no copy effects, no color CDAs, and
no Layer-5 color effects, `g.colors o` equals `o.printed.colors` across every
zone (library, hand, battlefield, graveyard, stack, exile, command). -/
theorem colors_clean_eq_printed (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hnoMask : isFaceDownMasked o = false)
    (hnoExileMask : isFaceDownExiled o = false)
    (hbaseCard : g.baseCard o = o.printed)
    (hnoCda : ∀ ab ∈ o.printed.staticAbilities, ∀ cs, ab ≠ .characteristicDefining (.setColors cs))
    (hnoActive : g.layerSummary.hasColor = false)
    (hnoBfStatic : ∀ src ∈ g.battlefield, src.status.faceDown = true ∨
      (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities.isEmpty = true)
    (hnoCmdStatic : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities.isEmpty = true) :
    g.colors o = o.printed.colors := by
  have hbase : g.baseColorsL5 o = o.printed.colors := by
    unfold baseColorsL5
    dsimp only
    rw [hlki, hnoMask, hnoExileMask, hbaseCard]
    simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte]
    rw [array_any_false_of_forall_oc o.printed.staticAbilities _ (fun ab hab => by
      cases ab with
      | characteristicDefining cda =>
        cases cda with
        | setColors cs => exact absurd rfl (hnoCda _ hab cs)
        | _ => rfl
      | _ => rfl)]
    rfl
  have hcmdFalse := cmdColorStatic_eq_false_oc g hnoCmdStatic
  unfold colors evalLayer5Aux evalLayer5Step
  dsimp only
  rw [hlki, hnoActive, hcmdFalse, array_any_false_of_forall_oc g.battlefield _ (fun src hsrc => by
    rcases hnoBfStatic src hsrc with h1 | h2
    · simp [h1]
    · simp [h2]), hbase]
  rfl

/-- CR 105.2 / 202.2 / 604.3 / 613.1e / 613.3: When a face-up, non-stripped
object `o` carries a color-defining CDA `#[.characteristicDefining (.setColors cdaCols)]`
(with no active Layer-3 text changes and no active or static Layer-5 `.modifyColors`
effects), runtime `g.colors o` equals `cdaCols` across every zone (including the
battlefield), overriding any printed mana cost or color indicator. Complements
`Game.baseColorsL5_colorCda_overrides_colorIndicator` in
`Proofs/RulesColorIndicator.lean`. -/
theorem colors_colorCda_noL5_eq (g : Game) (o : GameObject) (cdaCols : ColorSet)
    (hlki : o.isLkiSnapshot = false)
    (hnoMask : isFaceDownMasked o = false)
    (hnoExileMask : isFaceDownExiled o = false)
    (hnoText : g.layerSummary.hasText = false)
    (hcda : (g.baseCard o).staticAbilities = #[.characteristicDefining (.setColors cdaCols)])
    (hnotStripped :
      (o.isOnBattlefield && (g.evalLayer4Full o).strippedRulesTextByBasicLandSet) = false)
    (hnoActive : g.layerSummary.hasColor = false)
    (hnoBfStatic : ∀ src ∈ g.battlefield, src.status.faceDown = true ∨
      (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities.any staticHasColorMod = false)
    (hnoCmdStatic : ∀ src ∈ g.zoneObjects .command,
      src.printed.staticAbilities.any staticHasColorMod = false) :
    g.colors o = cdaCols := by
  have htcs : g.evalLayer3 o = #[] := by
    unfold evalLayer3
    simp [hnoText]
  have hbase : g.baseColorsL5 o = cdaCols := by
    have hanyEq : ∀ (f : StaticAbility → Bool),
        f (.characteristicDefining (.setColors cdaCols)) = true →
        #[StaticAbility.characteristicDefining (.setColors cdaCols)].any f = true := by
      intro f hf
      rw [← Array.any_toList]
      simp [hf]
    unfold baseColorsL5
    dsimp only
    rw [hlki, hnoMask, hnoExileMask, hcda]
    simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte, hnotStripped, htcs]
    rw [hanyEq _ rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty]
    rfl
  have hcmdFalse :
      ((g.zoneObjects .command).any fun src =>
        !src.printed.staticAbilities.isEmpty &&
          isCommandActiveCard src (if g.layerSummary.hasCopy then g.baseCard src else src.printed) &&
          src.printed.staticAbilities.any staticHasColorMod) = false := by
    rw [Array.any_eq_false]
    intro i hi
    have hmem : (g.zoneObjects .command)[i] ∈ g.zoneObjects .command := Array.getElem_mem hi
    simp [hnoCmdStatic _ hmem]
  have hbfFalse :
      ∀ (p : GameObject → Bool),
        (∀ src ∈ g.battlefield, p src = false) →
        g.battlefield.any p = false := array_any_false_of_forall_oc g.battlefield
  unfold colors evalLayer5Aux evalLayer5Step
  dsimp only
  rw [hlki, hnoActive, hcmdFalse, hbfFalse _ (fun src hsrc => by
    rcases hnoBfStatic src hsrc with hfd | hnoMod
    · simp [hfd]
    · simp only [Bool.and_eq_false_iff, Bool.not_eq_false', Array.any_eq_false]
      right
      right
      intro i hi
      have hsm : staticHasColorMod (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities[i] = false :=
        Bool.eq_false_iff.mpr (Array.any_eq_false.mp hnoMod i hi)
      simp [hsm]), hbase]
  rfl

/-- CR 105.2 / 613.1e: A single active Layer-5 `.colors` continuous effect
targeting `o.id` (with no static Layer-5 color modifiers) applies
`ColorSetMod.apply` directly to `g.baseColorsL5 o` inside runtime `Game.colors`. -/
theorem colors_single_activeEffect_eq (g : Game) (o : GameObject)
    (eid : EffectId) (mode : SetOrAdd) (cols remCols : ColorSet) (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hhasCol : g.layerSummary.hasColor = true)
    (heffs : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.colors mode cols remCols) d)])
    (hdur : g.durationActive d = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) d = true)
    (hnoBfStatic : ∀ src ∈ g.battlefield, src.status.faceDown = true ∨
      (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities.isEmpty = true)
    (hnoCmdStatic : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities.isEmpty = true) :
    g.colors o =
      ColorSetMod.apply { mode := mode, colors := cols, removeColors := remCols } (g.baseColorsL5 o) := by
  have hcmdFalse := cmdColorStatic_eq_false_oc g hnoCmdStatic
  have hstep : g.colors o =
      evalLayer5Slow g (fun x => if x.isLkiSnapshot then x.printed.colors else g.evalLayer5Aux 0 x)
        o (g.baseColorsL5 o) g.layerSummary.hasCopy true false g.battlefield (g.zoneObjects .command) := by
    unfold colors evalLayer5Aux evalLayer5Step
    dsimp only
    rw [hlki, hhasCol, hcmdFalse, array_any_false_of_forall_oc g.battlefield _ (fun src hsrc => by
      rcases hnoBfStatic src hsrc with h1 | h2
      · simp [h1]
      · simp [h2])]
    rfl
  rw [hstep]
  have hsz1 : g.activeEffects.size = 1 := by rw [heffs]; rfl
  have hget0 : ∀ h0 : 0 < g.activeEffects.size, g.activeEffects[0]'h0 =
      (eid, .layered (.objects #[o.id]) (.colors mode cols remCols) d) := by
    intro h0; simp [heffs]
  have hcont : (#[o.id] : Array ObjectId).contains o.id = true := by
    simp [Array.contains, Array.any]
  unfold evalLayer5Slow
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [forIn'_range_one_id_oc g.activeEffects.size hsz1]
  simp only [hget0, hdur, hph, Bool.and_true, ↓reduceIte, Id.run, Pure.pure, Bind.bind,
    Array.push_empty, List.isEmpty_toArray, List.isEmpty_cons, List.size_toArray,
    List.length_singleton, Bool.false_eq_true]
  simp only [show (1 : Nat) < 2 by omega, ↓reduceIte, List.size_toArray, List.length_singleton]
  rw [forIn_range_one_id_oc]
  simp only [Id.run, Pure.pure, hcont]
  simp only [array_filter_singleton_01_oc, ↓reduceIte, List.size_toArray, List.length_singleton,
    Nat.zero_lt_one, ↓reduceDIte]
  rw [array_find?_singleton_true_oc _ _ (by
    rw [array_any_singleton_false_oc _ _ (by simp)]
    rfl)]
  simp only [Option.getD_some]

/-- CR 105.2c / 613.1e: A single active Layer-5 `.colors .set ColorSet.empty`
effect makes `g.colors o` colorless. -/
theorem colors_activeEffect_set_empty_isColorless (g : Game) (o : GameObject)
    (eid : EffectId) (remCols : ColorSet) (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hhasCol : g.layerSummary.hasColor = true)
    (heffs : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.colors .set ColorSet.empty remCols) d)])
    (hdur : g.durationActive d = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) d = true)
    (hnoBfStatic : ∀ src ∈ g.battlefield, src.status.faceDown = true ∨
      (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities.isEmpty = true)
    (hnoCmdStatic : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities.isEmpty = true) :
    (g.colors o).isColorless = true := by
  rw [colors_single_activeEffect_eq g o eid .set ColorSet.empty remCols d
    hlki hhasCol heffs hdur hph hnoBfStatic hnoCmdStatic]
  exact ColorSetMod.apply_set_empty_isColorless _ _

/-- CR 105.2a / 613.1e: A single active Layer-5 `.colors .set (singleton c)`
effect makes `g.colors o` monocolored. -/
theorem colors_activeEffect_set_singleton_isMonocolored (g : Game) (o : GameObject)
    (eid : EffectId) (c : Color) (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hhasCol : g.layerSummary.hasColor = true)
    (heffs : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.colors .set (ColorSet.singleton c) ColorSet.empty) d)])
    (hdur : g.durationActive d = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) d = true)
    (hnoBfStatic : ∀ src ∈ g.battlefield, src.status.faceDown = true ∨
      (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities.isEmpty = true)
    (hnoCmdStatic : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities.isEmpty = true) :
    (g.colors o).isMonocolored = true := by
  rw [colors_single_activeEffect_eq g o eid .set (ColorSet.singleton c) ColorSet.empty d
    hlki hhasCol heffs hdur hph hnoBfStatic hnoCmdStatic]
  exact ColorSetMod.apply_set_singleton_isMonocolored c _

/-- CR 105.2a,c / 613.1e: Adding one color via an active Layer-5 effect to an
object whose Layer-5 base colors are colorless makes `g.colors o` monocolored. -/
theorem colors_activeEffect_add_singleton_on_colorless_isMonocolored (g : Game) (o : GameObject)
    (eid : EffectId) (c : Color) (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hbase : (g.baseColorsL5 o).isColorless = true)
    (hhasCol : g.layerSummary.hasColor = true)
    (heffs : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.colors .add (ColorSet.singleton c) ColorSet.empty) d)])
    (hdur : g.durationActive d = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) d = true)
    (hnoBfStatic : ∀ src ∈ g.battlefield, src.status.faceDown = true ∨
      (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities.isEmpty = true)
    (hnoCmdStatic : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities.isEmpty = true) :
    (g.colors o).isMonocolored = true := by
  rw [colors_single_activeEffect_eq g o eid .add (ColorSet.singleton c) ColorSet.empty d
    hlki hhasCol heffs hdur hph hnoBfStatic hnoCmdStatic]
  have hemp : g.baseColorsL5 o = ColorSet.empty := (ColorSet.isColorless_iff_eq_empty _).mp hbase
  rw [hemp]
  exact ColorSetMod.apply_add_singleton_on_empty_isMonocolored c

/-- CR 105.2b / 613.1e: Adding a distinct color `c2 ≠ c1` via an active Layer-5
effect to an object containing `c1` makes `g.colors o` multicolored. -/
theorem colors_activeEffect_add_distinct_isMulticolored (g : Game) (o : GameObject)
    (eid : EffectId) {c1 c2 : Color} (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hc1 : (g.baseColorsL5 o).contains c1 = true)
    (hne : c1 ≠ c2)
    (hhasCol : g.layerSummary.hasColor = true)
    (heffs : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.colors .add (ColorSet.singleton c2) ColorSet.empty) d)])
    (hdur : g.durationActive d = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) d = true)
    (hnoBfStatic : ∀ src ∈ g.battlefield, src.status.faceDown = true ∨
      (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities.isEmpty = true)
    (hnoCmdStatic : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities.isEmpty = true) :
    (g.colors o).isMulticolored = true := by
  rw [colors_single_activeEffect_eq g o eid .add (ColorSet.singleton c2) ColorSet.empty d
    hlki hhasCol heffs hdur hph hnoBfStatic hnoCmdStatic]
  exact ColorSetMod.apply_add_distinct_isMulticolored hc1 hne

/-- CR 105.2c / 613.1e: Removing all five colors via an active Layer-5 effect
makes `g.colors o` colorless. -/
theorem colors_activeEffect_remove_all_isColorless (g : Game) (o : GameObject)
    (eid : EffectId) (mode : SetOrAdd) (cols : ColorSet) (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hhasCol : g.layerSummary.hasColor = true)
    (heffs : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.colors mode cols (ColorSet.ofList Color.all)) d)])
    (hdur : g.durationActive d = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) d = true)
    (hnoBfStatic : ∀ src ∈ g.battlefield, src.status.faceDown = true ∨
      (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities.isEmpty = true)
    (hnoCmdStatic : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities.isEmpty = true) :
    (g.colors o).isColorless = true := by
  rw [colors_single_activeEffect_eq g o eid mode cols (ColorSet.ofList Color.all) d
    hlki hhasCol heffs hdur hph hnoBfStatic hnoCmdStatic]
  exact ColorSetMod.apply_remove_all_isColorless mode cols _

/-- CR 105.2c / 613.1d–e: `Game.isColorlessNonland o` holds if and only if `o`
is a phased-in battlefield permanent, not a land, and colorless in Layer 5. -/
theorem isColorlessNonland_iff (g : Game) (o : GameObject) :
    g.isColorlessNonland o = true ↔
      o.isOnBattlefield = true ∧ g.isLand o = false ∧ (g.colors o).isColorless = true := by
  unfold isColorlessNonland
  simp [Bool.and_eq_true, and_assoc]

/-- CR 105.2a,c: No monocolored object satisfies `Game.isColorlessNonland`. -/
theorem isColorlessNonland_false_of_monocolored (g : Game) (o : GameObject)
    (hm : (g.colors o).isMonocolored = true) :
    g.isColorlessNonland o = false := by
  have hnc := (ColorSet.not_isColorless_iff_mono_or_multi _).mpr (Or.inl hm)
  unfold isColorlessNonland
  simp [hnc]

/-- CR 105.2b,c: No multicolored object satisfies `Game.isColorlessNonland`. -/
theorem isColorlessNonland_false_of_multicolored (g : Game) (o : GameObject)
    (hm : (g.colors o).isMulticolored = true) :
    g.isColorlessNonland o = false := by
  have hnc := (ColorSet.not_isColorless_iff_mono_or_multi _).mpr (Or.inr hm)
  unfold isColorlessNonland
  simp [hnc]

/-- CR 105.2 / 608.2h: `Game.snapshot` preserves colorless, monocolored,
multicolored, and color count identically with `Game.colors`. -/
theorem snapshot_colors_classification (g : Game) (o : GameObject) :
    (g.snapshot o).colors.isColorless = (g.colors o).isColorless ∧
    (g.snapshot o).colors.isMonocolored = (g.colors o).isMonocolored ∧
    (g.snapshot o).colors.isMulticolored = (g.colors o).isMulticolored ∧
    (g.snapshot o).colors.count = (g.colors o).count := by
  have hcol : (g.snapshot o).colors = g.colors o := rfl
  simp [hcol]

end Game

/-! ### 4. Runtime Expression & Layer-4 Evaluation (CR 105.2a–c) -/

namespace EvalExpr

/-- CR 105.2c: Evaluating `ObjectPred.colorCount .eq 0` ("colorless") via
`evalObjectPredWith` matches `(viewColorsWith ops (boardState g env) v).isColorless`
for both live objects and LKI snapshots. -/
theorem evalObjectPredWith_colorless_iff (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v (.colorCount .eq 0) hoist =
      (viewColorsWith ops (boardState g env) v).isColorless := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) v hoist (.colorCount .eq 0) = _
  unfold evalObjectPredLeaf CmpOp.eval ColorSet.isColorless
  exact int_ofNat_beq_zero_oc (viewColorsWith ops (boardState g env) v).count

/-- CR 105.2a: Evaluating `ObjectPred.colorCount .eq 1` ("monocolored") via
`evalObjectPredWith` matches `(viewColorsWith ops (boardState g env) v).isMonocolored`. -/
theorem evalObjectPredWith_monocolored_iff (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v (.colorCount .eq 1) hoist =
      (viewColorsWith ops (boardState g env) v).isMonocolored := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) v hoist (.colorCount .eq 1) = _
  unfold evalObjectPredLeaf CmpOp.eval ColorSet.isMonocolored
  exact int_ofNat_beq_one_oc (viewColorsWith ops (boardState g env) v).count

/-- CR 105.2b: Evaluating `ObjectPred.colorCount .ge 2` ("multicolored") via
`evalObjectPredWith` matches `(viewColorsWith ops (boardState g env) v).isMulticolored`. -/
theorem evalObjectPredWith_multicolored_iff (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v (.colorCount .ge 2) hoist =
      (viewColorsWith ops (boardState g env) v).isMulticolored := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) v hoist (.colorCount .ge 2) = _
  unfold evalObjectPredLeaf CmpOp.eval ColorSet.isMulticolored
  exact int_ofNat_ge_two_oc (viewColorsWith ops (boardState g env) v).count

/-- CR 105.2: Evaluating `ObjectPred.colorCount .ge 1` ("one or more colors")
matches `!(viewColorsWith ops (boardState g env) v).isColorless`. -/
theorem evalObjectPredWith_colored_iff (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v (.colorCount .ge 1) hoist =
      !(viewColorsWith ops (boardState g env) v).isColorless := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) v hoist (.colorCount .ge 1) = _
  unfold evalObjectPredLeaf CmpOp.eval ColorSet.isColorless
  change decide (Int.ofNat (viewColorsWith ops (boardState g env) v).count ≥ Int.ofNat 1) =
    !((viewColorsWith ops (boardState g env) v).count == 0)
  rw [int_ofNat_ge_one_oc]
  cases (viewColorsWith ops (boardState g env) v).count <;> rfl

/-- CR 105.2 / 105.2a–c: Every `ObjectView` satisfies exactly one of the three
runtime `ObjectPred` classifiers: colorless (`.colorCount .eq 0`), monocolored
(`.colorCount .eq 1`), or multicolored (`.colorCount .ge 2`). -/
theorem evalObjectPredWith_color_tripartition (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx) :
    (evalObjectPredWith ops g env v (.colorCount .eq 0) hoist = true ∧
     evalObjectPredWith ops g env v (.colorCount .eq 1) hoist = false ∧
     evalObjectPredWith ops g env v (.colorCount .ge 2) hoist = false) ∨
    (evalObjectPredWith ops g env v (.colorCount .eq 0) hoist = false ∧
     evalObjectPredWith ops g env v (.colorCount .eq 1) hoist = true ∧
     evalObjectPredWith ops g env v (.colorCount .ge 2) hoist = false) ∨
    (evalObjectPredWith ops g env v (.colorCount .eq 0) hoist = false ∧
     evalObjectPredWith ops g env v (.colorCount .eq 1) hoist = false ∧
     evalObjectPredWith ops g env v (.colorCount .ge 2) hoist = true) := by
  rw [evalObjectPredWith_colorless_iff, evalObjectPredWith_monocolored_iff,
      evalObjectPredWith_multicolored_iff]
  exact ColorSet.partition_colorless_mono_multi (viewColorsWith ops (boardState g env) v)

/-- CR 105.2c: A colorless `ObjectView` never satisfies `ObjectPred.hasColor (.literal c)`
for any of the five colors `c`. -/
theorem evalObjectPredWith_colorless_hasColor_false (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx) (c : Color)
    (hcl : evalObjectPredWith ops g env v (.colorCount .eq 0) hoist = true) :
    evalObjectPredWith ops g env v (.hasColor (.literal c)) hoist = false := by
  rw [evalObjectPredWith_colorless_iff] at hcl
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) v hoist (.hasColor (.literal c)) = false
  unfold evalObjectPredLeaf
  exact (ColorSet.isColorless_iff_forall_not_contains _).mp hcl c

/-- CR 105.2a: A monocolored `ObjectView` satisfies `ObjectPred.hasColor (.literal c)`
for a unique color `c : Color`. -/
theorem evalObjectPredWith_monocolored_unique_color (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx)
    (hm : evalObjectPredWith ops g env v (.colorCount .eq 1) hoist = true) :
    ∃ c : Color,
      evalObjectPredWith ops g env v (.hasColor (.literal c)) hoist = true ∧
      ∀ d : Color, evalObjectPredWith ops g env v (.hasColor (.literal d)) hoist = true → d = c := by
  rw [evalObjectPredWith_monocolored_iff] at hm
  obtain ⟨c, hEq⟩ := (ColorSet.isMonocolored_iff_exists_singleton _).mp hm
  have heval : ∀ d : Color,
      evalObjectPredWith ops g env v (.hasColor (.literal d)) hoist =
        (ColorSet.singleton c).contains d := by
    intro d
    unfold evalObjectPredWith defaultEvalFuel
    rw [evalObjectPredFuel.eq_def]
    change evalObjectPredLeaf ops g env (boardState g env) v hoist (.hasColor (.literal d)) = _
    unfold evalObjectPredLeaf
    rw [hEq]
  refine ⟨c, ?_, ?_⟩
  · rw [heval c]; exact (ColorSet.singleton_contains_iff c c).mpr rfl
  · intro d hd
    rw [heval d] at hd
    exact ((ColorSet.singleton_contains_iff c d).mp hd).symm

/-- CR 105.2b: A multicolored `ObjectView` satisfies `ObjectPred.hasColor (.literal c1)`
and `ObjectPred.hasColor (.literal c2)` for two distinct colors `c1 ≠ c2`. -/
theorem evalObjectPredWith_multicolored_two_distinct_colors (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx)
    (hm : evalObjectPredWith ops g env v (.colorCount .ge 2) hoist = true) :
    ∃ c1 c2 : Color, c1 ≠ c2 ∧
      evalObjectPredWith ops g env v (.hasColor (.literal c1)) hoist = true ∧
      evalObjectPredWith ops g env v (.hasColor (.literal c2)) hoist = true := by
  rw [evalObjectPredWith_multicolored_iff] at hm
  obtain ⟨c1, c2, hne, h1, h2⟩ := (ColorSet.isMulticolored_iff_exists_two_distinct _).mp hm
  have heval : ∀ d : Color,
      evalObjectPredWith ops g env v (.hasColor (.literal d)) hoist =
        (viewColorsWith ops (boardState g env) v).contains d := by
    intro d
    unfold evalObjectPredWith defaultEvalFuel
    rw [evalObjectPredFuel.eq_def]
    change evalObjectPredLeaf ops g env (boardState g env) v hoist (.hasColor (.literal d)) = _
    rfl
  exact ⟨c1, c2, hne, by rw [heval]; exact h1, by rw [heval]; exact h2⟩

/-- Helper: updating `ops.candidateView?` does not change `viewColorsWith`. -/
private theorem viewColorsWith_candidateView_indep (ops : CharacteristicOps) (st : Game)
    (v w : ObjectView) :
    viewColorsWith (if ops.candidateView?.isNone then { ops with candidateView? := some v } else ops) st w =
      viewColorsWith ops st w := by
  split <;> cases w <;> rfl

/-- Helper: symbolic-fuel unfolding for `.shares .color` avoids unfolding
`defaultEvalFuel = 4096` inside `Nat.brecOn`. -/
private theorem evalObjectPredFuel_shares_color_false_of_colorless (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (v : ObjectView) (withExpr : ObjectExpr) (hoist : HoistedPredCtx)
    (fuel : Nat) (hcl : (viewColorsWith ops (boardState g env) v).isColorless = true) :
    evalObjectPredFuel ops g env v (.shares .color withExpr) hoist fuel = false := by
  cases fuel with
  | zero => rw [evalObjectPredFuel.eq_def]
  | succ f =>
    rw [evalObjectPredFuel.eq_def]
    dsimp only
    let ops' := if ops.candidateView?.isNone then { ops with candidateView? := some v } else ops
    have hvcol : (viewColorsWith ops' (boardState g env) v).isColorless = true := by
      rw [viewColorsWith_candidateView_indep ops (boardState g env) v v]
      exact hcl
    have hgen : ∀ (others : Array ObjectView),
        (if others.isEmpty then false
         else others.any fun other =>
           (viewColorsWith ops' (boardState g env) v).sharesColor
             (viewColorsWith ops' (boardState g env) other)) = false := by
      intro others
      cases hemp : others.isEmpty with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Array.any_eq_false]
        intro i _
        rw [ColorSet.sharesColor_of_isColorless_left hvcol _]
        simp
    exact hgen _

/-- CR 105.2c: A colorless object NEVER satisfies `ObjectPred.shares .color withExpr`
for ANY `withExpr` (even when `withExpr` includes itself or other colorless objects). -/
theorem evalObjectPredWith_shares_color_false_of_colorless (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (withExpr : ObjectExpr) (hoist : HoistedPredCtx)
    (hcl : (viewColorsWith ops (boardState g env) v).isColorless = true) :
    evalObjectPredWith ops g env v (.shares .color withExpr) hoist = false :=
  evalObjectPredFuel_shares_color_false_of_colorless ops g env v withExpr hoist defaultEvalFuel hcl

/-- Helper: symbolic-fuel characterization for `.shares .color (.inZones zs pred)`. -/
private theorem evalObjectPredFuel_shares_color_inZones_step (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (zs : ZoneSetSpec) (pred : ObjectPred)
    (hoist : HoistedPredCtx) (fuel : Nat) :
    let ops' := if ops.candidateView?.isNone then { ops with candidateView? := some v } else ops
    let others := evalObjectsFuel ops' g env (.inZones zs pred) fuel
    evalObjectPredFuel ops g env v (.shares .color (.inZones zs pred)) hoist (fuel + 1) =
      if others.isEmpty then false
      else others.any fun other =>
        (viewColorsWith ops' (boardState g env) v).sharesColor
          (viewColorsWith ops' (boardState g env) other) := by
  rw [evalObjectPredFuel.eq_def]
  rfl

/-- CR 105.2c: Evaluating `ObjectPred.shares .color (.inZones zs pred)` via
`evalObjectPredWith` holds if and only if some matching object view `w` in those
zones shares at least one of the five colors with `v`. -/
theorem evalObjectPredWith_shares_color_inZones_iff (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (zs : ZoneSetSpec) (pred : ObjectPred) (hoist : HoistedPredCtx) :
    let ops' := if ops.candidateView?.isNone then { ops with candidateView? := some v } else ops
    let others := evalObjectsFuel ops' g env (.inZones zs pred) 4095
    evalObjectPredWith ops g env v (.shares .color (.inZones zs pred)) hoist = true ↔
      ∃ w ∈ others,
        (viewColorsWith ops (boardState g env) v).sharesColor
          (viewColorsWith ops (boardState g env) w) = true := by
  intro ops' others
  have hstep :
      evalObjectPredWith ops g env v (.shares .color (.inZones zs pred)) hoist =
        if others.isEmpty then false
        else others.any fun other =>
          (viewColorsWith ops' (boardState g env) v).sharesColor
            (viewColorsWith ops' (boardState g env) other) :=
    evalObjectPredFuel_shares_color_inZones_step ops g env v zs pred hoist 4095
  rw [hstep]
  have hvcol : viewColorsWith ops' (boardState g env) v = viewColorsWith ops (boardState g env) v :=
    viewColorsWith_candidateView_indep ops (boardState g env) v v
  constructor
  · intro h
    cases hemp : others.isEmpty with
    | true => simp [hemp] at h
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i, hi, hsh⟩ := Array.any_eq_true.mp h
      rw [hvcol, viewColorsWith_candidateView_indep ops (boardState g env) v others[i]] at hsh
      exact ⟨others[i], Array.getElem_mem hi, hsh⟩
  · rintro ⟨w, hw, hsh⟩
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hw
    have hsz : others.size ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
    have hne : others.isEmpty = false := by simp [Array.isEmpty, hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine Array.any_eq_true.mpr ⟨i, hi, ?_⟩
    rw [hvcol, viewColorsWith_candidateView_indep ops (boardState g env) v others[i]]
    exact hsh

/-- CR 105.2c: If every object resolved by `.inZones zs pred` is colorless, then
no object satisfies `ObjectPred.shares .color (.inZones zs pred)`. -/
theorem evalObjectPredWith_shares_color_inZones_false_of_others_colorless (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (v : ObjectView) (zs : ZoneSetSpec) (pred : ObjectPred)
    (hoist : HoistedPredCtx)
    (hall :
      let ops' := if ops.candidateView?.isNone then { ops with candidateView? := some v } else ops
      ∀ w ∈ evalObjectsFuel ops' g env (.inZones zs pred) 4095,
        (viewColorsWith ops (boardState g env) w).isColorless = true) :
    evalObjectPredWith ops g env v (.shares .color (.inZones zs pred)) hoist = false := by
  cases h : evalObjectPredWith ops g env v (.shares .color (.inZones zs pred)) hoist with
  | false => rfl
  | true =>
    obtain ⟨w, hw, hsh⟩ :=
      (evalObjectPredWith_shares_color_inZones_iff ops g env v zs pred hoist).mp h
    rw [ColorSet.sharesColor_of_isColorless_right _ (hall w hw)] at hsh
    cases hsh

/-- CR 105.2: Positive contrast — if `.inZones zs pred` resolves to an object `w`
sharing a color with `v`, then `ObjectPred.shares .color (.inZones zs pred)`
evaluates to `true`. -/
theorem evalObjectPredWith_shares_color_inZones_true_of_shared_color (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (v : ObjectView) (zs : ZoneSetSpec) (pred : ObjectPred)
    (hoist : HoistedPredCtx) (w : ObjectView)
    (hw :
      let ops' := if ops.candidateView?.isNone then { ops with candidateView? := some v } else ops
      w ∈ evalObjectsFuel ops' g env (.inZones zs pred) 4095)
    (hsh : (viewColorsWith ops (boardState g env) v).sharesColor
      (viewColorsWith ops (boardState g env) w) = true) :
    evalObjectPredWith ops g env v (.shares .color (.inZones zs pred)) hoist = true :=
  (evalObjectPredWith_shares_color_inZones_iff ops g env v zs pred hoist).mpr ⟨w, hw, hsh⟩

/-- CR 105.2: `evalValueFromObjViews` on `ValueExpr.colorCountAmong` equals the
`ColorSet.count` of the union of all evaluated object colors. -/
theorem evalValueFromObjViews_colorCountAmong_eq (ops : CharacteristicOps) (st : Game)
    (env : EvalEnv) (objs : ObjectExpr) (views : Array ObjectView) :
    evalValueFromObjViews ops st env (.colorCountAmong objs) views =
      Int.ofNat (views.foldl (fun acc v => ColorSet.union acc (viewColorsWith ops st v)) ColorSet.empty).count := rfl

/-- CR 105.2: `ValueExpr.colorCountAmong` is always bounded in `[0, 5]`. -/
theorem evalValueFromObjViews_colorCountAmong_bounds (ops : CharacteristicOps) (st : Game)
    (env : EvalEnv) (objs : ObjectExpr) (views : Array ObjectView) :
    0 ≤ evalValueFromObjViews ops st env (.colorCountAmong objs) views ∧
    evalValueFromObjViews ops st env (.colorCountAmong objs) views ≤ 5 := by
  rw [evalValueFromObjViews_colorCountAmong_eq]
  have hle : Int.ofNat (views.foldl (fun acc v => ColorSet.union acc (viewColorsWith ops st v)) ColorSet.empty).count ≤ Int.ofNat 5 :=
    Int.ofNat_le.mpr (ColorSet.count_le_five _)
  exact ⟨Int.natCast_nonneg _, hle⟩

/-- CR 105.2c: When every object in `views` is colorless, `ValueExpr.colorCountAmong`
evaluates to `0` (colorless contributes zero colors). -/
theorem evalValueFromObjViews_colorCountAmong_all_colorless_zero (ops : CharacteristicOps)
    (st : Game) (env : EvalEnv) (objs : ObjectExpr) (views : Array ObjectView)
    (hall : ∀ v ∈ views, (viewColorsWith ops st v).isColorless = true) :
    evalValueFromObjViews ops st env (.colorCountAmong objs) views = 0 := by
  rw [evalValueFromObjViews_colorCountAmong_eq]
  suffices ∀ (vs : List ObjectView) (acc : ColorSet),
      acc = ColorSet.empty →
      (∀ v ∈ vs, (viewColorsWith ops st v).isColorless = true) →
      vs.foldl (fun a v => ColorSet.union a (viewColorsWith ops st v)) acc = ColorSet.empty by
    have hfold : views.foldl (fun a v => ColorSet.union a (viewColorsWith ops st v)) ColorSet.empty = ColorSet.empty := by
      rw [← Array.foldl_toList]
      exact this views.toList ColorSet.empty rfl (fun v hv => hall v (Array.mem_def.mpr hv))
    rw [hfold]; rfl
  intro vs
  induction vs with
  | nil => intro acc hacc _; exact hacc
  | cons v rest ih =>
    intro acc hacc hall'
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun w hw => hall' w (List.mem_cons_of_mem v hw))
    have hv : viewColorsWith ops st v = ColorSet.empty :=
      (ColorSet.isColorless_iff_eq_empty _).mp (hall' v (List.mem_cons_self ..))
    rw [hacc, hv]; rfl

/-- CR 105.2a–c: On a single object `#[v]`, `ValueExpr.colorCountAmong` equals
`Int.ofNat (viewColorsWith ops st v).count` (`0` iff colorless, `1` iff
monocolored, `≥ 2` iff multicolored). -/
theorem evalValueFromObjViews_colorCountAmong_singleton (ops : CharacteristicOps)
    (st : Game) (env : EvalEnv) (objs : ObjectExpr) (v : ObjectView) :
    evalValueFromObjViews ops st env (.colorCountAmong objs) #[v] =
      Int.ofNat (viewColorsWith ops st v).count := by
  rw [evalValueFromObjViews_colorCountAmong_eq]
  have hunion : ColorSet.union ColorSet.empty (viewColorsWith ops st v) = viewColorsWith ops st v := by
    cases viewColorsWith ops st v with | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl
  simp [hunion]

/-- CR 105.2: Top-level public `evalValueWith` on `ValueExpr.colorCountAmong objs`
evaluates `objs` through `evalObjectsFuel` and returns the `ColorSet.count` of
the union of all evaluated object colors. -/
theorem evalValueWith_colorCountAmong (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (objs : ObjectExpr) :
    evalValueWith ops g env (.colorCountAmong objs) =
      Int.ofNat ((evalObjectsFuel ops g env objs 4095).foldl
        (fun acc v => ColorSet.union acc (viewColorsWith ops (boardState g env) v))
        ColorSet.empty).count := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
      (.colorCountAmong objs) (evalObjectsFuel ops g env objs 4095) = _
  rfl

/-- CR 105.2: Universally for all games, environments, and object expressions,
top-level `evalValueWith` on `ValueExpr.colorCountAmong` evaluates to an integer
in `[0, 5]`. -/
theorem evalValueWith_colorCountAmong_bounds (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (objs : ObjectExpr) :
    0 ≤ evalValueWith ops g env (.colorCountAmong objs) ∧
    evalValueWith ops g env (.colorCountAmong objs) ≤ 5 := by
  rw [evalValueWith_colorCountAmong]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (ColorSet.count_le_five _)⟩

/-- CR 105.2c: When every object resolved by `objs` is colorless, top-level
`evalValueWith` on `ValueExpr.colorCountAmong objs` evaluates to `0`. -/
theorem evalValueWith_colorCountAmong_all_colorless_zero (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (objs : ObjectExpr)
    (hall : ∀ v ∈ evalObjectsFuel ops g env objs 4095,
      (viewColorsWith ops (boardState g env) v).isColorless = true) :
    evalValueWith ops g env (.colorCountAmong objs) = 0 := by
  rw [evalValueWith_colorCountAmong]
  exact evalValueFromObjViews_colorCountAmong_all_colorless_zero ops (boardState g env) env objs _ hall

/-- CR 105.2c: Summing `ObjectMetric.colorCount` over colorless objects via
`ValueExpr.aggregate .sum .colorCount` evaluates to `0`. -/
theorem evalValueFromObjViews_aggregate_sum_colorCount_colorless_zero (ops : CharacteristicOps)
    (st : Game) (env : EvalEnv) (objs : ObjectExpr) (views : Array ObjectView)
    (hall : ∀ v ∈ views, (viewColorsWith ops st v).isColorless = true) :
    evalValueFromObjViews ops st env (.aggregate .sum .colorCount objs) views = 0 := by
  unfold evalValueFromObjViews evalAggregateViews
  dsimp only
  have hnotPt : (ObjectMetric.colorCount == ObjectMetric.stat .power ||
      ObjectMetric.colorCount == ObjectMetric.stat .toughness) = false := rfl
  have hnotOne : (ObjectMetric.colorCount == ObjectMetric.one) = false := rfl
  simp only [hnotPt, hnotOne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList, Array.toList_filterMap]
  have hallL : ∀ v ∈ views.toList, (viewColorsWith ops st v).count = 0 := fun v hv =>
    (ColorSet.isColorless_iff_count_zero _).mp (hall v (Array.mem_def.mpr hv))
  clear hall
  generalize views.toList = vs at hallL ⊢
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.filterMap_cons, List.foldl_cons]
    have hv0 := hallL v (List.mem_cons_self ..)
    rw [hv0]
    exact ih (fun w hw => hallL w (List.mem_cons_of_mem v hw))

/-- CR 105.2c: `Condition.sharesColorWithTriggerMana` evaluates to `false` when
every object in `obj` is colorless (even if the trigger produced colored mana). -/
theorem evalConditionWith_sharesColorWithTriggerMana_colorless_objs_false
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (obj : ObjectExpr)
    (hall : ∀ v ∈ evalObjectsWith ops g env obj,
      (viewColorsWith ops (boardState g env) v).isColorless = true) :
    evalConditionWith ops g env (.sharesColorWithTriggerMana obj) = false := by
  rw [evalConditionWith.eq_def]
  dsimp only
  let producedColors : ColorSet :=
    match env.triggerSubjectId with
    | none => ColorSet.empty
    | some lid =>
      ((boardState g env).events.findSomeRev? fun e =>
        match e.change with
        | .rules (.player (.manaAdded _ units)) =>
          let cols := units.foldl (fun acc u =>
            if u.source == some lid then
              match u.mana with
              | .colored c => acc.insert c
              | .colorless => acc
            else acc) ColorSet.empty
          if units.any (·.source == some lid) then some cols else none
        | _ => none).getD ColorSet.empty
  change (if producedColors.isColorless then false
    else (evalObjectsWith ops g env obj).any fun v =>
      let objCols := viewColorsWith ops (boardState g env) v
      Color.all.any fun c => objCols.contains c && producedColors.contains c) = false
  cases producedColors.isColorless with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Array.any_eq_false]
    intro i hi
    have hcl := hall _ (Array.getElem_mem hi)
    have hnot := (ColorSet.isColorless_iff_forall_not_contains _).mp hcl
    simp [Color.all, hnot]

end EvalExpr

namespace Game

/-- CR 105.2c / 613.1d: Layer-4 `evalObjPredL4With` evaluates
`ObjectPred.colorCount .eq 0` to `(g.baseCard cand).colors.isColorless`. -/
theorem evalObjPredL4With_colorless_iff (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .eq 0) =
      (g.baseCard cand).colors.isColorless := by
  unfold evalObjPredL4With ColorSet.isColorless
  change (Int.ofNat (g.baseCard cand).colors.count == Int.ofNat 0) = ((g.baseCard cand).colors.count == 0)
  exact int_ofNat_beq_zero_oc _

/-- CR 105.2a / 613.1d: Layer-4 `evalObjPredL4With` evaluates
`ObjectPred.colorCount .eq 1` to `(g.baseCard cand).colors.isMonocolored`. -/
theorem evalObjPredL4With_monocolored_iff (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .eq 1) =
      (g.baseCard cand).colors.isMonocolored := by
  unfold evalObjPredL4With ColorSet.isMonocolored
  change (Int.ofNat (g.baseCard cand).colors.count == Int.ofNat 1) = ((g.baseCard cand).colors.count == 1)
  exact int_ofNat_beq_one_oc _

/-- CR 105.2b / 613.1d: Layer-4 `evalObjPredL4With` evaluates
`ObjectPred.colorCount .ge 2` to `(g.baseCard cand).colors.isMulticolored`. -/
theorem evalObjPredL4With_multicolored_iff (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .ge 2) =
      (g.baseCard cand).colors.isMulticolored := by
  unfold evalObjPredL4With ColorSet.isMulticolored
  change decide (Int.ofNat (g.baseCard cand).colors.count ≥ Int.ofNat 2) =
    decide ((g.baseCard cand).colors.count ≥ 2)
  exact int_ofNat_ge_two_oc _

/-- CR 105.2 / 613.1d: Layer-4 `evalObjPredL4With` evaluates
`ObjectPred.colorCount .ge 1` to `!(g.baseCard cand).colors.isColorless`. -/
theorem evalObjPredL4With_colored_iff (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .ge 1) =
      !(g.baseCard cand).colors.isColorless := by
  unfold evalObjPredL4With ColorSet.isColorless
  change decide (Int.ofNat (g.baseCard cand).colors.count ≥ Int.ofNat 1) =
    !((g.baseCard cand).colors.count == 0)
  rw [int_ofNat_ge_one_oc]
  cases (g.baseCard cand).colors.count <;> rfl

/-- CR 105.2a–c / 613.1d: Layer-4 `evalObjPredL4With` partitions every candidate
object exclusively into colorless, monocolored, or multicolored. -/
theorem evalObjPredL4With_color_tripartition (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    (g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .eq 0) = true ∧
     g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .eq 1) = false ∧
     g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .ge 2) = false) ∨
    (g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .eq 0) = false ∧
     g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .eq 1) = true ∧
     g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .ge 2) = false) ∨
    (g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .eq 0) = false ∧
     g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .eq 1) = false ∧
     g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.colorCount .ge 2) = true) := by
  rw [evalObjPredL4With_colorless_iff, evalObjPredL4With_monocolored_iff,
      evalObjPredL4With_multicolored_iff]
  exact ColorSet.partition_colorless_mono_multi (g.baseCard cand).colors

/-! ### 5. Runtime Targeting, CR 105.2c `.shareCharacteristic .color`, Protection & Intimidate -/

/-- CR 105.2c / 115.1: `satisfiesPreparedConstraintWith` for
`.shareCharacteristic .color` on any non-empty target array holds if and only if
every target is an object and there exists one of the five colors contained in
every target's colors. -/
theorem satisfiesPreparedConstraintWith_shareColor_iff (attrOf : Target → TargetAttrs)
    (targets : Array Target) (hne : targets.isEmpty = false) :
    satisfiesPreparedConstraintWith attrOf (.shareCharacteristic .color) targets = true ↔
      (∀ t ∈ targets, (attrOf t).hasObj = true) ∧
      ∃ c : Color, ∀ t ∈ targets, (attrOf t).colors.contains c = true := by
  unfold satisfiesPreparedConstraintWith
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  cases hallObj : targets.all (fun t => (attrOf t).hasObj) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨hobj, _⟩
    have ht : targets.all (fun t => (attrOf t).hasObj) = true :=
      Array.all_eq_true.mpr (fun i hi => hobj targets[i] (Array.getElem_mem hi))
    rw [ht] at hallObj; cases hallObj
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hobj : ∀ t ∈ targets, (attrOf t).hasObj = true := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ht
      exact Array.all_eq_true.mp hallObj i hi
    rw [List.any_eq_true]
    constructor
    · rintro ⟨c, _, hallC⟩
      exact ⟨hobj, c, fun t ht => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ht
        exact Array.all_eq_true.mp hallC i hi⟩
    · rintro ⟨_, c, hallC⟩
      exact ⟨c, Color.all_complete c, Array.all_eq_true.mpr (fun i hi => hallC _ (Array.getElem_mem hi))⟩

/-- CR 105.2c: If ANY target in a non-empty tuple is colorless, then
`satisfiesPreparedConstraintWith` for `.shareCharacteristic .color` is `false`
(even if all targets are colorless). -/
theorem satisfiesPreparedConstraintWith_shareColor_false_of_any_colorless
    (attrOf : Target → TargetAttrs) (targets : Array Target)
    (t0 : Target) (ht0 : t0 ∈ targets) (hcl : (attrOf t0).colors.isColorless = true) :
    satisfiesPreparedConstraintWith attrOf (.shareCharacteristic .color) targets = false := by
  have hne : targets.isEmpty = false := by
    obtain ⟨i, hi, _⟩ := Array.mem_iff_getElem.mp ht0
    have hsz : targets.size ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
    simp [Array.isEmpty, hsz]
  cases h : satisfiesPreparedConstraintWith attrOf (.shareCharacteristic .color) targets with
  | false => rfl
  | true =>
    obtain ⟨_, c, hallC⟩ :=
      (satisfiesPreparedConstraintWith_shareColor_iff attrOf targets hne).mp h
    have hc := hallC t0 ht0
    have hnot := (ColorSet.isColorless_iff_forall_not_contains _).mp hcl c
    rw [hnot] at hc; cases hc

/-- CR 105.2c: On a pair of targets `#[t1, t2]` that are objects,
`.shareCharacteristic .color` holds iff their `ColorSet`s satisfy `sharesColor`. -/
theorem satisfiesPreparedConstraintWith_shareColor_pair_iff (attrOf : Target → TargetAttrs)
    (t1 t2 : Target) (ho1 : (attrOf t1).hasObj = true) (ho2 : (attrOf t2).hasObj = true) :
    satisfiesPreparedConstraintWith attrOf (.shareCharacteristic .color) #[t1, t2] = true ↔
      (attrOf t1).colors.sharesColor (attrOf t2).colors = true := by
  rw [satisfiesPreparedConstraintWith_shareColor_iff attrOf #[t1, t2] rfl, ColorSet.sharesColor_iff]
  constructor
  · rintro ⟨_, c, hall⟩
    exact ⟨c, hall t1 (by simp), hall t2 (by simp)⟩
  · rintro ⟨c, h1, h2⟩
    refine ⟨?_, ⟨c, ?_⟩⟩
    · intro t ht
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> assumption
    · intro t ht
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> assumption

/-- Helper: looking up any `t ∈ targets` in the cache built by `buildTargetAttrCache`
for `#[.shareCharacteristic .color]` yields `computeTargetAttrs ... (needColors := true) t`. -/
theorem buildTargetAttrCache_shareColor_lookup (g : Game) (targets : Array Target)
    (useLki : Bool) (t : Target) (ht : t ∈ targets) :
    (buildTargetAttrCache g #[.shareCharacteristic .color] targets useLki).getD t {} =
      computeTargetAttrs g false false false true false false false false false false t useLki := by
  let f : Target → TargetAttrs :=
    fun x => computeTargetAttrs g false false false true false false false false false false x useLki
  have hbuild :
      buildTargetAttrCache g #[.shareCharacteristic .color] targets useLki =
        targets.toList.foldl (fun (c : Std.HashMap Target TargetAttrs) x =>
          if !c.contains x then c.insert x (f x) else c) {} := by
    unfold buildTargetAttrCache
    simp only [forIn_array_toArray_id_oc, forIn_list_cons_id_oc, forIn_list_nil_id_oc,
      pure_bind, Id.run_pure]
    change (Id.run (ForIn.forIn targets ({} : Std.HashMap Target TargetAttrs) (fun x r =>
      if !r.contains x then pure (ForInStep.yield (r.insert x (f x)))
      else pure (ForInStep.yield r)))) = _
    rw [← Array.forIn_toList]
    suffices ∀ (xs : List Target) (init : Std.HashMap Target TargetAttrs),
        (Id.run (ForIn.forIn xs init (fun x r =>
          if !r.contains x then pure (ForInStep.yield (r.insert x (f x)))
          else pure (ForInStep.yield r)))) =
        xs.foldl (fun c x => if !c.contains x then c.insert x (f x) else c) init from
      this targets.toList {}
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons]
      rw [forIn_list_cons_id_oc]
      cases hcx : init.contains x with
      | true => simpa [hcx] using ih init
      | false => simpa [hcx] using ih (init.insert x (f x))
  rw [hbuild]
  suffices ∀ (xs : List Target) (acc : Std.HashMap Target TargetAttrs),
      (∀ k, acc.contains k = true → acc.getD k {} = f k) →
      let out := xs.foldl (fun (c : Std.HashMap Target TargetAttrs) x =>
        if !c.contains x then c.insert x (f x) else c) acc
      (∀ k, out.contains k = true → out.getD k {} = f k) ∧
      (∀ x ∈ xs, out.contains x = true) by
    have hres := this targets.toList {} (by intro k hk; simp at hk)
    exact hres.1 t (hres.2 t (Array.mem_def.mp ht))
  intro xs
  induction xs with
  | nil =>
    intro acc hacc
    exact ⟨hacc, fun _ hx => nomatch hx⟩
  | cons x rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    let acc' : Std.HashMap Target TargetAttrs :=
      if !acc.contains x then acc.insert x (f x) else acc
    have hacc' : ∀ k, acc'.contains k = true → acc'.getD k {} = f k := by
      intro k hk
      dsimp only [acc'] at hk ⊢
      cases hcx : acc.contains x with
      | true =>
        simp only [hcx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        exact hacc k hk
      | false =>
        simp only [hcx, Bool.not_false, ↓reduceIte] at hk ⊢
        rw [Std.HashMap.getD_insert]
        by_cases hkx : (x == k) = true
        · have heq : x = k := eq_of_beq hkx
          simp [heq]
        · simp only [hkx, Bool.false_eq_true, ↓reduceIte]
          rw [Std.HashMap.contains_insert] at hk
          simp only [hkx, Bool.false_or] at hk
          exact hacc k hk
    have hcontX : acc'.contains x = true := by
      dsimp only [acc']
      cases hcx : acc.contains x with
      | true => simp [hcx]
      | false => simp [hcx, Std.HashMap.contains_insert]
    have hmono : ∀ (ys : List Target) (m : Std.HashMap Target TargetAttrs) (k : Target),
        m.contains k = true →
        (ys.foldl (fun (c : Std.HashMap Target TargetAttrs) y =>
          if !c.contains y then c.insert y (f y) else c) m).contains k = true := by
      intro ys
      induction ys with
      | nil => intro m k hm; exact hm
      | cons y ys' ihy =>
        intro m k hm
        simp only [List.foldl_cons]
        refine ihy _ k ?_
        cases hcy : m.contains y with
        | true => simp [hm]
        | false => simp [Std.HashMap.contains_insert, hm]
    have hstep := ih acc' hacc'
    refine ⟨hstep.1, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact hmono rest acc' y hcontX
    · exact hstep.2 y hrest

/-- CR 105.2c / 115.1: Public `Game.satisfiesGroupConstraint` for
`.shareCharacteristic .color` on any non-empty target tuple holds if and only if
every target resolves to an object and all share at least one of the five colors
evaluated through Layer 5 (`computeTargetAttrs`). -/
theorem satisfiesGroupConstraint_shareColor_iff (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (targets : Array Target) (useLki : Bool)
    (hne : targets.isEmpty = false) :
    g.satisfiesGroupConstraint caster sourceId (.shareCharacteristic .color) targets useLki = true ↔
      (∀ t ∈ targets,
        (computeTargetAttrs g false false false true false false false false false false t useLki).hasObj = true) ∧
      ∃ c : Color, ∀ t ∈ targets,
        (computeTargetAttrs g false false false true false false false false false false t useLki).colors.contains c = true := by
  unfold satisfiesGroupConstraint satisfiesPreparedConstraint prepareGroupConstraint
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [satisfiesPreparedConstraintWith_shareColor_iff _ targets hne]
  constructor
  · rintro ⟨hobj, c, hcol⟩
    refine ⟨fun t ht => ?_, c, fun t ht => ?_⟩
    · rw [← buildTargetAttrCache_shareColor_lookup g targets useLki t ht]; exact hobj t ht
    · rw [← buildTargetAttrCache_shareColor_lookup g targets useLki t ht]; exact hcol t ht
  · rintro ⟨hobj, c, hcol⟩
    refine ⟨fun t ht => ?_, c, fun t ht => ?_⟩
    · rw [buildTargetAttrCache_shareColor_lookup g targets useLki t ht]; exact hobj t ht
    · rw [buildTargetAttrCache_shareColor_lookup g targets useLki t ht]; exact hcol t ht

/-- CR 105.2c: Public `Game.satisfiesGroupConstraint` for `.shareCharacteristic .color`
returns `false` whenever any target in `targets` resolves to a live colorless
object `o` (`(g.colors o).isColorless = true`). -/
theorem satisfiesGroupConstraint_shareColor_false_of_any_colorless (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (targets : Array Target) (oid : ObjectId) (o : GameObject)
    (hmem : Target.permanent oid ∈ targets ∨ Target.card oid ∈ targets)
    (hfind : g.findObject? oid = some o)
    (hcl : (g.colors o).isColorless = true) :
    g.satisfiesGroupConstraint caster sourceId (.shareCharacteristic .color) targets false = false := by
  have hne : targets.isEmpty = false := by
    rcases hmem with hm | hm
    · obtain ⟨i, hi, _⟩ := Array.mem_iff_getElem.mp hm
      have hsz : targets.size ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
      simp [Array.isEmpty, hsz]
    · obtain ⟨i, hi, _⟩ := Array.mem_iff_getElem.mp hm
      have hsz : targets.size ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
      simp [Array.isEmpty, hsz]
  cases h : g.satisfiesGroupConstraint caster sourceId (.shareCharacteristic .color) targets false with
  | false => rfl
  | true =>
    obtain ⟨_, c, hallC⟩ :=
      (satisfiesGroupConstraint_shareColor_iff g caster sourceId targets false hne).mp h
    have hnot := (ColorSet.isColorless_iff_forall_not_contains _).mp hcl c
    rcases hmem with hm | hm
    · have hc := hallC (.permanent oid) hm
      simp [computeTargetAttrs, hfind, hnot] at hc
    · have hc := hallC (.card oid) hm
      simp [computeTargetAttrs, hfind, hnot] at hc

/-- CR 105.2c: Two live colorless permanents NEVER satisfy
`Game.satisfiesGroupConstraint ... (.shareCharacteristic .color)`. -/
theorem satisfiesGroupConstraint_shareColor_pair_colorless_false (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (id1 id2 : ObjectId) (o1 : GameObject)
    (hfind1 : g.findObject? id1 = some o1)
    (hcl1 : (g.colors o1).isColorless = true) :
    g.satisfiesGroupConstraint caster sourceId (.shareCharacteristic .color)
      #[.permanent id1, .permanent id2] false = false :=
  satisfiesGroupConstraint_shareColor_false_of_any_colorless g caster sourceId
    #[.permanent id1, .permanent id2] id1 o1 (Or.inl (by simp)) hfind1 hcl1

/-- CR 105.2 / 105.2c: For any two live battlefield permanents `o1` and `o2`,
public `Game.satisfiesGroupConstraint ... (.shareCharacteristic .color) #[.permanent id1, .permanent id2]`
holds if and only if `(g.colors o1).sharesColor (g.colors o2) = true`. -/
theorem satisfiesGroupConstraint_shareColor_pair_iff (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (id1 id2 : ObjectId) (o1 o2 : GameObject)
    (hfind1 : g.findObject? id1 = some o1)
    (hfind2 : g.findObject? id2 = some o2) :
    g.satisfiesGroupConstraint caster sourceId (.shareCharacteristic .color)
      #[.permanent id1, .permanent id2] false = true ↔
      (g.colors o1).sharesColor (g.colors o2) = true := by
  rw [satisfiesGroupConstraint_shareColor_iff g caster sourceId #[.permanent id1, .permanent id2] false rfl,
      ColorSet.sharesColor_iff]
  have ha1 : computeTargetAttrs g false false false true false false false false false false (.permanent id1) false =
      { hasObj := true, colors := g.colors o1 } := by
    simp [computeTargetAttrs, hfind1]
  have ha2 : computeTargetAttrs g false false false true false false false false false false (.permanent id2) false =
      { hasObj := true, colors := g.colors o2 } := by
    simp [computeTargetAttrs, hfind2]
  constructor
  · rintro ⟨_, c, hall⟩
    have h1 := hall (.permanent id1) (by simp)
    have h2 := hall (.permanent id2) (by simp)
    rw [ha1] at h1; rw [ha2] at h2
    exact ⟨c, h1, h2⟩
  · rintro ⟨c, h1, h2⟩
    refine ⟨?_, c, ?_⟩
    · intro t ht
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp [ha1]
      · simp [ha2]
    · intro t ht
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simpa [ha1] using h1
      · simpa [ha2] using h2

/-- Helper: `viewColorsWith fullOps` on a `.live o` view always equals `st.colors o`
(both when `o.isLkiSnapshot = false` and when `o.isLkiSnapshot = true`). -/
private theorem viewColorsWith_fullOps_live_eq_oc (st : Game) (o : GameObject) :
    EvalExpr.viewColorsWith EvalExpr.fullOps st (.live o) = st.colors o := by
  unfold EvalExpr.viewColorsWith EvalExpr.fullOps
  cases hlki : o.isLkiSnapshot with
  | false => simp [hlki]
  | true =>
    simp only [hlki, ↓reduceIte]
    unfold Game.colors Game.evalLayer5Aux Game.evalLayer5Step
    simp [hlki]

/-- Helper: symbolic-fuel evaluation of `colorCount op n` on `.live o`. -/
private theorem evalObjectPredFuel_colorCount_live_oc (g : Game) (env : EvalEnv) (o : GameObject)
    (op : CmpOp) (n : Nat) (fuel : Nat) :
    EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) (.colorCount op n) {} (fuel + 1) =
      op.eval (Int.ofNat ((EvalExpr.boardState g env).colors o).count) (Int.ofNat n) := by
  rw [EvalExpr.evalObjectPredFuel.eq_def]
  change EvalExpr.evalObjectPredLeaf EvalExpr.fullOps g env (EvalExpr.boardState g env) (.live o) {}
    (.colorCount op n) = _
  unfold EvalExpr.evalObjectPredLeaf
  rw [viewColorsWith_fullOps_live_eq_oc]

/-- Helper: symbolic-fuel evaluation of `.all #[.colorCount .eq 0, .not (.hasType .land)]` on `.live o`. -/
private theorem evalObjectPredFuel_colorlessNonland_live_oc (g : Game) (env : EvalEnv)
    (o : GameObject) (fuel : Nat) :
    EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o)
        (.all #[.colorCount .eq 0, .not (.hasType .land)]) {} (fuel + 3) =
      (((EvalExpr.boardState g env).colors o).isColorless && !(EvalExpr.boardState g env).isLand o) := by
  rw [EvalExpr.evalObjectPredFuel.eq_def]
  change ((#[ObjectPred.colorCount .eq 0, .not (.hasType .land)]).all fun p =>
    EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) p {} (fuel + 2)) = _
  rw [← Array.all_toList]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  have h1 : EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) (.colorCount .eq 0) {} (fuel + 2) =
      ((EvalExpr.boardState g env).colors o).isColorless := by
    rw [evalObjectPredFuel_colorCount_live_oc g env o .eq 0 (fuel + 1)]
    unfold CmpOp.eval ColorSet.isColorless
    exact int_ofNat_beq_zero_oc _
  have h2 : EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) (.not (.hasType .land)) {} (fuel + 2) =
      !(EvalExpr.boardState g env).isLand o := by
    rw [EvalExpr.evalObjectPredFuel.eq_def]
    change (!EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) (.hasType .land) {} (fuel + 1)) = _
    rw [EvalExpr.evalObjectPredFuel.eq_def]
    change (!EvalExpr.evalObjectPredLeaf EvalExpr.fullOps g env (EvalExpr.boardState g env) (.live o) {}
      (.hasType .land)) = _
    unfold EvalExpr.evalObjectPredLeaf EvalExpr.viewTypes isLand hasType
    rfl
  rw [h1, h2]

private theorem mem_pushUniqueTarget_oc (acc : Array Target) (x t : Target) :
    t ∈ pushUniqueTarget acc x ↔ t ∈ acc ∨ t = x := by
  unfold pushUniqueTarget
  by_cases h : acc.contains x = true
  · simp only [h, ↓reduceIte]
    have hx : x ∈ acc := by
      have h1 := Array.any_eq_true.mp h
      rcases h1 with ⟨i, hi, hxy⟩
      have heq : x = acc[i] := eq_of_beq hxy
      rw [heq]
      exact Array.getElem_mem hi
    exact ⟨Or.inl, fun h' => h'.elim id (fun heq => heq ▸ hx)⟩
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, Array.mem_push]

private theorem mem_foldl_pushUniqueTarget_oc (xs acc : Array Target) (t : Target) :
    t ∈ xs.foldl pushUniqueTarget acc ↔ t ∈ acc ∨ t ∈ xs := by
  rw [← Array.foldl_toList]
  have hlist : ∀ (l : List Target) (a : Array Target),
      t ∈ l.foldl pushUniqueTarget a ↔ t ∈ a ∨ t ∈ l := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x rest ih =>
      intro a
      simp only [List.foldl_cons, ih, mem_pushUniqueTarget_oc, List.mem_cons]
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

/-- CR 105.2a–c / 115.1: `legalTargetsForDomainLeaf` for a battlefield
`.colorCount op n` target domain enumerates **exactly** the targetable
on-battlefield permanents whose evaluated Layer-5 color count satisfies `op`
against `n` (both soundness and completeness). -/
theorem legalTargetsForDomainLeaf_battlefield_colorCount_mem (g : Game) (caster : PlayerId)
    (sourceId selfStackId : Option ObjectId) (env : EvalEnv)
    (op : CmpOp) (n : Nat) (t : Target) :
    t ∈ g.legalTargetsForDomainLeaf caster
        (.object .battlefield (.colorCount op n)) sourceId selfStackId env ↔
      ∃ o ∈ g.battlefield,
        o.isOnBattlefield = true ∧
        op.eval (Int.ofNat ((EvalExpr.boardState g env).colors o).count) (Int.ofNat n) = true ∧
        g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  unfold legalTargetsForDomainLeaf ZoneSetSpec.battlefield
  dsimp only
  change t ∈ (#[ZoneKind.battlefield].foldl _ #[]) ↔ _
  rw [← Array.foldl_toList]
  change t ∈ ([ZoneKind.battlefield].foldl _ #[]) ↔ _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [mem_foldl_pushUniqueTarget_oc]
  simp only [Array.not_mem_empty, false_or]
  unfold legalPermanentTargets
  simp only [Array.mem_map, Array.mem_filter, Bool.and_eq_true, Bool.and_true]
  constructor
  · rintro ⟨o, ⟨hbf, ⟨hon, hpred⟩, hcan⟩, rfl⟩
    have hev : EvalExpr.evalObjectPred g env (.live o) (.colorCount op n) =
        op.eval (Int.ofNat ((EvalExpr.boardState g env).colors o).count) (Int.ofNat n) :=
      evalObjectPredFuel_colorCount_live_oc g env o op n 4095
    rw [hev] at hpred
    exact ⟨o, hbf, hon, hpred, hcan, rfl⟩
  · rintro ⟨o, hbf, hon, hcmp, hcan, rfl⟩
    refine ⟨o, ⟨hbf, ⟨hon, ?_⟩, hcan⟩, rfl⟩
    have hev : EvalExpr.evalObjectPred g env (.live o) (.colorCount op n) =
        op.eval (Int.ofNat ((EvalExpr.boardState g env).colors o).count) (Int.ofNat n) :=
      evalObjectPredFuel_colorCount_live_oc g env o op n 4095
    rw [hev]
    exact hcmp

/-- CR 105.2c / 115.1: `legalTargetsForDomainLeaf` for `TargetDomain.colorlessNonland`
enumerates **exactly** the targetable on-battlefield colorless nonland permanents
(both soundness and completeness; never lands, monocolored, or multicolored
permanents). -/
theorem legalTargetsForDomainLeaf_colorlessNonland_mem (g : Game) (caster : PlayerId)
    (sourceId selfStackId : Option ObjectId) (env : EvalEnv) (t : Target) :
    t ∈ g.legalTargetsForDomainLeaf caster
        TargetDomain.colorlessNonland sourceId selfStackId env ↔
      ∃ o ∈ g.battlefield,
        o.isOnBattlefield = true ∧
        ((EvalExpr.boardState g env).colors o).isColorless = true ∧
        (EvalExpr.boardState g env).isLand o = false ∧
        g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  unfold TargetDomain.colorlessNonland legalTargetsForDomainLeaf ZoneSetSpec.battlefield
  dsimp only
  change t ∈ (#[ZoneKind.battlefield].foldl _ #[]) ↔ _
  rw [← Array.foldl_toList]
  change t ∈ ([ZoneKind.battlefield].foldl _ #[]) ↔ _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [mem_foldl_pushUniqueTarget_oc]
  simp only [Array.not_mem_empty, false_or]
  unfold legalPermanentTargets
  simp only [Array.mem_map, Array.mem_filter, Bool.and_eq_true, Bool.and_true]
  constructor
  · rintro ⟨o, ⟨hbf, ⟨hon, hpred⟩, hcan⟩, rfl⟩
    have hev : EvalExpr.evalObjectPred g env (.live o) (.all #[.colorCount .eq 0, .not (.hasType .land)]) =
        (((EvalExpr.boardState g env).colors o).isColorless && !(EvalExpr.boardState g env).isLand o) :=
      evalObjectPredFuel_colorlessNonland_live_oc g env o 4093
    rw [hev, Bool.and_eq_true, Bool.not_eq_true'] at hpred
    exact ⟨o, hbf, hon, hpred.1, hpred.2, hcan, rfl⟩
  · rintro ⟨o, hbf, hon, hcl, hnotLand, hcan, rfl⟩
    refine ⟨o, ⟨hbf, ⟨hon, ?_⟩, hcan⟩, rfl⟩
    have hev : EvalExpr.evalObjectPred g env (.live o) (.all #[.colorCount .eq 0, .not (.hasType .land)]) =
        (((EvalExpr.boardState g env).colors o).isColorless && !(EvalExpr.boardState g env).isLand o) :=
      evalObjectPredFuel_colorlessNonland_live_oc g env o 4093
    rw [hev, hcl, hnotLand]
    rfl

/-- CR 105.2c / 702.16: Protection from colorless matches `src` if and only if
`(g.colors src).isColorless = true`. -/
theorem matchesProtectionQuality_colorless_iff (g : Game) (holder src : GameObject)
    (youOverride? : Option PlayerId := none) :
    g.matchesProtectionQuality holder src .colorless youOverride? = (g.colors src).isColorless := rfl

/-- CR 105.2 / 702.16: Protection from all colors matches `src` if and only if
`src` is colored (`!(g.colors src).isColorless`, i.e., monocolored or multicolored;
never colorless). -/
theorem matchesProtectionQuality_allColors_iff (g : Game) (holder src : GameObject)
    (youOverride? : Option PlayerId := none) :
    g.matchesProtectionQuality holder src .allColors youOverride? = !(g.colors src).isColorless := rfl

/-- CR 105.2c / 702.16: Protection from any specific color `c` NEVER matches a
colorless source. -/
theorem matchesProtectionQuality_color_literal_false_of_colorless (g : Game)
    (holder src : GameObject) (c : Color) (youOverride? : Option PlayerId := none)
    (hcl : (g.colors src).isColorless = true) :
    g.matchesProtectionQuality holder src (.color (.literal c)) youOverride? = false := by
  unfold matchesProtectionQuality
  exact (ColorSet.isColorless_iff_forall_not_contains _).mp hcl c

/-- CR 105.2c / 702.16: For every source `src`, protection from colorless and
protection from all colors are exact logical complements. -/
theorem matchesProtectionQuality_colorless_iff_not_allColors (g : Game)
    (holder src : GameObject) (youOverride? : Option PlayerId := none) :
    g.matchesProtectionQuality holder src .colorless youOverride? =
      !(g.matchesProtectionQuality holder src .allColors youOverride?) := by
  simp [matchesProtectionQuality]

/-- CR 105.2b / 702.11d: Hexproof from multicolored (`QualityFilter.multicolored`)
matches `src` if and only if `(g.colors src).isMulticolored = true` (excluding
colorless and monocolored sources). -/
theorem matchesQualityFilter_multicolored_iff (g : Game) (holder src : GameObject)
    (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src .multicolored youOverride? = (g.colors src).isMulticolored := rfl

/-- CR 105.2 / 702.11d: `QualityFilter.allColors` matches `src` if and only if
`!(g.colors src).isColorless`. -/
theorem matchesQualityFilter_allColors_iff (g : Game) (holder src : GameObject)
    (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src .allColors youOverride? = !(g.colors src).isColorless := rfl

/-- CR 105.2c / 702.11d: `QualityFilter.eachOfItsColors` matches `src` if and
only if `(g.colors holder).sharesColor (g.colors src) = true`. -/
theorem matchesQualityFilter_eachOfItsColors_iff_sharesColor (g : Game)
    (holder src : GameObject) (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src .eachOfItsColors youOverride? =
      (g.colors holder).sharesColor (g.colors src) := by
  unfold matchesQualityFilter
  exact (ColorSet.sharesColor_eq_any (g.colors holder) (g.colors src)).symm

/-- CR 105.2c / 702.11d: When `holder` is colorless, `QualityFilter.eachOfItsColors`
never matches any source (not even another colorless source). -/
theorem matchesQualityFilter_eachOfItsColors_false_of_colorless_holder (g : Game)
    (holder src : GameObject) (youOverride? : Option PlayerId := none)
    (hcl : (g.colors holder).isColorless = true) :
    g.matchesQualityFilter holder src .eachOfItsColors youOverride? = false := by
  rw [matchesQualityFilter_eachOfItsColors_iff_sharesColor g holder src youOverride?]
  exact ColorSet.sharesColor_of_isColorless_left hcl _

/-- CR 105.2c / 702.11d: When `src` is colorless, `QualityFilter.eachOfItsColors`
never matches. -/
theorem matchesQualityFilter_eachOfItsColors_false_of_colorless_src (g : Game)
    (holder src : GameObject) (youOverride? : Option PlayerId := none)
    (hcl : (g.colors src).isColorless = true) :
    g.matchesQualityFilter holder src .eachOfItsColors youOverride? = false := by
  rw [matchesQualityFilter_eachOfItsColors_iff_sharesColor g holder src youOverride?]
  exact ColorSet.sharesColor_of_isColorless_right _ hcl

/-- CR 105.2c / 702.13b: A nonartifact colorless creature cannot block any
attacker with Intimidate (even a colorless attacker, since colorless shares no
color with anything). -/
theorem canBlock_intimidate_false_of_colorless_nonartifact_blocker (g : Game)
    (blocker attacker : GameObject)
    (hint : g.hasIntimidate attacker = true)
    (hnonart : g.isArtifact blocker = false)
    (hcl : (g.colors blocker).isColorless = true) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  have hsh : (g.colors blocker).sharesColor (g.colors attacker) = false :=
    ColorSet.sharesColor_of_isColorless_left hcl _
  simp [hint, hnonart, hsh]

/-- CR 105.2c / 702.13b: A colorless attacker with Intimidate cannot be blocked
by any nonartifact creature (regardless of the blocker's colors). -/
theorem canBlock_intimidate_false_of_colorless_attacker_nonartifact_blocker (g : Game)
    (blocker attacker : GameObject)
    (hint : g.hasIntimidate attacker = true)
    (hnonart : g.isArtifact blocker = false)
    (hcl : (g.colors attacker).isColorless = true) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  have hsh : (g.colors blocker).sharesColor (g.colors attacker) = false :=
    ColorSet.sharesColor_of_isColorless_right _ hcl
  simp [hint, hnonart, hsh]

end Game

/-! ### 6. Runtime Mana Spending Restrictions (CR 105.2a–c / 106.6) -/

namespace ManaObjectPred

/-- CR 105.2c / 106.6: `ManaObjectPred.isColorless.satisfies` returns `isColorless`. -/
theorem satisfies_isColorless_iff (types : Array CardType) (supertypes : Array Supertype)
    (subtypes : Array CardSubtype) (isCommander : Bool) (manaValue : Nat)
    (hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown isMulticolored : Bool)
    (colors : ColorSet) :
    ManaObjectPred.isColorless.satisfies types supertypes subtypes isCommander manaValue
      hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored colors = isColorless := rfl

/-- CR 105.2b / 106.6: `ManaObjectPred.isMulticolored.satisfies` returns `isMulticolored`. -/
theorem satisfies_isMulticolored_iff (types : Array CardType) (supertypes : Array Supertype)
    (subtypes : Array CardSubtype) (isCommander : Bool) (manaValue : Nat)
    (hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown isMulticolored : Bool)
    (colors : ColorSet) :
    ManaObjectPred.isMulticolored.satisfies types supertypes subtypes isCommander manaValue
      hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored colors = isMulticolored := rfl

/-- CR 105.2a / 106.6: When `isColorless = colors.isColorless` and
`isMulticolored = colors.isMulticolored`, `ManaObjectPred.isMonocoloredOfColor c`
holds if and only if `colors = ColorSet.singleton c`. -/
theorem satisfies_isMonocoloredOfColor_iff (c : Color) (types : Array CardType)
    (supertypes : Array Supertype) (subtypes : Array CardSubtype)
    (isCommander : Bool) (manaValue : Nat)
    (hasXInManaCost hasFreerunning hasDevoid notOwnedByCaster isFaceDown : Bool)
    (colors : ColorSet) :
    (ManaObjectPred.isMonocoloredOfColor c).satisfies types supertypes subtypes isCommander
      manaValue hasXInManaCost colors.isColorless hasFreerunning hasDevoid notOwnedByCaster
      isFaceDown colors.isMulticolored colors = true ↔
      colors = ColorSet.singleton c := by
  unfold satisfies
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  · rintro rfl
    have hcl : (ColorSet.singleton c).isColorless = false := ColorSet.singleton_isColorless_false c
    have hmu : (ColorSet.singleton c).isMulticolored = false :=
      ColorSet.isMonocolored_not_multicolored _ (ColorSet.singleton_monocolored c)
    simp [hcl, hmu]

/-- CR 105.2a–c / 106.6: For any coherent `colors : ColorSet`, the three mana
spending predicates `.isColorless`, `.isMonocoloredOfColor c`, and `.isMulticolored`
are pairwise mutually exclusive. -/
theorem satisfies_color_classes_exclusive (c : Color) (types : Array CardType)
    (supertypes : Array Supertype) (subtypes : Array CardSubtype)
    (isCommander : Bool) (manaValue : Nat)
    (hasXInManaCost hasFreerunning hasDevoid notOwnedByCaster isFaceDown : Bool)
    (colors : ColorSet) :
    let eval (p : ManaObjectPred) :=
      p.satisfies types supertypes subtypes isCommander manaValue hasXInManaCost
        colors.isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
        colors.isMulticolored colors
    ¬(eval .isColorless = true ∧ eval (.isMonocoloredOfColor c) = true) ∧
    ¬(eval .isColorless = true ∧ eval .isMulticolored = true) ∧
    ¬(eval (.isMonocoloredOfColor c) = true ∧ eval .isMulticolored = true) := by
  intro eval
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hcl, hm⟩
    dsimp only [eval] at hcl hm
    have heq := (satisfies_isMonocoloredOfColor_iff c types supertypes subtypes isCommander
      manaValue hasXInManaCost hasFreerunning hasDevoid notOwnedByCaster isFaceDown colors).mp hm
    rw [heq, ColorSet.singleton_isColorless_false] at hcl; cases hcl
  · rintro ⟨hcl, hmu⟩
    dsimp only [eval] at hcl hmu
    have hf := ColorSet.isColorless_not_multicolored colors hcl
    rw [hf] at hmu; cases hmu
  · rintro ⟨hm, hmu⟩
    dsimp only [eval] at hm hmu
    have heq := (satisfies_isMonocoloredOfColor_iff c types supertypes subtypes isCommander
      manaValue hasXInManaCost hasFreerunning hasDevoid notOwnedByCaster isFaceDown colors).mp hm
    have hf := ColorSet.isMonocolored_not_multicolored (ColorSet.singleton c) (ColorSet.singleton_monocolored c)
    rw [heq, hf] at hmu; cases hmu

-- Note: Rejection of colorless and multicolored spells by `isMonocoloredOfColor c`
-- is already proved in `Proofs/RulesChooseColor.lean`
-- (`ManaObjectPred.satisfies_monocoloredOfColor_colorless_false`,
-- `ManaObjectPred.satisfies_monocoloredOfColor_multicolored_false`).

end ManaObjectPred

namespace ManaSpendRestriction

/-- CR 105.2c / 106.6: `.onlyForSpells .isColorless` allows `s` iff `s` is a
colorless spell. -/
theorem allows_onlyForSpells_isColorless_iff (rs : Array SpellRiderSpec) (s : ManaSpend) :
    (ManaSpendRestriction.onlyForSpells .isColorless rs).allows s = (s.spell && s.spellIsColorless) := rfl

/-- CR 105.2b / 106.6: `.onlyForSpells .isMulticolored` allows `s` iff `s` is a
multicolored spell. -/
theorem allows_onlyForSpells_isMulticolored_iff (rs : Array SpellRiderSpec) (s : ManaSpend) :
    (ManaSpendRestriction.onlyForSpells .isMulticolored rs).allows s = (s.spell && s.spellIsMulticolored) := rfl

/-- CR 105.2a / 106.6: `.onlyForSpells (.isMonocoloredOfColor c)` allows a
coherent spell `s` iff `s.spell = true` and `s.spellColors = ColorSet.singleton c`. -/
theorem allows_onlyForSpells_isMonocoloredOfColor_iff (c : Color) (rs : Array SpellRiderSpec)
    (s : ManaSpend)
    (hcl : s.spellIsColorless = s.spellColors.isColorless)
    (hmu : s.spellIsMulticolored = s.spellColors.isMulticolored) :
    (ManaSpendRestriction.onlyForSpells (.isMonocoloredOfColor c) rs).allows s = true ↔
      s.spell = true ∧ s.spellColors = ColorSet.singleton c := by
  unfold allows
  rw [hcl, hmu, Bool.and_eq_true, ManaObjectPred.satisfies_isMonocoloredOfColor_iff]

end ManaSpendRestriction

namespace Game

/-- Helper: `withSpendAsAnyColor` preserves all spell/ability color fields of `ManaSpend`. -/
private theorem withSpendAsAnyColor_preserves_color_fields (g : Game) (p : PlayerId)
    (spend : ManaSpend) (forSource? : Option ObjectId) :
    let out := g.withSpendAsAnyColor p spend forSource?
    out.spell = spend.spell ∧
    out.unlockDoor = spend.unlockDoor ∧
    out.turnFaceUp = spend.turnFaceUp ∧
    out.spellIsColorless = spend.spellIsColorless ∧
    out.spellIsMulticolored = spend.spellIsMulticolored ∧
    out.spellColors = spend.spellColors ∧
    out.abilitySourceIsColorless = spend.abilitySourceIsColorless ∧
    out.abilitySourceOnBattlefield = spend.abilitySourceOnBattlefield := by
  unfold withSpendAsAnyColor
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 105.2a–c / 106.6: For a proposed spell `prop` with live stack object `o`,
`Game.proposedManaSpend` populates `spellIsColorless`, `spellIsMulticolored`,
and `spellColors` directly from Layer-5 `g.colors o`. -/
theorem proposedManaSpend_spell_color_fields (g : Game) (prop : ProposedSpell) (o : GameObject)
    (hkind : prop.kind = .spell) (hfind : g.findObject? prop.spellId = some o) :
    let sp := g.proposedManaSpend prop
    sp.spell = true ∧
    sp.spellIsColorless = (g.colors o).isColorless ∧
    sp.spellIsMulticolored = (g.colors o).isMulticolored ∧
    sp.spellColors = g.colors o := by
  unfold proposedManaSpend
  rw [hkind, hfind]
  dsimp only
  have hp := withSpendAsAnyColor_preserves_color_fields g prop.caster
    { spell := true, fromHand := prop.original.zone == .hand prop.caster
      castFromZone := some prop.original.zone.kind
      supertypes := g.supertypes o
      types := g.types o
      subtypes := g.subtypes o
      isCommander := o.isCommander || prop.original.isCommander
      manaValue := g.objectManaValue o
      spellNotOwnedByCaster := o.owner != prop.caster
      spellIsColorless := (g.colors o).isColorless
      spellIsMulticolored := (g.colors o).count ≥ 2
      spellColors := g.colors o
      spellHasDevoid := KeywordAbility.hasDevoid (g.currentKeywords o)
      spellHasFreerunning := !(g.freerunningCosts o).isEmpty
      spellIsFaceDown := o.status.faceDown || prop.morphAnnounced
      hasXInManaCost := (g.baseCard o).manaCost.containsX
      costContainsX := (g.baseCard o).manaCost.containsX || prop.cost.containsX
      spendAsAnyType :=
        prop.origPerm.any (·.anyMana) ||
          (prop.origPerm.isNone && prop.original.zone == .exile &&
            (g.exiledBySourcePlayPermission? prop.caster prop.original).any (·.anyMana)) ||
          g.playerCanSpendAnyTypeManaForSpell prop.caster
            { prop.original with controller := some prop.caster } (g.baseCard o) }
    none
  exact ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩

/-- CR 105.2c / 106.6: Runtime `Game.restrictionAllowsProposed` for
`.onlyForSpells .isColorless` allows a proposed spell `o` iff `(g.colors o).isColorless = true`. -/
theorem restrictionAllowsProposed_onlyForSpells_isColorless_iff (g : Game)
    (prop : ProposedSpell) (o : GameObject) (rs : Array SpellRiderSpec)
    (hkind : prop.kind = .spell) (hfind : g.findObject? prop.spellId = some o) :
    g.restrictionAllowsProposed (some (.onlyForSpells .isColorless rs)) prop =
      (g.colors o).isColorless := by
  unfold restrictionAllowsProposed
  dsimp only
  rw [ManaSpendRestriction.allows_onlyForSpells_isColorless_iff]
  have hf := proposedManaSpend_spell_color_fields g prop o hkind hfind
  rw [hf.1, hf.2.1]; rfl

/-- CR 105.2b / 106.6: Runtime `Game.restrictionAllowsProposed` for
`.onlyForSpells .isMulticolored` allows a proposed spell `o` iff `(g.colors o).isMulticolored = true`. -/
theorem restrictionAllowsProposed_onlyForSpells_isMulticolored_iff (g : Game)
    (prop : ProposedSpell) (o : GameObject) (rs : Array SpellRiderSpec)
    (hkind : prop.kind = .spell) (hfind : g.findObject? prop.spellId = some o) :
    g.restrictionAllowsProposed (some (.onlyForSpells .isMulticolored rs)) prop =
      (g.colors o).isMulticolored := by
  unfold restrictionAllowsProposed
  dsimp only
  rw [ManaSpendRestriction.allows_onlyForSpells_isMulticolored_iff]
  have hf := proposedManaSpend_spell_color_fields g prop o hkind hfind
  rw [hf.1, hf.2.2.1]; rfl

/-- CR 105.2a / 106.6: Runtime `Game.restrictionAllowsProposed` for
`.onlyForSpells (.isMonocoloredOfColor c)` allows a proposed spell `o` iff
`g.colors o = ColorSet.singleton c` (rejecting colorless and multicolored spells). -/
theorem restrictionAllowsProposed_onlyForSpells_isMonocoloredOfColor_iff (g : Game)
    (prop : ProposedSpell) (o : GameObject) (c : Color) (rs : Array SpellRiderSpec)
    (hkind : prop.kind = .spell) (hfind : g.findObject? prop.spellId = some o) :
    g.restrictionAllowsProposed (some (.onlyForSpells (.isMonocoloredOfColor c) rs)) prop = true ↔
      g.colors o = ColorSet.singleton c := by
  unfold restrictionAllowsProposed
  have hf := proposedManaSpend_spell_color_fields g prop o hkind hfind
  rw [ManaSpendRestriction.allows_onlyForSpells_isMonocoloredOfColor_iff c rs _
    (by rw [hf.2.1, hf.2.2.2]) (by rw [hf.2.2.1, hf.2.2.2])]
  simp [hf.1, hf.2.2.2]

/-- CR 105.2c / 106.6: For an activated ability proposal with source `src`,
`Game.proposedManaSpend` populates `abilitySourceIsColorless` from
`(g.colors src).isColorless`. -/
theorem proposedManaSpend_activatedAbility_sourceIsColorless (g : Game)
    (prop : ProposedSpell) (src : GameObject)
    (hkind : prop.kind = .activatedAbility)
    (hsrc : g.proposedRestrictionSource prop = some src) :
    let sp := g.proposedManaSpend prop
    sp.spell = false ∧
    sp.unlockDoor = false ∧
    sp.turnFaceUp = false ∧
    sp.abilitySourceIsColorless = (g.colors src).isColorless := by
  unfold proposedManaSpend
  rw [hkind, hsrc]
  dsimp only
  have hp := withSpendAsAnyColor_preserves_color_fields g prop.caster
    { equip := prop.activation.any (·.isEquip)
      powerUp := prop.activation.any (·.isPowerUp)
      abilitySourceTypes := g.types src
      abilitySourceSupertypes := g.supertypes src
      abilitySourceSubtypes := g.subtypes src
      abilitySourceIsColorless := (g.colors src).isColorless
      abilitySourceOnBattlefield := src.isOnBattlefield
      costContainsX := prop.activation.any (·.cost.mana.containsX) || prop.cost.containsX
      onlyManaColor? := if prop.activation.any (·.spendOnlyChosenColor) then some src.status.chosenColor else none
      spendAsAnyColor := prop.activation.any (·.spendManaAsAnyColor) }
    prop.sourceId
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.2.2.1⟩

/-- CR 105.2c / 106.6: Runtime `Game.restrictionAllowsProposed` for
`.onlyForAbilities (.sourceMatches .isColorless false)` allows an activated
ability of `src` iff `(g.colors src).isColorless = true`. -/
theorem restrictionAllowsProposed_onlyForAbilities_isColorless_iff (g : Game)
    (prop : ProposedSpell) (src : GameObject)
    (hkind : prop.kind = .activatedAbility)
    (hsrc : g.proposedRestrictionSource prop = some src) :
    g.restrictionAllowsProposed (some (.onlyForAbilities (.sourceMatches .isColorless false))) prop =
      (g.colors src).isColorless := by
  unfold restrictionAllowsProposed ManaSpendRestriction.allows ManaAbilityPred.satisfies
  have hf := proposedManaSpend_activatedAbility_sourceIsColorless g prop src hkind hsrc
  simp [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, ManaObjectPred.satisfies]

/-! ### 7. Concrete End-to-End Non-Vacuity Witnesses (CR 105.2 / 105.2a–c) -/

private def ocColorlessArtifactCard : CardDef :=
  { name := "Sol Ring Witness"
    manaCost := ManaCost.ofGeneric 1
    types := #[.artifact] }

private def ocDevoidCreatureCard : CardDef :=
  { name := "Devoid Witness"
    manaCost := ManaCost.ofGenericAndColor 1 .red
    types := #[.creature]
    keywords := #[.simple (.mechanic .devoid)] }

private def ocMonoRedCreatureCard : CardDef :=
  { name := "Mono Red Witness"
    manaCost := ManaCost.ofColor .red
    types := #[.creature] }

private def ocAzoriusCreatureCard : CardDef :=
  { name := "Azorius Witness"
    manaCost := ManaCost.ofColors [.white, .blue]
    types := #[.creature] }

private def ocBorosCreatureCard : CardDef :=
  { name := "Boros Witness"
    manaCost := ManaCost.ofColors [.red, .white]
    types := #[.creature] }

private def ocFiveColorCreatureCard : CardDef :=
  { name := "WUBRG Witness"
    manaCost := ManaCost.ofColors Color.all
    types := #[.creature] }

private def ocLandCard : CardDef :=
  { name := "Wastes Witness"
    manaCost := ManaCost.empty
    types := #[.land] }

private def ocCdaAllColorsCard : CardDef :=
  { name := "Transguild CDA Witness"
    manaCost := ManaCost.ofGeneric 4
    types := #[.creature]
    staticAbilities := #[.characteristicDefining (.setColors (ColorSet.ofList Color.all))] }

private theorem ocColorlessArtifactCard_colors :
    ocColorlessArtifactCard.colors = ColorSet.empty := by
  unfold CardDef.colors ocColorlessArtifactCard KeywordAbility.hasDevoid KeywordAbility.hasSimple
  simp only [Array.contains, ← Array.any_toList, List.any_nil, Bool.false_eq_true, ↓reduceIte,
    ManaCost.colors, ManaCost.ofGeneric, ManaSymbol.colorContribution]
  rfl

private theorem ocDevoidCreatureCard_colors :
    ocDevoidCreatureCard.colors = ColorSet.empty := by
  unfold CardDef.colors ocDevoidCreatureCard KeywordAbility.hasDevoid KeywordAbility.hasSimple
  have hdev : (#[KeywordAbility.simple (.mechanic .devoid)] : Array KeywordAbility).contains
      (.simple (.mechanic .devoid)) = true := by
    rw [Array.contains, ← Array.any_toList]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rfl
  simp only [hdev, ↓reduceIte]
  rfl

private theorem ocMonoRedCreatureCard_colors :
    ocMonoRedCreatureCard.colors = ColorSet.singleton .red := by
  unfold CardDef.colors ocMonoRedCreatureCard KeywordAbility.hasDevoid KeywordAbility.hasSimple
  simp only [Array.contains, ← Array.any_toList, List.any_nil, Bool.false_eq_true, ↓reduceIte,
    ManaCost.colors, ManaCost.ofColor, ManaSymbol.colorContribution]
  rfl

private theorem ocAzoriusCreatureCard_colors :
    ocAzoriusCreatureCard.colors = ColorSet.ofList [.white, .blue] := by
  unfold CardDef.colors ocAzoriusCreatureCard KeywordAbility.hasDevoid KeywordAbility.hasSimple
  simp only [Array.contains, ← Array.any_toList, List.any_nil, Bool.false_eq_true, ↓reduceIte]
  change (ManaCost.ofColors [.white, .blue]).colors = ColorSet.ofList [.white, .blue]
  unfold ManaCost.ofColors ManaCost.colors
  rw [← Array.foldl_toList, Array.toList_map]
  rfl

private theorem ocBorosCreatureCard_colors :
    ocBorosCreatureCard.colors = ColorSet.ofList [.red, .white] := by
  unfold CardDef.colors ocBorosCreatureCard KeywordAbility.hasDevoid KeywordAbility.hasSimple
  simp only [Array.contains, ← Array.any_toList, List.any_nil, Bool.false_eq_true, ↓reduceIte]
  change (ManaCost.ofColors [.red, .white]).colors = ColorSet.ofList [.red, .white]
  unfold ManaCost.ofColors ManaCost.colors
  rw [← Array.foldl_toList, Array.toList_map]
  rfl

private theorem ocFiveColorCreatureCard_colors :
    ocFiveColorCreatureCard.colors = ColorSet.ofList Color.all := by
  unfold CardDef.colors ocFiveColorCreatureCard KeywordAbility.hasDevoid KeywordAbility.hasSimple
  simp only [Array.contains, ← Array.any_toList, List.any_nil, Bool.false_eq_true, ↓reduceIte]
  change (ManaCost.ofColors Color.all).colors = ColorSet.ofList Color.all
  exact ManaCost.colors_ofColors_all

private theorem ocLandCard_colors :
    ocLandCard.colors = ColorSet.empty := by
  unfold CardDef.colors ocLandCard KeywordAbility.hasDevoid KeywordAbility.hasSimple
  simp only [Array.contains, ← Array.any_toList, List.any_nil, Bool.false_eq_true, ↓reduceIte,
    ManaCost.colors, ManaCost.empty]
  rfl

private def ocMkObj (id : Nat) (card : CardDef) (z : Zone) (faceDown : Bool := false) : GameObject :=
  { id := ⟨id⟩, printed := card, owner := ⟨0⟩, controller := some ⟨0⟩, zone := z,
    status := { faceDown := faceDown } }

private def ocMkGame (objs : Array GameObject) : Game :=
  { players := #[{ id := ⟨0⟩, name := "Alice" }, { id := ⟨1⟩, name := "Bob" }]
    objects := objs
    nextObjectId := objs.size + 1
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .precombatMain }

private theorem ocMkGame_cmd_empty (objs : Array GameObject)
    (hne : objs.size ≠ 0)
    (hnoCmd : ∀ x ∈ objs, x.zone.kind ≠ .command) :
    (ocMkGame objs).zoneObjects .command = #[] := by
  unfold Game.zoneObjects
  have hne0 : (0 == objs.size) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
  change (if (0 == objs.size) = true then _ else objs.filter (·.zone.kind == .command)) = #[]
  rw [hne0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← Array.toList_inj, Array.toList_filter, List.filter_eq_nil_iff]
  intro x hx
  simp only [Bool.not_eq_true]
  cases hzk : x.zone.kind <;> first | rfl | exact absurd hzk (hnoCmd x (Array.mem_def.mpr hx))

private theorem ocMkGame_findObject?_at (objs : Array GameObject) (k : Nat)
    (hk : k < objs.size)
    (hprev : ∀ j (hj : j < k), (objs[j]'(Nat.lt_trans hj hk)).id ≠ objs[k].id) :
    (ocMkGame objs).findObject? objs[k].id = some objs[k] := by
  unfold Game.findObject? Game.findObjectIdx?
  have hne0 : (0 == objs.size) = false := by
    have hsz : objs.size ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
    exact beq_eq_false_iff_ne.mpr (Ne.symm hsz)
  change (match if (0 == objs.size) = true then _ else objs.findIdx? (·.id == objs[k].id) with
    | some idx => objs[idx]? | none => none) = some objs[k]
  rw [hne0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hidx : objs.findIdx? (·.id == objs[k].id) = some k := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hk, by simp, fun j hj => ?_⟩
    simp [hprev j hj]
  rw [hidx]
  simp [hk]

private theorem ocMkGame_battlefield_clean (objs : Array GameObject)
    (hne : objs.size ≠ 0)
    (hnoStatic : ∀ x ∈ objs, x.printed.staticAbilities = #[])
    (hnoRooms : ∀ x ∈ objs, x.printed.isRoomCard = false) :
    ∀ src ∈ (ocMkGame objs).battlefield,
      src.status.faceDown = true ∨
        ((ocMkGame objs).fastBaseCard (ocMkGame objs).layerSummary.hasCopy src).staticAbilities.isEmpty = true := by
  intro src hsrc
  have hmem : src ∈ objs := by
    unfold Game.battlefield Game.zoneObjects at hsrc
    have hne0 : (0 == objs.size) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
    change src ∈ (if (0 == objs.size) = true then _ else objs.filter (·.zone.kind == .battlefield)).filter
      (!·.status.phasedOut) at hsrc
    rw [hne0] at hsrc
    simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_filter] at hsrc
    exact hsrc.1.1
  cases hfd : src.status.faceDown with
  | true => exact Or.inl rfl
  | false =>
    right
    unfold Game.fastBaseCard
    have hhasCopy : (ocMkGame objs).layerSummary.hasCopy = false := rfl
    rw [hhasCopy, hfd, hnoRooms src hmem]
    simp [hnoStatic src hmem]

private theorem ocMkGame_baseCard_clean (objs : Array GameObject) (o : GameObject)
    (hfd : o.status.faceDown = false) (hlki : o.isLkiSnapshot = false)
    (hnoRoom : o.printed.isRoomCard = false) :
    (ocMkGame objs).baseCard o = o.printed := by
  unfold Game.baseCard Game.copiableValues Game.unmaskedCopiableValues
    Game.isFaceDownMasked Game.isFaceDownExiled
  have hhasCopy : (ocMkGame objs).layerSummary.hasCopy = false := rfl
  simp [hfd, hlki, hnoRoom, hhasCopy]

private theorem ocMkGame_colors_clean (objs : Array GameObject) (o : GameObject)
    (hne : objs.size ≠ 0)
    (hfd : o.status.faceDown = false) (hlki : o.isLkiSnapshot = false)
    (hnoRoom : o.printed.isRoomCard = false) (hoStatic : o.printed.staticAbilities = #[])
    (hnoStatic : ∀ x ∈ objs, x.printed.staticAbilities = #[])
    (hnoRooms : ∀ x ∈ objs, x.printed.isRoomCard = false)
    (hnoCmd : ∀ x ∈ objs, x.zone.kind ≠ .command) :
    (ocMkGame objs).colors o = o.printed.colors :=
  Game.colors_clean_eq_printed (ocMkGame objs) o hlki
    (by simp [Game.isFaceDownMasked, hfd])
    (by simp [Game.isFaceDownExiled, hfd])
    (ocMkGame_baseCard_clean objs o hfd hlki hnoRoom)
    (by rw [hoStatic]; simp)
    rfl
    (ocMkGame_battlefield_clean objs hne hnoStatic hnoRooms)
    (by rw [ocMkGame_cmd_empty objs hne hnoCmd]; simp)

private theorem ocMkGame_colors_faceDown (objs : Array GameObject) (o : GameObject)
    (hne : objs.size ≠ 0)
    (hfd : Game.isFaceDownMasked o = true) (hlki : o.isLkiSnapshot = false)
    (hnoStatic : ∀ x ∈ objs, x.printed.staticAbilities = #[])
    (hnoRooms : ∀ x ∈ objs, x.printed.isRoomCard = false)
    (hnoCmd : ∀ x ∈ objs, x.zone.kind ≠ .command) :
    (ocMkGame objs).colors o = ColorSet.empty :=
  (ColorSet.isColorless_iff_eq_empty _).mp
    (Game.colors_faceDown_noL5_isColorless (ocMkGame objs) o hlki (Or.inl hfd) rfl
      (ocMkGame_battlefield_clean objs hne hnoStatic hnoRooms)
      (by rw [ocMkGame_cmd_empty objs hne hnoCmd]; simp)).1

private theorem forIn_push_live_oc (xs : Array GameObject) (acc : Array ObjectView) :
    Id.run (ForIn.forIn xs acc (fun o r => pure (ForInStep.yield (r.push (.live o))))) =
      acc ++ xs.map ObjectView.live := by
  rw [← Array.forIn_toList]
  suffices ∀ (l : List GameObject) (a : Array ObjectView),
      Id.run (ForIn.forIn l a (fun o r => pure (ForInStep.yield (r.push (.live o))))) =
        a ++ (l.map ObjectView.live).toArray by
    have h := this xs.toList acc
    rw [h]
    apply Array.ext'
    simp [Array.toList_append, Array.toList_map]
  intro l
  induction l with
  | nil => intro a; simp
  | cons x rest ih =>
    intro a
    rw [forIn_list_cons_id_oc]
    change Id.run (ForIn.forIn rest (a.push (.live x)) (fun o r => pure (ForInStep.yield (r.push (.live o))))) = _
    rw [ih (a.push (.live x))]
    apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, List.map_cons,
      List.append_assoc, List.cons_append, List.nil_append]

private theorem evalObjectsFuel_inZones_battlefield_oc (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (pred : ObjectPred) (fuel : Nat)
    (hok : ∀ o, ops.ok o = true)
    (hnoLb : env.lookBackState? = none)
    (hnoLki : env.lkiObjects = #[])
    (hnoPh : EvalExpr.predMentionsPhasedOut pred = false)
    (hnoAtt : EvalExpr.attachedToHostExprs pred = #[])
    (hnoHoist : EvalExpr.predHasHoistableRefs pred = false) :
    EvalExpr.evalObjectsFuel ops g env (.inZones .battlefield pred) (fuel + 2) =
      (g.battlefield.map ObjectView.live).filter (fun v =>
        EvalExpr.evalObjectPredFuel ops g env v pred {} fuel) := by
  have hbd : EvalExpr.boardState g env = g := by
    unfold EvalExpr.boardState; rw [hnoLb]; rfl
  have hconBf : (#[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by
    rw [Array.contains, ← Array.any_toList]; rfl
  rw [EvalExpr.evalObjectsFuel.eq_def]
  change EvalExpr.evalInZonesFuel ops g env #[ZoneKind.battlefield] false
    ((EvalExpr.boardState g env).players.map (·.id)) pred (fun _ => true) (fuel + 1) = _
  rw [EvalExpr.evalInZonesFuel.eq_def]
  dsimp only
  rw [hbd, hnoPh, hnoAtt, hconBf]
  simp only [Bool.not_false, ↓reduceIte, Array.isEmpty_empty, hnoHoist,
    Bool.and_false, Bool.and_true]
  have hcand :
      EvalExpr.collectInZonesCandidates ops g env #[ZoneKind.battlefield] false
        (g.players.map (·.id)) false #[] #[] = (g.battlefield.map ObjectView.live, false) := by
    unfold EvalExpr.collectInZonesCandidates
    dsimp only
    rw [hnoLki]
    simp only [Array.filter_empty, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Bool.not_false, Bool.true_or, Bool.and_true, Array.any_empty, Array.contains,
      forIn_array_toArray_id_oc, forIn_list_cons_id_oc, forIn_list_nil_id_oc,
      Id.run, Pure.pure, Bind.bind]
    have hloop :
        Id.run (ForIn.forIn g.battlefield (#[] : Array ObjectView) (fun o r =>
          if ops.ok o = true then pure (ForInStep.yield (r.push (.live o)))
          else pure (ForInStep.yield r))) = g.battlefield.map ObjectView.live := by
      have hfn : (fun (o : GameObject) (r : Array ObjectView) =>
          if ops.ok o = true then (pure (ForInStep.yield (r.push (.live o))) : Id _)
          else pure (ForInStep.yield r)) =
        (fun (o : GameObject) (r : Array ObjectView) => pure (ForInStep.yield (r.push (.live o)))) := by
        funext o r
        simp [hok o]
      rw [hfn, forIn_push_live_oc]
      simp
    have hfnBody :
        (fun (o : GameObject) (r : Array ObjectView) =>
          if (ops.ok o && !(o.attachedTo.isNone && false)) = true then
            (pure (ForInStep.yield (r.push (.live o))) : Id _)
          else pure (ForInStep.yield r)) =
        (fun (o : GameObject) (r : Array ObjectView) =>
          if ops.ok o = true then pure (ForInStep.yield (r.push (.live o)))
          else pure (ForInStep.yield r)) := by
      funext o r
      simp
    change (Id.run (ForIn.forIn g.battlefield (#[] : Array ObjectView) (fun o r =>
        if (ops.ok o && !(o.attachedTo.isNone && false)) = true then
          pure (ForInStep.yield (r.push (.live o)))
        else pure (ForInStep.yield r))), false) = _
    rw [hfnBody]
    exact congrArg (·, false) hloop
  rw [hcand]
  dsimp only
  cases hemp : (g.battlefield.map ObjectView.live).isEmpty with
  | true =>
    have hnil : g.battlefield.map ObjectView.live = #[] := Array.isEmpty_iff.mp hemp
    rw [hnil]
    simp
  | false =>
    simp

/-- CR 105.2 / 105.2a–c Concrete Witness 1: End-to-end runtime verification
across colorless artifact, colorless Devoid creature, face-down creature,
monocolored creature, 2-color multicolored creature, and 5-color multicolored
creature checking `Game.colors`, `EvalExpr.evalObjectPred`, top-level public
`EvalExpr.evalValue (.colorCountAmong (.inZones .battlefield ...))`, and
`Game.snapshot`. -/
theorem concrete_cr105_2_classification_and_eval_witness :
    let oArt  := ocMkObj 1 ocColorlessArtifactCard .battlefield
    let oDev  := ocMkObj 2 ocDevoidCreatureCard .battlefield
    let oFd   := ocMkObj 3 ocMonoRedCreatureCard .battlefield true
    let oMono := ocMkObj 4 ocMonoRedCreatureCard .battlefield
    let oDual := ocMkObj 5 ocAzoriusCreatureCard .battlefield
    let oFive := ocMkObj 6 ocFiveColorCreatureCard .battlefield
    let g := ocMkGame #[oArt, oDev, oFd, oMono, oDual, oFive]
    let env : EvalEnv := { controller := ⟨0⟩ }
    let check (o : GameObject) (cl mo mu : Bool) (cnt : Nat) : Bool :=
      let cs := g.colors o
      let snap := g.snapshot o
      cs.isColorless == cl && cs.isMonocolored == mo && cs.isMulticolored == mu && cs.count == cnt &&
      snap.colors == cs &&
      EvalExpr.evalObjectPred g env (.live o) (.colorCount .eq 0) == cl &&
      EvalExpr.evalObjectPred g env (.live o) (.colorCount .eq 1) == mo &&
      EvalExpr.evalObjectPred g env (.live o) (.colorCount .ge 2) == mu
    g.findObject? oArt.id = some oArt ∧
    check oArt  true  false false 0 = true ∧
    check oDev  true  false false 0 = true ∧
    check oFd   true  false false 0 = true ∧
    check oMono false true  false 1 = true ∧
    check oDual false false true  2 = true ∧
    check oFive false false true  5 = true ∧
    EvalExpr.evalValue g env (.colorCountAmong (.inZones .battlefield (.colorCount .eq 0))) = 0 ∧
    EvalExpr.evalValue g env (.colorCountAmong (.inZones .battlefield (.colorCount .eq 1))) = 1 ∧
    EvalExpr.evalValue g env (.colorCountAmong (.inZones .battlefield (.colorCount .ge 2))) = 5 := by
  intro oArt oDev oFd oMono oDual oFive g env check
  have hne : (#[oArt, oDev, oFd, oMono, oDual, oFive] : Array GameObject).size ≠ 0 := by decide
  have hnoS : ∀ x ∈ #[oArt, oDev, oFd, oMono, oDual, oFive], x.printed.staticAbilities = #[] := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hnoR : ∀ x ∈ #[oArt, oDev, oFd, oMono, oDual, oFive], x.printed.isRoomCard = false := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnoC : ∀ x ∈ #[oArt, oDev, oFd, oMono, oDual, oFive], x.zone.kind ≠ .command := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hfArt : g.findObject? oArt.id = some oArt :=
    ocMkGame_findObject?_at #[oArt, oDev, oFd, oMono, oDual, oFive] 0 (by decide) (by omega)
  have hcArt : g.colors oArt = ColorSet.empty := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocColorlessArtifactCard_colors
  have hcDev : g.colors oDev = ColorSet.empty := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocDevoidCreatureCard_colors
  have hcFd : g.colors oFd = ColorSet.empty :=
    ocMkGame_colors_faceDown _ _ hne rfl rfl hnoS hnoR hnoC
  have hcMono : g.colors oMono = ColorSet.singleton .red := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocMonoRedCreatureCard_colors
  have hcDual : g.colors oDual = ColorSet.ofList [.white, .blue] := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocAzoriusCreatureCard_colors
  have hcFive : g.colors oFive = ColorSet.ofList Color.all := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocFiveColorCreatureCard_colors
  have hbfEq : g.battlefield = #[oArt, oDev, oFd, oMono, oDual, oFive] := by
    unfold battlefield zoneObjects
    have hzkBf : (ZoneKind.battlefield == ZoneKind.battlefield) = true := rfl
    simp [g, ocMkGame, oArt, oDev, oFd, oMono, oDual, oFive, ocMkObj, Zone.kind, hzkBf]
  have hvalEq : ∀ (op : CmpOp) (n : Nat),
      EvalExpr.evalValue g env (.colorCountAmong (.inZones .battlefield (.colorCount op n))) =
        Int.ofNat (((#[oArt, oDev, oFd, oMono, oDual, oFive].map ObjectView.live).filter (fun v =>
            EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env v (.colorCount op n) {} 4093)).foldl
          (fun acc v => ColorSet.union acc (EvalExpr.viewColorsWith EvalExpr.fullOps g v))
          ColorSet.empty).count := by
    intro op n
    unfold EvalExpr.evalValue
    rw [EvalExpr.evalValueWith_colorCountAmong]
    have hbd0 : EvalExpr.boardState g env = g := rfl
    rw [hbd0]
    have hobj := evalObjectsFuel_inZones_battlefield_oc EvalExpr.fullOps g env (.colorCount op n) 4093
      (fun _ => rfl) rfl rfl
      (by rw [EvalExpr.predMentionsPhasedOut.eq_def])
      (by rw [EvalExpr.attachedToHostExprs.eq_def])
      (by rw [EvalExpr.predHasHoistableRefs.eq_def])
    rw [hobj, hbfEq]
  have hval0 :
      EvalExpr.evalValue g env (.colorCountAmong (.inZones .battlefield (.colorCount .eq 0))) = 0 := by
    rw [hvalEq, ← Array.foldl_toList, Array.toList_filter, Array.toList_map, List.toList_toArray]
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
      evalObjectPredFuel_colorCount_live_oc g env _ .eq 0 4092,
      show EvalExpr.boardState g env = g from rfl,
      hcArt, hcDev, hcFd, hcMono, hcDual, hcFive]
    have h0 : CmpOp.eq.eval (Int.ofNat ColorSet.empty.count) (Int.ofNat 0) = true := by decide
    have h1 : CmpOp.eq.eval (Int.ofNat (ColorSet.singleton .red).count) (Int.ofNat 0) = false := by decide
    have h2 : CmpOp.eq.eval (Int.ofNat (ColorSet.ofList [.white, .blue]).count) (Int.ofNat 0) = false := by decide
    have h5 : CmpOp.eq.eval (Int.ofNat (ColorSet.ofList Color.all).count) (Int.ofNat 0) = false := by decide
    simp only [h0, h1, h2, h5, ↓reduceIte, Bool.false_eq_true, List.foldl_cons, List.foldl_nil,
      viewColorsWith_fullOps_live_eq_oc, hcArt, hcDev, hcFd]
    decide
  have hval1 :
      EvalExpr.evalValue g env (.colorCountAmong (.inZones .battlefield (.colorCount .eq 1))) = 1 := by
    rw [hvalEq, ← Array.foldl_toList, Array.toList_filter, Array.toList_map, List.toList_toArray]
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
      evalObjectPredFuel_colorCount_live_oc g env _ .eq 1 4092,
      show EvalExpr.boardState g env = g from rfl,
      hcArt, hcDev, hcFd, hcMono, hcDual, hcFive]
    have h0 : CmpOp.eq.eval (Int.ofNat ColorSet.empty.count) (Int.ofNat 1) = false := by decide
    have h1 : CmpOp.eq.eval (Int.ofNat (ColorSet.singleton .red).count) (Int.ofNat 1) = true := by decide
    have h2 : CmpOp.eq.eval (Int.ofNat (ColorSet.ofList [.white, .blue]).count) (Int.ofNat 1) = false := by decide
    have h5 : CmpOp.eq.eval (Int.ofNat (ColorSet.ofList Color.all).count) (Int.ofNat 1) = false := by decide
    simp only [h0, h1, h2, h5, ↓reduceIte, Bool.false_eq_true, List.foldl_cons, List.foldl_nil,
      viewColorsWith_fullOps_live_eq_oc, hcMono]
    decide
  have hval5 :
      EvalExpr.evalValue g env (.colorCountAmong (.inZones .battlefield (.colorCount .ge 2))) = 5 := by
    rw [hvalEq, ← Array.foldl_toList, Array.toList_filter, Array.toList_map, List.toList_toArray]
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
      evalObjectPredFuel_colorCount_live_oc g env _ .ge 2 4092,
      show EvalExpr.boardState g env = g from rfl,
      hcArt, hcDev, hcFd, hcMono, hcDual, hcFive]
    have h0 : CmpOp.ge.eval (Int.ofNat ColorSet.empty.count) (Int.ofNat 2) = false := by decide
    have h1 : CmpOp.ge.eval (Int.ofNat (ColorSet.singleton .red).count) (Int.ofNat 2) = false := by decide
    have h2 : CmpOp.ge.eval (Int.ofNat (ColorSet.ofList [.white, .blue]).count) (Int.ofNat 2) = true := by decide
    have h5 : CmpOp.ge.eval (Int.ofNat (ColorSet.ofList Color.all).count) (Int.ofNat 2) = true := by decide
    simp only [h0, h1, h2, h5, ↓reduceIte, Bool.false_eq_true, List.foldl_cons, List.foldl_nil,
      viewColorsWith_fullOps_live_eq_oc, hcDual, hcFive]
    decide
  have hsnap : ∀ o, (g.snapshot o).colors = g.colors o := fun _ => rfl
  have hbd : EvalExpr.boardState g env = g := rfl
  dsimp only [check]
  simp only [hsnap, EvalExpr.evalObjectPred,
    EvalExpr.evalObjectPredWith_colorless_iff,
    EvalExpr.evalObjectPredWith_monocolored_iff,
    EvalExpr.evalObjectPredWith_multicolored_iff,
    hbd, viewColorsWith_fullOps_live_eq_oc,
    hcArt, hcDev, hcFd, hcMono, hcDual, hcFive]
  refine ⟨hfArt, by decide, by decide, by decide, by decide, by decide, by decide, hval0, hval1, hval5⟩

/-- CR 105.2c / 115.1 Concrete Witness 2: End-to-end verification that two
colorless permanents (and colorless + colored) fail `Game.satisfiesGroupConstraint`
for `.shareCharacteristic .color`, a colorless permanent fails `.shares .color`
even with itself and another colorless permanent, two red-sharing permanents
(mono-red + Boros) succeed under both `satisfiesGroupConstraint` and runtime
`EvalExpr.evalObjectPred ... (.shares .color (.inZones .battlefield (.hasColor (.literal .white))))`
(where only the Boros permanent matches the white filter, so `oRed` cannot pass
by matching itself), and `Game.isColorlessNonland` selects only the colorless
nonland permanents (excluding lands, monocolored, and multicolored). -/
theorem concrete_cr105_2c_shareColor_and_targeting_witness :
    let oCl1  := ocMkObj 1 ocColorlessArtifactCard .battlefield
    let oCl2  := ocMkObj 2 ocDevoidCreatureCard .battlefield
    let oRed  := ocMkObj 3 ocMonoRedCreatureCard .battlefield
    let oRW   := ocMkObj 4 ocBorosCreatureCard .battlefield
    let oLand := ocMkObj 5 ocLandCard .battlefield
    let g := ocMkGame #[oCl1, oCl2, oRed, oRW, oLand]
    let env : EvalEnv := { controller := ⟨0⟩ }
    g.satisfiesGroupConstraint ⟨0⟩ none (.shareCharacteristic .color) #[.permanent oCl1.id, .permanent oCl2.id] = false ∧
    g.satisfiesGroupConstraint ⟨0⟩ none (.shareCharacteristic .color) #[.permanent oCl1.id, .permanent oRed.id] = false ∧
    g.satisfiesGroupConstraint ⟨0⟩ none (.shareCharacteristic .color) #[.permanent oRed.id, .permanent oRW.id] = true ∧
    EvalExpr.evalObjectPred g env (.live oCl1) (.shares .color (.inZones .battlefield .anyObject)) = false ∧
    EvalExpr.evalObjectPred g env (.live oRed) (.shares .color (.inZones .battlefield (.hasColor (.literal .white)))) = true ∧
    (g.colors oRed).sharesColor (g.colors oRW) = true ∧
    (g.colors oCl1).sharesColor (g.colors oCl2) = false ∧
    g.isColorlessNonland oCl1 = true ∧
    g.isColorlessNonland oCl2 = true ∧
    g.isColorlessNonland oRed = false ∧
    g.isColorlessNonland oRW = false ∧
    g.isColorlessNonland oLand = false := by
  intro oCl1 oCl2 oRed oRW oLand g env
  have hne : (#[oCl1, oCl2, oRed, oRW, oLand] : Array GameObject).size ≠ 0 := by decide
  have hnoS : ∀ x ∈ #[oCl1, oCl2, oRed, oRW, oLand], x.printed.staticAbilities = #[] := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hnoR : ∀ x ∈ #[oCl1, oCl2, oRed, oRW, oLand], x.printed.isRoomCard = false := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have hnoC : ∀ x ∈ #[oCl1, oCl2, oRed, oRW, oLand], x.zone.kind ≠ .command := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have hfCl1  : g.findObject? oCl1.id  = some oCl1  :=
    ocMkGame_findObject?_at #[oCl1, oCl2, oRed, oRW, oLand] 0 (by decide) (by omega)
  have hfRed  : g.findObject? oRed.id  = some oRed  :=
    ocMkGame_findObject?_at #[oCl1, oCl2, oRed, oRW, oLand] 2 (by decide) (fun j hj => by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp [oCl1, oCl2, oRed, ocMkObj])
  have hfRW   : g.findObject? oRW.id   = some oRW   :=
    ocMkGame_findObject?_at #[oCl1, oCl2, oRed, oRW, oLand] 3 (by decide) (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [oCl1, oCl2, oRed, oRW, ocMkObj])
  have hcCl1 : g.colors oCl1 = ColorSet.empty := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocColorlessArtifactCard_colors
  have hcCl2 : g.colors oCl2 = ColorSet.empty := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocDevoidCreatureCard_colors
  have hcRed : g.colors oRed = ColorSet.singleton .red := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocMonoRedCreatureCard_colors
  have hcRW : g.colors oRW = ColorSet.ofList [.red, .white] := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocBorosCreatureCard_colors
  have hcLand : g.colors oLand = ColorSet.empty := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocLandCard_colors
  have hclCl1 : (g.colors oCl1).isColorless = true := by rw [hcCl1]; decide
  have hshRedRW : (g.colors oRed).sharesColor (g.colors oRW) = true := by rw [hcRed, hcRW]; decide
  have hshCl12 : (g.colors oCl1).sharesColor (g.colors oCl2) = false := by rw [hcCl1, hcCl2]; decide
  have hbfEq : g.battlefield = #[oCl1, oCl2, oRed, oRW, oLand] := by
    unfold battlefield zoneObjects
    have hzkBf : (ZoneKind.battlefield == ZoneKind.battlefield) = true := rfl
    simp [g, ocMkGame, oCl1, oCl2, oRed, oRW, oLand, ocMkObj, Zone.kind, hzkBf]
  have hcmdEq : g.zoneObjects .command = #[] := ocMkGame_cmd_empty _ hne hnoC
  have hlmNeDev : (KeywordAbility.simple (.mechanic .livingMetal) ==
      KeywordAbility.simple (.mechanic .devoid)) = false := rfl
  have hbfZoneEq : (Zone.battlefield == Zone.battlefield) = true := rfl
  have hland : ∀ o ∈ #[oCl1, oCl2, oRed, oRW, oLand], g.isLand o = o.printed.types.contains .land := by
    intro o ho
    have hnoL4 : ∀ modPred, g.hasAnyL4StaticMatching o modPred false = false := by
      intro modPred
      unfold hasAnyL4StaticMatching
      rw [hbfEq, hcmdEq]
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;>
        simp [Id.run, Pure.pure, Bind.bind, fastBaseCard, CardDef.isRoomCard, CardDef.hasSimpleKeyword,
          KeywordAbility.hasSimple, hlmNeDev, oCl1, oCl2, oRed, oRW, oLand, ocMkObj,
          ocColorlessArtifactCard, ocDevoidCreatureCard, ocMonoRedCreatureCard,
          ocBorosCreatureCard, ocLandCard]
    unfold isLand hasType types
    have hlsType : g.layerSummary.hasType = false := rfl
    have hlsCopy : g.layerSummary.hasCopy = false := rfl
    dsimp only
    rw [hlsType, hlsCopy]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnoL4, Bool.not_false]
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp [GameObject.isOnBattlefield, hbfZoneEq, isBestowAura, isReconfiguredAttached,
        fastBaseCard, CardDef.isRoomCard, CardDef.hasProtectionFromChosenCardType,
        oCl1, oCl2, oRed, oRW, oLand, ocMkObj, ocColorlessArtifactCard, ocDevoidCreatureCard,
        ocMonoRedCreatureCard, ocBorosCreatureCard, ocLandCard]
  have hArtNotLand : oCl1.printed.types.contains .land = false := by
    rw [Array.contains, ← Array.any_toList]; rfl
  have hDevNotLand : oCl2.printed.types.contains .land = false := by
    rw [Array.contains, ← Array.any_toList]; rfl
  have hLandIsLand : oLand.printed.types.contains .land = true := by
    rw [Array.contains, ← Array.any_toList]; rfl
  have hRedSharesWhite :
      EvalExpr.evalObjectPred g env (.live oRed)
        (.shares .color (.inZones .battlefield (.hasColor (.literal .white)))) = true := by
    unfold EvalExpr.evalObjectPred
    refine EvalExpr.evalObjectPredWith_shares_color_inZones_true_of_shared_color
      EvalExpr.fullOps g env (.live oRed) .battlefield (.hasColor (.literal .white)) {}
      (.live oRW) ?_ ?_
    · dsimp only
      have hfullCandNone : EvalExpr.fullOps.candidateView?.isNone = true := rfl
      rw [hfullCandNone]
      simp only [↓reduceIte]
      rw [evalObjectsFuel_inZones_battlefield_oc _ g env (.hasColor (.literal .white)) 4093
        (fun _ => rfl) rfl rfl
        (by rw [EvalExpr.predMentionsPhasedOut.eq_def])
        (by rw [EvalExpr.attachedToHostExprs.eq_def])
        (by rw [EvalExpr.predHasHoistableRefs.eq_def]), hbfEq]
      refine Array.mem_filter.mpr ⟨Array.mem_map.mpr ⟨oRW, by simp, rfl⟩, ?_⟩
      rw [EvalExpr.evalObjectPredFuel.eq_def]
      change EvalExpr.evalObjectPredLeaf _ g env (EvalExpr.boardState g env) (.live oRW) {}
        (.hasColor (.literal .white)) = true
      unfold EvalExpr.evalObjectPredLeaf EvalExpr.viewColorsWith EvalExpr.boardState
      simp only [EvalExpr.fullOps, oRW, ocMkObj, Bool.false_eq_true, ↓reduceIte]
      change (g.colors oRW).contains .white = true
      rw [hcRW]; decide
    · have hbd0 : EvalExpr.boardState g env = g := rfl
      rw [hbd0, viewColorsWith_fullOps_live_eq_oc, viewColorsWith_fullOps_live_eq_oc]
      exact hshRedRW
  refine ⟨?_, ?_, ?_, ?_, hRedSharesWhite, hshRedRW, hshCl12, ?_, ?_, ?_, ?_, ?_⟩
  · exact satisfiesGroupConstraint_shareColor_pair_colorless_false g ⟨0⟩ none oCl1.id oCl2.id oCl1 hfCl1 hclCl1
  · exact satisfiesGroupConstraint_shareColor_pair_colorless_false g ⟨0⟩ none oCl1.id oRed.id oCl1 hfCl1 hclCl1
  · exact (satisfiesGroupConstraint_shareColor_pair_iff g ⟨0⟩ none oRed.id oRW.id oRed oRW hfRed hfRW).mpr hshRedRW
  · exact EvalExpr.evalObjectPredWith_shares_color_false_of_colorless EvalExpr.fullOps g env
      (.live oCl1) (.inZones .battlefield .anyObject) {}
      (by rw [EvalExpr.boardState, Option.getD_none, viewColorsWith_fullOps_live_eq_oc]; exact hclCl1)
  · rw [isColorlessNonland_iff, hland oCl1 (by simp), hArtNotLand, hcCl1]; exact ⟨rfl, rfl, rfl⟩
  · rw [isColorlessNonland_iff, hland oCl2 (by simp), hDevNotLand, hcCl2]; exact ⟨rfl, rfl, rfl⟩
  · exact isColorlessNonland_false_of_monocolored g oRed (by rw [hcRed]; rfl)
  · exact isColorlessNonland_false_of_multicolored g oRW (by rw [hcRW]; decide)
  · unfold isColorlessNonland; rw [hland oLand (by simp), hLandIsLand]; simp

/-- CR 105.2a–c / 604.3 / 613.1e Concrete Witness 3: Active Layer-5 color-changing
effects applied via `Game.applyChange (.rules (.continuousEffect (.created ...)))`
transition battlefield permanents across all three classes: colorless → monocolored
(`.add .blue`), monocolored → multicolored (`.add .blue` to mono-red),
multicolored → colorless (`.set ColorSet.empty`), and multicolored → monocolored
(`.set .green`), and a color-defining CDA (`CdaSpec.setColors`) overrides a `{4}`
mana cost to make the card all five colors (multicolored) in `Game.colors`. -/
theorem concrete_cr105_2_layer5_transitions_witness :
    let oArt  := ocMkObj 1 ocColorlessArtifactCard .battlefield
    let oMono := ocMkObj 2 ocMonoRedCreatureCard .battlefield
    let oDual := ocMkObj 3 ocAzoriusCreatureCard .battlefield
    let oCda  := ocMkObj 4 ocCdaAllColorsCard (.hand ⟨0⟩)
    let g0 := ocMkGame #[oArt, oMono, oDual]
    let gCda := ocMkGame #[oCda]
    let mkEff (eid : EffectId) (spec : ContinuousEffectSpec) : Game :=
      g0.applyChange (.rules (.continuousEffect (.created eid spec))) none
    let g1 := mkEff ⟨1⟩ (.layered (.objects #[oArt.id]) (.colors .add (ColorSet.singleton .blue) ColorSet.empty) .indefinite)
    let g2 := mkEff ⟨2⟩ (.layered (.objects #[oMono.id]) (.colors .add (ColorSet.singleton .blue) ColorSet.empty) .indefinite)
    let g3 := mkEff ⟨3⟩ (.layered (.objects #[oDual.id]) (.colors .set ColorSet.empty ColorSet.empty) .indefinite)
    let g4 := mkEff ⟨4⟩ (.layered (.objects #[oDual.id]) (.colors .set (ColorSet.singleton .green) ColorSet.empty) .indefinite)
    let cls (cs : ColorSet) : Bool × Bool × Bool :=
      (cs.isColorless, cs.isMonocolored, cs.isMulticolored)
    cls (g0.colors oArt)  = (true, false, false) ∧
    cls (g1.colors oArt)  = (false, true, false) ∧
    cls (g0.colors oMono) = (false, true, false) ∧
    cls (g2.colors oMono) = (false, false, true) ∧
    cls (g0.colors oDual) = (false, false, true) ∧
    cls (g3.colors oDual) = (true, false, false) ∧
    cls (g4.colors oDual) = (false, true, false) ∧
    gCda.colors oCda = ColorSet.ofList Color.all ∧
    cls (gCda.colors oCda) = (false, false, true) := by
  intro oArt oMono oDual oCda g0 gCda mkEff g1 g2 g3 g4 cls
  have hne : (#[oArt, oMono, oDual] : Array GameObject).size ≠ 0 := by decide
  have h03 : (0 == (#[oArt, oMono, oDual] : Array GameObject).size) = false := rfl
  have hnoS : ∀ x ∈ #[oArt, oMono, oDual], x.printed.staticAbilities = #[] := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  have hnoR : ∀ x ∈ #[oArt, oMono, oDual], x.printed.isRoomCard = false := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hnoC : ∀ x ∈ #[oArt, oMono, oDual], x.zone.kind ≠ .command := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hbfClean : ∀ (g : Game), g.objects = #[oArt, oMono, oDual] →
      g.stateIndex.objCount = 0 → g.layerSummary.hasCopy = false →
      ∀ src ∈ g.battlefield, src.status.faceDown = true ∨
        (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities.isEmpty = true := by
    intro g hobjs hcnt hnc src hsrc
    have hmem : src ∈ #[oArt, oMono, oDual] := by
      unfold battlefield zoneObjects at hsrc
      dsimp only at hsrc
      rw [hobjs, hcnt, h03] at hsrc
      simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_filter] at hsrc
      exact hsrc.1.1
    right
    unfold fastBaseCard
    rw [hnc]
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
      simp [CardDef.isRoomCard, oArt, oMono, oDual, ocMkObj,
        ocColorlessArtifactCard, ocMonoRedCreatureCard, ocAzoriusCreatureCard]
  have hcmdClean : ∀ (g : Game), g.objects = #[oArt, oMono, oDual] →
      g.stateIndex.objCount = 0 →
      ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities.isEmpty = true := by
    intro g hobjs hcnt src hsrc
    unfold zoneObjects at hsrc
    dsimp only at hsrc
    rw [hobjs, hcnt, h03] at hsrc
    simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_filter] at hsrc
    have hmem := hsrc.1
    have hzkF : (ZoneKind.battlefield == ZoneKind.command) = false := rfl
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
      simp [oArt, oMono, oDual, ocMkObj, Zone.kind, hzkF] at hsrc
  have hbaseClean : ∀ (g : Game) (o : GameObject),
      g.layerSummary.hasCopy = false → o.isLkiSnapshot = false →
      o.status.faceDown = false → o.printed.isRoomCard = false →
      o.printed.staticAbilities = #[] →
      g.baseColorsL5 o = o.printed.colors := by
    intro g o hnc hlki hfd hnr hns
    unfold baseColorsL5 baseCard copiableValues unmaskedCopiableValues
      isFaceDownMasked isFaceDownExiled
    simp [hnc, hlki, hfd, hnr, hns]
  have hc0Art : g0.colors oArt = ColorSet.empty := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocColorlessArtifactCard_colors
  have hc0Mono : g0.colors oMono = ColorSet.singleton .red := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocMonoRedCreatureCard_colors
  have hc0Dual : g0.colors oDual = ColorSet.ofList [.white, .blue] := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocAzoriusCreatureCard_colors
  have hc1Art : g1.colors oArt =
      ColorSetMod.apply { mode := .add, colors := ColorSet.singleton .blue, removeColors := ColorSet.empty }
        ColorSet.empty := by
    rw [colors_single_activeEffect_eq g1 oArt ⟨1⟩ .add (ColorSet.singleton .blue) ColorSet.empty .indefinite
      rfl rfl rfl rfl rfl (hbfClean g1 rfl rfl rfl) (hcmdClean g1 rfl rfl)]
    rw [hbaseClean g1 oArt rfl rfl rfl (by decide) rfl]
    dsimp only [oArt, ocMkObj]; rw [ocColorlessArtifactCard_colors]
  have hc2Mono : g2.colors oMono =
      ColorSetMod.apply { mode := .add, colors := ColorSet.singleton .blue, removeColors := ColorSet.empty }
        (ColorSet.singleton .red) := by
    rw [colors_single_activeEffect_eq g2 oMono ⟨2⟩ .add (ColorSet.singleton .blue) ColorSet.empty .indefinite
      rfl rfl rfl rfl rfl (hbfClean g2 rfl rfl rfl) (hcmdClean g2 rfl rfl)]
    rw [hbaseClean g2 oMono rfl rfl rfl (by decide) rfl]
    dsimp only [oMono, ocMkObj]; rw [ocMonoRedCreatureCard_colors]
  have hc3Dual : g3.colors oDual =
      ColorSetMod.apply { mode := .set, colors := ColorSet.empty, removeColors := ColorSet.empty }
        (ColorSet.ofList [.white, .blue]) := by
    rw [colors_single_activeEffect_eq g3 oDual ⟨3⟩ .set ColorSet.empty ColorSet.empty .indefinite
      rfl rfl rfl rfl rfl (hbfClean g3 rfl rfl rfl) (hcmdClean g3 rfl rfl)]
    rw [hbaseClean g3 oDual rfl rfl rfl (by decide) rfl]
    dsimp only [oDual, ocMkObj]; rw [ocAzoriusCreatureCard_colors]
  have hc4Dual : g4.colors oDual =
      ColorSetMod.apply { mode := .set, colors := ColorSet.singleton .green, removeColors := ColorSet.empty }
        (ColorSet.ofList [.white, .blue]) := by
    rw [colors_single_activeEffect_eq g4 oDual ⟨4⟩ .set (ColorSet.singleton .green) ColorSet.empty .indefinite
      rfl rfl rfl rfl rfl (hbfClean g4 rfl rfl rfl) (hcmdClean g4 rfl rfl)]
    rw [hbaseClean g4 oDual rfl rfl rfl (by decide) rfl]
    dsimp only [oDual, ocMkObj]; rw [ocAzoriusCreatureCard_colors]
  have hcCda : gCda.colors oCda = ColorSet.ofList Color.all := by
    have hbfCdaEmpty : gCda.battlefield = #[] := by
      unfold battlefield zoneObjects
      have hzkF : (ZoneKind.hand == ZoneKind.battlefield) = false := rfl
      simp [gCda, ocMkGame, oCda, ocMkObj, Zone.kind, hzkF]
    have hcmdCdaEmpty : gCda.zoneObjects .command = #[] :=
      ocMkGame_cmd_empty #[oCda] (by decide) (by intro x hx; simp at hx; subst hx; decide)
    have hbcCda : gCda.baseCard oCda = ocCdaAllColorsCard :=
      ocMkGame_baseCard_clean #[oCda] oCda rfl rfl (by decide)
    exact colors_colorCda_noL5_eq gCda oCda (ColorSet.ofList Color.all)
      rfl rfl rfl rfl (by rw [hbcCda]; rfl) rfl rfl
      (by rw [hbfCdaEmpty]; simp)
      (by rw [hcmdCdaEmpty]; simp)
  rw [hc0Art, hc1Art, hc0Mono, hc2Mono, hc0Dual, hc3Dual, hc4Dual, hcCda]
  decide

/-- CR 105.2a–c / 106.6 / 702.16 Concrete Witness 4: Runtime verification of
`matchesProtectionQuality` (`.colorless`, `.allColors`, `.color (.literal .red)`),
`matchesQualityFilter` (`.multicolored`, `.eachOfItsColors`), and
`Game.restrictionAllowsProposed` across colorless, monocolored red, and
multicolored red-white spells. -/
theorem concrete_cr105_2_protection_and_mana_spend_witness :
    let oCl  := ocMkObj 1 ocColorlessArtifactCard .stack
    let oRed := ocMkObj 2 ocMonoRedCreatureCard .stack
    let oRW  := ocMkObj 3 ocBorosCreatureCard .stack
    let oClH := ocMkObj 4 ocDevoidCreatureCard .battlefield
    let g := ocMkGame #[oCl, oRed, oRW, oClH]
    let mkProp (o : GameObject) : ProposedSpell :=
      { caster := ⟨0⟩, spellId := o.id, original := o, cost := ManaCost.empty, kind := .spell }
    let pCl  := mkProp oCl
    let pRed := mkProp oRed
    let pRW  := mkProp oRW
    g.findObject? oCl.id = some oCl ∧
    g.findObject? oRed.id = some oRed ∧
    g.findObject? oRW.id = some oRW ∧
    g.findObject? oClH.id = some oClH ∧
    -- Protection & hexproof-from checks
    g.matchesProtectionQuality oClH oCl  .colorless = true ∧
    g.matchesProtectionQuality oClH oRed .colorless = false ∧
    g.matchesProtectionQuality oClH oRW  .colorless = false ∧
    g.matchesProtectionQuality oClH oCl  .allColors = false ∧
    g.matchesProtectionQuality oClH oRed .allColors = true ∧
    g.matchesProtectionQuality oClH oRW  .allColors = true ∧
    g.matchesProtectionQuality oClH oCl  (.color (.literal .red)) = false ∧
    g.matchesQualityFilter oClH oCl  .multicolored = false ∧
    g.matchesQualityFilter oClH oRed .multicolored = false ∧
    g.matchesQualityFilter oClH oRW  .multicolored = true ∧
    g.matchesQualityFilter oClH oCl  .eachOfItsColors = false ∧
    -- Mana spending restrictions
    g.restrictionAllowsProposed (some (.onlyForSpells .isColorless)) pCl = true ∧
    g.restrictionAllowsProposed (some (.onlyForSpells .isColorless)) pRed = false ∧
    g.restrictionAllowsProposed (some (.onlyForSpells .isColorless)) pRW = false ∧
    g.restrictionAllowsProposed (some (.onlyForSpells .isMulticolored)) pCl = false ∧
    g.restrictionAllowsProposed (some (.onlyForSpells .isMulticolored)) pRed = false ∧
    g.restrictionAllowsProposed (some (.onlyForSpells .isMulticolored)) pRW = true ∧
    g.restrictionAllowsProposed (some (.onlyForSpells (.isMonocoloredOfColor .red))) pCl = false ∧
    g.restrictionAllowsProposed (some (.onlyForSpells (.isMonocoloredOfColor .red))) pRed = true ∧
    g.restrictionAllowsProposed (some (.onlyForSpells (.isMonocoloredOfColor .red))) pRW = false := by
  intro oCl oRed oRW oClH g mkProp pCl pRed pRW
  have hne : (#[oCl, oRed, oRW, oClH] : Array GameObject).size ≠ 0 := by decide
  have hnoS : ∀ x ∈ #[oCl, oRed, oRW, oClH], x.printed.staticAbilities = #[] := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  have hnoR : ∀ x ∈ #[oCl, oRed, oRW, oClH], x.printed.isRoomCard = false := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hnoC : ∀ x ∈ #[oCl, oRed, oRW, oClH], x.zone.kind ≠ .command := by
    intro x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hcCl : g.colors oCl = ColorSet.empty := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocColorlessArtifactCard_colors
  have hcRed : g.colors oRed = ColorSet.singleton .red := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocMonoRedCreatureCard_colors
  have hcRW : g.colors oRW = ColorSet.ofList [.red, .white] := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocBorosCreatureCard_colors
  have hcClH : g.colors oClH = ColorSet.empty := by
    rw [ocMkGame_colors_clean _ _ hne rfl rfl (by decide) rfl hnoS hnoR hnoC]
    exact ocDevoidCreatureCard_colors
  have hfCl  : g.findObject? oCl.id  = some oCl  :=
    ocMkGame_findObject?_at #[oCl, oRed, oRW, oClH] 0 (by decide) (by omega)
  have hfRed : g.findObject? oRed.id = some oRed :=
    ocMkGame_findObject?_at #[oCl, oRed, oRW, oClH] 1 (by decide) (fun j hj => by
      have : j = 0 := by omega
      subst this; simp [oCl, oRed, ocMkObj])
  have hfRW  : g.findObject? oRW.id  = some oRW  :=
    ocMkGame_findObject?_at #[oCl, oRed, oRW, oClH] 2 (by decide) (fun j hj => by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp [oCl, oRed, oRW, ocMkObj])
  have hfClH : g.findObject? oClH.id = some oClH :=
    ocMkGame_findObject?_at #[oCl, oRed, oRW, oClH] 3 (by decide) (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [oCl, oRed, oRW, oClH, ocMkObj])
  have hmCl  : g.restrictionAllowsProposed (some (.onlyForSpells (.isMonocoloredOfColor .red))) pCl = false := by
    cases h : g.restrictionAllowsProposed (some (.onlyForSpells (.isMonocoloredOfColor .red))) pCl with
    | false => rfl
    | true =>
      have heq := (restrictionAllowsProposed_onlyForSpells_isMonocoloredOfColor_iff g pCl oCl .red #[] rfl hfCl).mp h
      rw [hcCl] at heq; exact absurd heq (by decide)
  have hmRed : g.restrictionAllowsProposed (some (.onlyForSpells (.isMonocoloredOfColor .red))) pRed = true :=
    (restrictionAllowsProposed_onlyForSpells_isMonocoloredOfColor_iff g pRed oRed .red #[] rfl hfRed).mpr
      (by rw [hcRed])
  have hmRW  : g.restrictionAllowsProposed (some (.onlyForSpells (.isMonocoloredOfColor .red))) pRW = false := by
    cases h : g.restrictionAllowsProposed (some (.onlyForSpells (.isMonocoloredOfColor .red))) pRW with
    | false => rfl
    | true =>
      have heq := (restrictionAllowsProposed_onlyForSpells_isMonocoloredOfColor_iff g pRW oRW .red #[] rfl hfRW).mp h
      rw [hcRW] at heq; exact absurd heq (by decide)
  refine ⟨hfCl, hfRed, hfRW, hfClH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, hmCl, hmRed, hmRW⟩
  · rw [matchesProtectionQuality_colorless_iff, hcCl]; decide
  · rw [matchesProtectionQuality_colorless_iff, hcRed]; decide
  · rw [matchesProtectionQuality_colorless_iff, hcRW]; decide
  · rw [matchesProtectionQuality_allColors_iff, hcCl]; decide
  · rw [matchesProtectionQuality_allColors_iff, hcRed]; decide
  · rw [matchesProtectionQuality_allColors_iff, hcRW]; decide
  · exact matchesProtectionQuality_color_literal_false_of_colorless g oClH oCl .red none (by rw [hcCl]; decide)
  · rw [matchesQualityFilter_multicolored_iff, hcCl]; decide
  · rw [matchesQualityFilter_multicolored_iff, hcRed]; decide
  · rw [matchesQualityFilter_multicolored_iff, hcRW]; decide
  · exact matchesQualityFilter_eachOfItsColors_false_of_colorless_holder g oClH oCl none (by rw [hcClH]; decide)
  · rw [restrictionAllowsProposed_onlyForSpells_isColorless_iff g pCl  oCl  #[] rfl hfCl,  hcCl];  decide
  · rw [restrictionAllowsProposed_onlyForSpells_isColorless_iff g pRed oRed #[] rfl hfRed, hcRed]; decide
  · rw [restrictionAllowsProposed_onlyForSpells_isColorless_iff g pRW  oRW  #[] rfl hfRW,  hcRW];  decide
  · rw [restrictionAllowsProposed_onlyForSpells_isMulticolored_iff g pCl  oCl  #[] rfl hfCl,  hcCl];  decide
  · rw [restrictionAllowsProposed_onlyForSpells_isMulticolored_iff g pRed oRed #[] rfl hfRed, hcRed]; decide
  · rw [restrictionAllowsProposed_onlyForSpells_isMulticolored_iff g pRW  oRW  #[] rfl hfRW,  hcRW];  decide

end Game

end Mtg.Engine
