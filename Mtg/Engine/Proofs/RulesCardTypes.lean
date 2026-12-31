import Mtg.Engine.Card.ExprTraverse
import Mtg.Engine.Card.Parser.FrameSplit
import Mtg.Engine.Game.Actions

/-!
# CR 205.2 Card Types Formal Proofs (`Mtg.Engine.Proofs.RulesCardTypes`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 205.2**
and all of its subrules **CR 205.2a–c** (6 November 2026 Comprehensive Rules,
`MagicCompRules 20261106.txt`):

> **205.2.** Card Types
> **205.2a** The card types are artifact, battle, conspiracy, creature, dungeon,
> enchantment, instant, kindred, land, phenomenon, plane, planeswalker, scheme,
> sorcery, and vanguard. See section 3, “Card Types.”
> **205.2b** Some objects have more than one card type (for example, an artifact
> creature). Such objects satisfy the criteria for any effect that applies to
> any of their card types.
> **205.2c** Tokens have card types even though they aren’t cards. The same is
> true of copies of spells and copies of cards.

Complementing `Proofs/RulesInstantSorceryNoBf.lean` (CR 110.4 permanent-type /
instant-or-sorcery characterizations), `Proofs/RulesDescended.lean`
(`EventObject.isPermanentCard`), and `Proofs/RulesPredefinedTokens.lean`
(CR 111.10 predefined tokens), this suite is organized into seven sections:

1. **CR 205.2a — The Fifteen Card Types, Enumeration, Naming, Oracle Parsing &
   Layer-3 Invariance (`TypeLine.lean`, `Card/Parser/FrameSplit.lean`,
   `Card/ExprTraverse.lean`)**:
   - `CardType.all_length`, `CardType.all_nodup`, `CardType.mem_all`,
     `CardType.eq_one_of_fifteen`, `CardType.nodup_length_le_fifteen`,
     `CardType.all_cr205_2a_order`, `CardType.englishName_injective`,
     `CardType.oracleWord_injective`, `CardType.pluralName_injective`,
     `CardType.toString_eq_englishName`, `CardType.oracleWord_ne_pluralName`,
     `CardType.ofOracle?_englishName`, `CardType.ofOracle?_oracleWord`,
     `CardType.ofOracle?_pluralName`, `CardType.ofOracle?_englishName_upper`,
     `CardType.ofOracle?_pluralName_upper`, `CardType.ofOracle?_supertype_none`,
     `CardType.ofOracle?_nonCardType_none`,
     `CardType.permanentTypes_length`, `CardType.instantOrSorcery_length`,
     `CardType.nonPermanent_nonSpell_length`,
     `Parser.parseCardType_eq_ofOracle?`, `Parser.parseCardType_englishName`,
     `Parser.parseTypeLine_single_cardType`,
     `Parser.parseTypeLine_multi_cardTypes`,
     `Parser.parseTypeLine_supertype_only_error`,
     `Parser.parseTypeLine_empty_error`,
     `TypeSetMod.applyTextChanges_preserves_cardTypes`,
     `ExprTransform.default_mapObjectPred_hasType`,
     `ExprTransform.default_mapValueExpr_cardTypeCount`.

2. **CR 205.2b — Printed Multi-Type Cards, Layer-4 `TypeSetMod.apply`, Runtime
   `Game.types` / `Game.hasType` & Snapshot Consistency (`CardDef.lean`,
   `Card/Primitives.lean`, `Layers/Layer4.lean`, `Layers/Snapshot.lean`)**:
   - `CardDef.hasType_iff`, `CardDef.hasType_multi_left`,
     `CardDef.hasType_multi_right`, `CardDef.hasType_artifactCreature`,
     `TypeSetMod.apply_add_types_mem_iff`,
     `TypeSetMod.apply_add_preserves_existing`,
     `TypeSetMod.apply_add_includes_added`,
     `TypeSetMod.apply_addDedup_types_mem_iff`,
     `TypeSetMod.apply_set_types_eq`,
     `TypeSetMod.apply_removeTypes_mem_iff`,
     `EventObject.hasType_iff`,
     `Game.hasType_iff`, `Game.isArtifact_eq_hasType`,
     `Game.isCreature_eq_hasType`, `Game.isEnchantment_eq_hasType`,
     `Game.isLand_eq_hasType`, `Game.isPlaneswalker_eq_hasType`,
     `Game.isBattle_eq_hasType`, `Game.isInstant_eq_hasType`,
     `Game.isSorcery_eq_hasType`, `Game.isInstantOrSorcery_iff`,
     `Game.isPermanentCard_iff`, `Game.types_lkiSnapshot_eq`,
     `Game.types_clean_nonBattlefield_eq`, `Game.types_clean_battlefield_eq`,
     `Game.evalLayer4Finish_single_eff_types_eq`,
     `Game.evalLayer4Finish_single_eff_add_creature_to_artifact`,
     `Game.types_single_activeEffect_eq`,
     `Game.types_activeEffect_add_creature_to_artifact`,
     `Game.evalObjPredL4With_hasType`,
     `Game.evalObjPredL4With_multi_type_satisfies_each`,
     `Game.evalObjPredL4With_any_hasType_of_mem`,
     `Game.evalObjPredL4With_all_hasType_iff`,
     `Game.snapshot_types_eq`.

3. **CR 205.2b — Unified Runtime Effect Consumers: `EvalExpr`, Type Counting,
   Protection, Mana Restrictions, Cast Filters, Targeting & Trigger Matching
   (`Layers/EvalExprCore.lean`, `Layers/CombatQueries.lean`,
   `Card/ManaTypes.lean`, `ManaAbilities/Defs.lean`, `Interpreter/Common.lean`,
   `Targeting.lean`, `TriggerMatch/Patterns.lean`)**:
   - `EvalExpr.viewTypes_live`, `EvalExpr.viewTypes_lki`,
     `EvalExpr.evalObjectPredWith_hasType_live`,
     `EvalExpr.evalObjectPredWith_hasType_lki`,
     `EvalExpr.evalObjectPredWith_not_hasType_live`,
     `EvalExpr.evalObjectPredWith_multi_type_satisfies_both`,
     `EvalExpr.evalObjectPredWith_cardTypeCount_live`,
     `EvalExpr.evalObjectPredWith_cardTypeCount_ge_two_of_distinct`,
     `EvalExpr.evalObjectPredWith_shares_cardType_inZones_iff`,
     `EvalExpr.evalObjectPredWith_shares_cardType_typeless_false`,
     `EvalExpr.evalValueWith_cardTypeCount_eq`,
     `EvalExpr.evalValueWith_cardTypeCount_bounds`,
     `EvalExpr.evalValueWith_cardTypeCount_singleton_distinct_two`,
     `EvalExpr.evalValueWith_permanentTypeCount_eq`,
     `EvalExpr.evalValueWith_permanentTypeCount_bounds`,
     `ManaObjectPred.satisfies_hasType`,
     `ManaSpendRestriction.allows_onlyForSpells_hasType_iff`,
     `Game.matchesProtectionQuality_cardType`,
     `Game.protectedFrom_cardType_of_mem`,
     `Game.protectedFrom_cardType_multi_source`,
     `Game.proposedManaSpend_spell_types`,
     `Game.restrictionAllowsProposed_onlyForSpells_hasType_iff`,
     `Game.restrictionAllowsProposed_onlyForSpells_multi_type_both`,
     `Game.proposedManaSpend_activatedAbility_sourceTypes`,
     `Game.restrictionAllowsProposed_onlyForAbilities_hasType_iff`,
     `Game.evalCastFilter_hasType`,
     `Game.evalCastFilter_hasType_spell`,
     `Game.evalCastFilter_artifactCreature_matches_both_spell_filters`,
     `Game.legalPermanentTargets_hasType_mem`,
     `Game.legalTargetsForDomainLeaf_battlefield_hasType_mem`,
     `Game.legalTargetsForDomainLeaf_stack_hasType_mem`,
     `Game.legalTargetsForDomainLeaf_exile_hasType_mem`,
     `Game.legalGraveyardCardTargets_hasType_mem`,
     `Game.legalTargetsForDomain_battlefield_hasType_multi_mem`,
     `Game.satisfiesGroupConstraint_shareCardType_iff`,
     `Game.satisfiesGroupConstraint_shareCardType_pair_iff`,
     `Game.satisfiesGroupConstraint_minCardTypes_single_multi`,
     `Game.evalTriggerPred_hasType`,
     `Game.matchCastAndTargetPattern_castTypedSpell_singleton_nonMatch_empty`,
     `Game.matchCastAndTargetPattern_castTypedSpell_singleton_hit_implies_hasType`,
     `Game.matchCastAndTargetPattern_copyTypedSpell_singleton_nonMatch_empty`,
     `Game.matchCastAndTargetPattern_copyTypedSpell_singleton_hit_implies_hasType`,
     `Game.matchZoneChangeOne_created_hasType_iff`,
     `Game.matchZoneAndResourcePattern_etb_created_hasType_iff`,
     `Game.matchZoneChangeOne_etb_moved_hasType_iff`,
     `Game.matchZoneAndResourcePattern_etb_moved_hasType_iff`,
     `Game.matchZoneChangeOne_dies_hasType_iff`,
     `Game.matchZoneAndResourcePattern_dies_hasType_iff`.

4. **CR 205.2c — Tokens Have Card Types Even Though They Aren't Cards
   (`Layer13.lean`, `EvalExprViews.lean`, `EvalExprCore.lean`, `Layer4.lean`,
   `Targeting.lean`, `State/ZoneReducers.lean`, `Tokens.lean`)**:
   - `Game.isDiscardableCard_token_false`,
     `EvalExpr.viewIsCard_live_token_false`,
     `EvalExpr.viewIsPermanentCard_live_token_false`,
     `EvalExpr.viewIsCard_lki_token_false`,
     `EvalExpr.evalObjectPredWith_live_token_isCard_false`,
     `EvalExpr.evalObjectPredWith_live_token_isToken_true`,
     `EvalExpr.evalObjectPredWith_live_token_hasType_and_not_card`,
     `Game.evalObjPredL4With_token_isCard_false`,
     `Game.evalObjPredL4With_token_hasType_and_not_card`,
     `Game.legalTargetsForDomainLeaf_battlefield_token_hasType_vs_card`,
     `Game.legalGraveyardCardTargets_token_not_mem`,
     `Game.predefinedTokenPrinted_has_permanent_cardType`,
     `Game.applyZoneCreatedEvent_token_hasTypes_notCard`,
     `Game.createOneTokenCommit_clean_hasTypes_notCard`,
     `Game.createOneTokenCommit_clean_live_types_notCard`.

5. **CR 205.2c — Copies of Spells Have Card Types Even Though They Aren't Cards
   (`Layer13.lean`, `EvalExprViews.lean`, `EvalExprCore.lean`, `Layer4.lean`,
   `Targeting.lean`, `State/ZoneReducers.lean`, `ResolutionEffects.lean`)**:
   - `Game.isDiscardableCard_copy_false`,
     `EvalExpr.viewIsCard_live_copy_false`,
     `EvalExpr.viewIsPermanentCard_live_copy_false`,
     `EvalExpr.viewIsCard_lki_stackCopy_false`,
     `EvalExpr.evalObjectPredWith_live_copy_isCard_false`,
     `EvalExpr.viewIsSpell_live_stackCopy_true`,
     `EvalExpr.evalObjectPredWith_live_stackCopy_hasType_and_not_card`,
     `Game.evalObjPredL4With_copy_isCard_false`,
     `Game.legalTargetsForDomainLeaf_stack_spellCopy_hasType_vs_card`,
     `Game.applyStackObjectEvent_copied_hasTypes_notCard`,
     `Game.copyStackSpellWithId_clean_hasTypes_notCard`,
     `Game.copyStackSpellWithId_clean_live_types_notCard`.

6. **CR 205.2c — Copies of Cards Have Card Types Even Though They Aren't Cards,
   & Typeless / Face-Down Contrasts (`Allocation.lean`, `Interpreter/Stack.lean`,
   `State/ZoneReducers.lean`, `Targeting.lean`, `Layer13.lean`, `Layer4.lean`)**:
   - `EvalExpr.viewIsCard_lki_offBfCopy_false`,
     `EvalExpr.viewIsCard_stackAbility_false`,
     `EvalExpr.viewIsCard_emblem_and_typeless_false`,
     `Game.legalTargetsForDomainLeaf_exile_cardCopy_hasType_vs_card`,
     `Game.applyZoneCreatedEvent_exiledCardCopy_hasTypes_notCard`,
     `Game.createPreparedCopy_clean_hasTypes_notCard`,
     `Game.createPreparedCopy_clean_live_types_notCard`,
     `Game.copySingleStackOrCardCollecting_cardCopy_clean_hasTypes_notCard`,
     `Game.copySingleStackOrCardCollecting_cardCopy_clean_live_types_notCard`,
     `Game.types_faceDownBattlefield_clean_eq_creature`,
     `Game.types_faceDownExiled_empty_still_card`.

7. **Concrete End-to-End Non-Vacuity Witnesses (CR 205.2a–c)**:
   - `Game.concrete_cr205_2a_all_fifteen_card_types_witness`,
     `Game.concrete_cr205_2b_multi_type_printed_and_layer4_witness`,
     `Game.concrete_cr205_2c_tokens_witness`,
     `Game.concrete_cr205_2c_spell_copy_witness`,
     `Game.concrete_cr205_2c_card_copy_witness`.
-/

namespace Mtg.Engine

/-! ### Private Local Instances & List/Array Helpers -/

private local instance instLawfulBEqCardTypeCT : LawfulBEq CardType where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private local instance instLawfulBEqZoneCT : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | cases h
      | (rename_i p q; cases p; cases q
         exact congrArg _ (congrArg PlayerId.mk (Nat.eq_of_beq_eq_true h)))
  rfl {a} := by
    cases a with
    | library p | hand p | graveyard p | outside p =>
      cases p; exact Nat.beq_refl _
    | battlefield | stack | exile | command | ante => rfl

private local instance instLawfulBEqObjectIdCT : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    have hn : _ = _ := Nat.eq_of_beq_eq_true h
    exact congrArg ObjectId.mk hn
  rfl {a} := by cases a; exact Nat.beq_refl _

private local instance instLawfulBEqTargetCT : LawfulBEq Target where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | cases h
      | (rename_i x y; cases x; cases y; exact congrArg _ (congrArg _ (Nat.eq_of_beq_eq_true h)))
  rfl {a} := by
    cases a with
    | player p | permanent p | card p => cases p; exact Nat.beq_refl _

private theorem array_contains_eq_true_iff_ct {α : Type} [BEq α] [LawfulBEq α]
    (xs : Array α) (x : α) :
    xs.contains x = true ↔ x ∈ xs := by
  rw [Array.contains, Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, heq⟩
    have hEq : x = xs[i] := eq_of_beq heq
    rw [hEq]
    exact Array.getElem_mem hi
  · intro hmem
    obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hmem
    exact ⟨i, hi, by rw [hget]; exact beq_self_eq_true x⟩

private theorem array_any_beq_iff_mem_ct {α : Type} [BEq α] [LawfulBEq α]
    (xs : Array α) (x : α) :
    xs.any (· == x) = true ↔ x ∈ xs := by
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, heq⟩
    have hEq : xs[i] = x := eq_of_beq heq
    rw [← hEq]
    exact Array.getElem_mem hi
  · intro hmem
    obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hmem
    exact ⟨i, hi, by rw [hget]; exact beq_self_eq_true x⟩

private theorem list_nodup_length_le_of_subset_ct {α : Type} [DecidableEq α]
    (xs ys : List α) (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ rest, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (ys.erase a) hnd.2 hsub'
    have hlen : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem pushUnique_cardType_mem_iff_ct (acc : Array CardType) (x t : CardType) :
    t ∈ EvalExpr.pushUnique acc x ↔ t ∈ acc ∨ t = x := by
  unfold EvalExpr.pushUnique
  by_cases h : acc.contains x = true
  · simp only [h, ↓reduceIte]
    have hx : x ∈ acc := (array_contains_eq_true_iff_ct acc x).mp h
    exact ⟨Or.inl, fun h' => h'.elim id (fun heq => heq ▸ hx)⟩
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, Array.mem_push]

private theorem pushUnique_cardType_nodup_ct (acc : Array CardType) (x : CardType)
    (hnd : acc.toList.Nodup) :
    (EvalExpr.pushUnique acc x).toList.Nodup := by
  unfold EvalExpr.pushUnique
  by_cases h : acc.contains x = true
  · simp only [h, ↓reduceIte]; exact hnd
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, Array.toList_push]
    have hnot : x ∉ acc.toList := by
      intro hm
      exact h ((array_contains_eq_true_iff_ct acc x).mpr (Array.mem_toList_iff.mp hm))
    rw [List.nodup_append]
    exact ⟨hnd, by simp, fun a ha b hb heq => by
      simp only [List.mem_singleton] at hb
      subst hb; subst heq; exact hnot ha⟩

private theorem foldl_pushUnique_cardType_nodup_ct (xs acc : Array CardType)
    (hnd : acc.toList.Nodup) :
    (xs.foldl EvalExpr.pushUnique acc).toList.Nodup := by
  rw [← Array.foldl_toList]
  generalize xs.toList = l
  induction l generalizing acc with
  | nil => exact hnd
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (EvalExpr.pushUnique acc x) (pushUnique_cardType_nodup_ct acc x hnd)

private theorem foldl_pushUnique_cardType_mem_iff_ct (xs acc : Array CardType) (t : CardType) :
    t ∈ xs.foldl EvalExpr.pushUnique acc ↔ t ∈ acc ∨ t ∈ xs := by
  rw [← Array.foldl_toList]
  have hlist : ∀ (l : List CardType) (a : Array CardType),
      t ∈ l.foldl EvalExpr.pushUnique a ↔ t ∈ a ∨ t ∈ l := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x rest ih =>
      intro a
      simp only [List.foldl_cons, ih, pushUnique_cardType_mem_iff_ct, List.mem_cons]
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

private theorem foldl_pushUnique_permanent_nodup_and_perm_ct (xs acc : Array CardType)
    (hnd : acc.toList.Nodup) (hp : ∀ t ∈ acc, t.isPermanentType = true) :
    let res := xs.foldl (fun a ct => if ct.isPermanentType then EvalExpr.pushUnique a ct else a) acc
    res.toList.Nodup ∧ ∀ t ∈ res, t.isPermanentType = true := by
  dsimp only
  rw [← Array.foldl_toList]
  generalize xs.toList = l
  induction l generalizing acc with
  | nil => exact ⟨hnd, hp⟩
  | cons x rest ih =>
    simp only [List.foldl_cons]
    cases hx : x.isPermanentType with
    | false => exact ih acc hnd hp
    | true =>
      refine ih (EvalExpr.pushUnique acc x) (pushUnique_cardType_nodup_ct acc x hnd) ?_
      intro t ht
      rcases (pushUnique_cardType_mem_iff_ct acc x t).mp ht with ha | rfl
      · exact hp t ha
      · exact hx

private theorem mem_pushUniqueTarget_ct (acc : Array Target) (x t : Target) :
    t ∈ Game.pushUniqueTarget acc x ↔ t ∈ acc ∨ t = x := by
  unfold Game.pushUniqueTarget
  by_cases h : acc.contains x = true
  · simp only [h, ↓reduceIte]
    have hx : x ∈ acc := (array_contains_eq_true_iff_ct acc x).mp h
    exact ⟨Or.inl, fun h' => h'.elim id (fun heq => heq ▸ hx)⟩
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, Array.mem_push]

private theorem mem_foldl_pushUniqueTarget_ct (xs acc : Array Target) (t : Target) :
    t ∈ xs.foldl Game.pushUniqueTarget acc ↔ t ∈ acc ∨ t ∈ xs := by
  rw [← Array.foldl_toList]
  have hlist : ∀ (l : List Target) (a : Array Target),
      t ∈ l.foldl Game.pushUniqueTarget a ↔ t ∈ a ∨ t ∈ l := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x rest ih =>
      intro a
      simp only [List.foldl_cons, ih, mem_pushUniqueTarget_ct, List.mem_cons]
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

private theorem str_map_toLower_eq_ct (s t : String)
    (h : s.toList.map Char.toLower = t.toList) : s.map Char.toLower = t :=
  String.toList_inj.mp (by rw [String.toList_map]; exact h)

/-- Lowercase canonical string for each of the 15 card types, usable without unfolding
`String.mapAux`. -/
private def cardTypeLowerStr : CardType → String
  | .artifact => "artifact"
  | .battle => "battle"
  | .creature => "creature"
  | .enchantment => "enchantment"
  | .instant => "instant"
  | .land => "land"
  | .planeswalker => "planeswalker"
  | .sorcery => "sorcery"
  | .kindred => "kindred"
  | .dungeon => "dungeon"
  | .plane => "plane"
  | .phenomenon => "phenomenon"
  | .vanguard => "vanguard"
  | .scheme => "scheme"
  | .conspiracy => "conspiracy"

private theorem cardType_englishName_toLower_ct (t : CardType) :
    t.englishName.map Char.toLower = cardTypeLowerStr t := by
  cases t <;> exact str_map_toLower_eq_ct _ _ (by decide)

private theorem cardType_pluralName_toLower_ct (t : CardType) :
    t.pluralName.map Char.toLower = t.pluralName := by
  cases t <;> exact str_map_toLower_eq_ct _ _ (by decide)

private theorem cardType_ofOracle?_of_lower_ct (s lo : String)
    (hlo : s.map Char.toLower = lo) :
    CardType.ofOracle? s =
      CardType.all.find? (fun t => cardTypeLowerStr t == lo || t.pluralName == lo) := by
  unfold CardType.ofOracle?
  rw [hlo]
  dsimp only
  congr 1
  funext t
  rw [cardType_englishName_toLower_ct t, cardType_pluralName_toLower_ct t]

/-! ## Section 1: CR 205.2a — The Fifteen Card Types, Naming, Parsing & Layer-3 Invariance -/

namespace CardType

/-- CR 205.2a: There are exactly 15 card types. -/
theorem all_length : CardType.all.length = 15 := rfl

/-- CR 205.2a: All 15 entries of `CardType.all` are pairwise distinct. -/
theorem all_nodup : CardType.all.Nodup := by decide

/-- CR 205.2a: Every `CardType` appears in `CardType.all`. -/
theorem mem_all (t : CardType) : t ∈ CardType.all := by
  cases t <;> decide

/-- CR 205.2a: Explicit 15-way exhaustiveness of `CardType`. -/
theorem eq_one_of_fifteen (t : CardType) :
    t = .artifact ∨ t = .battle ∨ t = .conspiracy ∨ t = .creature ∨
    t = .dungeon ∨ t = .enchantment ∨ t = .instant ∨ t = .kindred ∨
    t = .land ∨ t = .phenomenon ∨ t = .plane ∨ t = .planeswalker ∨
    t = .scheme ∨ t = .sorcery ∨ t = .vanguard := by
  cases t <;> simp

/-- CR 205.2a: Pigeonhole bound — any duplicate-free list of card types has length at most 15. -/
theorem nodup_length_le_fifteen (xs : List CardType) (hnd : xs.Nodup) :
    xs.length ≤ 15 :=
  all_length ▸ list_nodup_length_le_of_subset_ct xs CardType.all hnd (fun t _ => mem_all t)

/-- CR 205.2a: `CardType.all` lists the 15 card types in exact CR 205.2a alphabetical order. -/
theorem all_cr205_2a_order :
    CardType.all =
      [.artifact, .battle, .conspiracy, .creature, .dungeon, .enchantment, .instant,
       .kindred, .land, .phenomenon, .plane, .planeswalker, .scheme, .sorcery, .vanguard] := rfl

/-- CR 205.2a: `englishName` is injective across all 15 card types. -/
theorem englishName_injective {a b : CardType} (h : a.englishName = b.englishName) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [englishName] at h)

/-- CR 205.2a: `oracleWord` is injective across all 15 card types. -/
theorem oracleWord_injective {a b : CardType} (h : a.oracleWord = b.oracleWord) : a = b := by
  unfold oracleWord at h
  rw [cardType_englishName_toLower_ct a, cardType_englishName_toLower_ct b] at h
  cases a <;> cases b <;> first | rfl | (simp [cardTypeLowerStr] at h)

/-- CR 205.2a: `pluralName` is injective across all 15 card types. -/
theorem pluralName_injective {a b : CardType} (h : a.pluralName = b.pluralName) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [pluralName] at h)

/-- CR 205.2a: `ToString` formats every card type as its capitalized `englishName`. -/
theorem toString_eq_englishName (t : CardType) : toString t = t.englishName := rfl

/-- CR 205.2a: No card type's singular Oracle word collides with any card type's plural spelling. -/
theorem oracleWord_ne_pluralName (a b : CardType) : a.oracleWord ≠ b.pluralName := by
  unfold oracleWord
  rw [cardType_englishName_toLower_ct a]
  cases a <;> cases b <;> decide

/-- CR 205.2a: `CardType.ofOracle?` round-trips every capitalized `englishName`. -/
theorem ofOracle?_englishName (t : CardType) : CardType.ofOracle? t.englishName = some t := by
  rw [cardType_ofOracle?_of_lower_ct _ _ (cardType_englishName_toLower_ct t)]
  cases t <;> decide

/-- CR 205.2a: `CardType.ofOracle?` round-trips every lowercase `oracleWord`. -/
theorem ofOracle?_oracleWord (t : CardType) : CardType.ofOracle? t.oracleWord = some t := by
  unfold oracleWord
  rw [cardType_englishName_toLower_ct t]
  have hlo : (cardTypeLowerStr t).map Char.toLower = cardTypeLowerStr t := by
    cases t <;> exact str_map_toLower_eq_ct _ _ (by decide)
  rw [cardType_ofOracle?_of_lower_ct _ _ hlo]
  cases t <;> decide

/-- CR 205.2a: `CardType.ofOracle?` round-trips every plural spelling `pluralName`. -/
theorem ofOracle?_pluralName (t : CardType) : CardType.ofOracle? t.pluralName = some t := by
  rw [cardType_ofOracle?_of_lower_ct _ _ (cardType_pluralName_toLower_ct t)]
  cases t <;> decide

/-- CR 205.2a: `CardType.ofOracle?` is case-insensitive on uppercase singular card-type words. -/
theorem ofOracle?_englishName_upper (t : CardType) :
    CardType.ofOracle? (t.englishName.map Char.toUpper) = some t := by
  have hlo : (t.englishName.map Char.toUpper).map Char.toLower = cardTypeLowerStr t := by
    apply String.toList_inj.mp
    rw [String.toList_map, String.toList_map]
    cases t <;> decide
  rw [cardType_ofOracle?_of_lower_ct _ _ hlo]
  cases t <;> decide

/-- CR 205.2a: `CardType.ofOracle?` is case-insensitive on uppercase plural card-type words. -/
theorem ofOracle?_pluralName_upper (t : CardType) :
    CardType.ofOracle? (t.pluralName.map Char.toUpper) = some t := by
  have hlo : (t.pluralName.map Char.toUpper).map Char.toLower = t.pluralName := by
    apply String.toList_inj.mp
    rw [String.toList_map, String.toList_map]
    cases t <;> decide
  rw [cardType_ofOracle?_of_lower_ct _ _ hlo]
  cases t <;> decide

/-- CR 205.2a / 205.4a: No supertype (`Basic`, `Legendary`, `Ongoing`, `Snow`, `World`) is a card type. -/
theorem ofOracle?_supertype_none (s : Supertype) :
    CardType.ofOracle? s.englishName = none ∧ CardType.ofOracle? s.oracleWord = none := by
  have h1 : ∀ s : Supertype, CardType.ofOracle? s.englishName = none := by
    intro s
    cases s with
    | basic => rw [cardType_ofOracle?_of_lower_ct _ "basic" (str_map_toLower_eq_ct _ _ (by decide))]; decide
    | legendary => rw [cardType_ofOracle?_of_lower_ct _ "legendary" (str_map_toLower_eq_ct _ _ (by decide))]; decide
    | ongoing => rw [cardType_ofOracle?_of_lower_ct _ "ongoing" (str_map_toLower_eq_ct _ _ (by decide))]; decide
    | snow => rw [cardType_ofOracle?_of_lower_ct _ "snow" (str_map_toLower_eq_ct _ _ (by decide))]; decide
    | world => rw [cardType_ofOracle?_of_lower_ct _ "world" (str_map_toLower_eq_ct _ _ (by decide))]; decide
  have h2 : ∀ s : Supertype, CardType.ofOracle? s.oracleWord = none := by
    intro s
    unfold Supertype.oracleWord
    cases s with
    | basic =>
      dsimp only [Supertype.englishName]
      rw [str_map_toLower_eq_ct "Basic" "basic" (by decide),
          cardType_ofOracle?_of_lower_ct _ "basic" (str_map_toLower_eq_ct _ _ (by decide))]; decide
    | legendary =>
      dsimp only [Supertype.englishName]
      rw [str_map_toLower_eq_ct "Legendary" "legendary" (by decide),
          cardType_ofOracle?_of_lower_ct _ "legendary" (str_map_toLower_eq_ct _ _ (by decide))]; decide
    | ongoing =>
      dsimp only [Supertype.englishName]
      rw [str_map_toLower_eq_ct "Ongoing" "ongoing" (by decide),
          cardType_ofOracle?_of_lower_ct _ "ongoing" (str_map_toLower_eq_ct _ _ (by decide))]; decide
    | snow =>
      dsimp only [Supertype.englishName]
      rw [str_map_toLower_eq_ct "Snow" "snow" (by decide),
          cardType_ofOracle?_of_lower_ct _ "snow" (str_map_toLower_eq_ct _ _ (by decide))]; decide
    | world =>
      dsimp only [Supertype.englishName]
      rw [str_map_toLower_eq_ct "World" "world" (by decide),
          cardType_ofOracle?_of_lower_ct _ "world" (str_map_toLower_eq_ct _ _ (by decide))]; decide
  exact ⟨h1 s, h2 s⟩

/-- CR 205.2a / 205.3 / 308.3: Non-card-type words (subtypes, supertype-like/meta terms, legacy
`"tribal"`, and empty string) are rejected by `CardType.ofOracle?`. -/
theorem ofOracle?_nonCardType_none :
    CardType.ofOracle? "" = none ∧
    CardType.ofOracle? "permanent" = none ∧
    CardType.ofOracle? "spell" = none ∧
    CardType.ofOracle? "token" = none ∧
    CardType.ofOracle? "card" = none ∧
    CardType.ofOracle? "tribal" = none ∧
    CardType.ofOracle? "goblin" = none ∧
    CardType.ofOracle? "aura" = none ∧
    CardType.ofOracle? "equipment" = none ∧
    CardType.ofOracle? "saga" = none ∧
    CardType.ofOracle? "plains" = none := by
  have h : ∀ w : String, w.map Char.toLower = w →
      CardType.all.find? (fun t => cardTypeLowerStr t == w || t.pluralName == w) = none →
      CardType.ofOracle? w = none := fun w hlo hfind => by
    rw [cardType_ofOracle?_of_lower_ct w w hlo]; exact hfind
  exact ⟨
    h "" (str_map_toLower_eq_ct _ _ (by decide)) (by decide),
    h "permanent" (str_map_toLower_eq_ct _ _ (by decide)) (by decide),
    h "spell" (str_map_toLower_eq_ct _ _ (by decide)) (by decide),
    h "token" (str_map_toLower_eq_ct _ _ (by decide)) (by decide),
    h "card" (str_map_toLower_eq_ct _ _ (by decide)) (by decide),
    h "tribal" (str_map_toLower_eq_ct _ _ (by decide)) (by decide),
    h "goblin" (str_map_toLower_eq_ct _ _ (by decide)) (by decide),
    h "aura" (str_map_toLower_eq_ct _ _ (by decide)) (by decide),
    h "equipment" (str_map_toLower_eq_ct _ _ (by decide)) (by decide),
    h "saga" (str_map_toLower_eq_ct _ _ (by decide)) (by decide),
    h "plains" (str_map_toLower_eq_ct _ _ (by decide)) (by decide)⟩

/-- CR 205.2a / 110.4a: Exactly 6 of the 15 card types are permanent types. -/
theorem permanentTypes_length : (CardType.all.filter CardType.isPermanentType).length = 6 := rfl

/-- CR 205.2a / 304 / 307: Exactly 2 of the 15 card types are instant or sorcery. -/
theorem instantOrSorcery_length : (CardType.all.filter CardType.isInstantOrSorcery).length = 2 := rfl

/-- CR 205.2a: The remaining 7 card types (kindred, dungeon, plane, phenomenon, vanguard, scheme,
conspiracy) are neither permanent types nor instant/sorcery. -/
theorem nonPermanent_nonSpell_length :
    (CardType.all.filter fun t => !t.isPermanentType && !t.isInstantOrSorcery).length = 7 := rfl

end CardType

private theorem utf8ByteSize_ofList_ascii_ct (cs : List Char) (h : ∀ c ∈ cs, c.utf8Size = 1) :
    (String.ofList cs).utf8ByteSize = cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hsplit : String.ofList (c :: rest) = String.singleton c ++ String.ofList rest := by
      apply String.toList_inj.mp; simp [String.toList_append]
    rw [hsplit, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
        h c List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [Nat.add_comm]

private theorem utf8ByteSize_ascii_ct (s : String) (h : ∀ c ∈ s.toList, c.utf8Size = 1) :
    s.utf8ByteSize = s.toList.length := by
  have := utf8ByteSize_ofList_ascii_ct s.toList h
  simpa [String.ofList_toList] using this

private theorem rawPos_add_char_eq_ct (off : Nat) (c : Char) (hc : c.utf8Size = 1) :
    (⟨off⟩ : String.Pos.Raw) + c = ⟨off + 1⟩ := by
  change (⟨off + c.utf8Size⟩ : String.Pos.Raw) = ⟨off + 1⟩; rw [hc]

private theorem utf8GetAux_ascii_ct (cs : List Char) (off k : Nat)
    (h : ∀ c ∈ cs, c.utf8Size = 1) (hk : k < cs.length) :
    String.Pos.Raw.utf8GetAux cs ⟨off⟩ ⟨off + k⟩ = cs[k] := by
  induction cs generalizing off k with
  | nil => simp at hk
  | cons c rest ih =>
    cases k with
    | zero => simp [String.Pos.Raw.utf8GetAux]
    | succ k' =>
      have hc : c.utf8Size = 1 := h c List.mem_cons_self
      have hne : (⟨off⟩ : String.Pos.Raw) ≠ ⟨off + (k' + 1)⟩ := fun heq => by cases heq
      have hadd : (⟨off⟩ : String.Pos.Raw) + c = ⟨off + 1⟩ := rawPos_add_char_eq_ct off c hc
      simp only [String.Pos.Raw.utf8GetAux, hne, ↓reduceIte, hadd, List.getElem_cons_succ]
      have heqIdx : off + (k' + 1) = (off + 1) + k' := by omega
      rw [heqIdx]
      exact ih (off + 1) k' (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simp at hk; omega)

private theorem rawGet_ascii_ct (s : String) (k : Nat)
    (h : ∀ c ∈ s.toList, c.utf8Size = 1) (hk : k < s.toList.length) :
    (⟨k⟩ : String.Pos.Raw).get s = s.toList[k] := by
  simpa [String.Pos.Raw.get] using utf8GetAux_ascii_ct s.toList 0 k h hk

private theorem rawNext_ascii_ct (s : String) (k : Nat)
    (h : ∀ c ∈ s.toList, c.utf8Size = 1) (hk : k < s.toList.length) :
    (⟨k⟩ : String.Pos.Raw).next s = ⟨k + 1⟩ := by
  have hget := rawGet_ascii_ct s k h hk
  have hc : s.toList[k].utf8Size = 1 := h s.toList[k] (List.getElem_mem hk)
  unfold String.Pos.Raw.next; rw [hget]; exact rawPos_add_char_eq_ct k s.toList[k] hc

private theorem extract_go2_ascii_ct (cs : List Char) (off len : Nat)
    (h : ∀ c ∈ cs, c.utf8Size = 1) (hlen : len ≤ cs.length) :
    String.Pos.Raw.extract.go₂ cs ⟨off⟩ ⟨off + len⟩ = cs.take len := by
  induction cs generalizing off len with
  | nil =>
    have h0 : len = 0 := by simp at hlen; omega
    subst h0; simp [String.Pos.Raw.extract.go₂]
  | cons c rest ih =>
    cases len with
    | zero => simp [String.Pos.Raw.extract.go₂]
    | succ len' =>
      have hc : c.utf8Size = 1 := h c List.mem_cons_self
      have hne : (⟨off⟩ : String.Pos.Raw) ≠ ⟨off + (len' + 1)⟩ := fun heq => by cases heq
      have hadd : (⟨off⟩ : String.Pos.Raw) + c = ⟨off + 1⟩ := rawPos_add_char_eq_ct off c hc
      simp only [String.Pos.Raw.extract.go₂, hne, ↓reduceIte, hadd, List.take_succ_cons]
      have heqIdx : off + (len' + 1) = (off + 1) + len' := by omega
      rw [heqIdx]
      exact congrArg (c :: ·) (ih (off + 1) len' (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simp at hlen; omega))

private theorem extract_go1_ascii_ct (cs : List Char) (off b e : Nat)
    (h : ∀ c ∈ cs, c.utf8Size = 1) (hbe : b ≤ e) (he : e ≤ cs.length) :
    String.Pos.Raw.extract.go₁ cs ⟨off⟩ ⟨off + b⟩ ⟨off + e⟩ = (cs.drop b).take (e - b) := by
  induction cs generalizing off b e with
  | nil =>
    have hb0 : b = 0 := by simp at he; omega
    have he0 : e = 0 := by simp at he; omega
    subst hb0; subst he0; simp [String.Pos.Raw.extract.go₁]
  | cons c rest ih =>
    cases b with
    | zero =>
      simp only [Nat.add_zero, String.Pos.Raw.extract.go₁, ↓reduceIte, List.drop_zero, Nat.sub_zero]
      exact extract_go2_ascii_ct (c :: rest) off e h he
    | succ b' =>
      have hc : c.utf8Size = 1 := h c List.mem_cons_self
      have hne : (⟨off⟩ : String.Pos.Raw) ≠ ⟨off + (b' + 1)⟩ := fun heq => by cases heq
      have hadd : (⟨off⟩ : String.Pos.Raw) + c = ⟨off + 1⟩ := rawPos_add_char_eq_ct off c hc
      cases e with
      | zero => omega
      | succ e' =>
        simp only [String.Pos.Raw.extract.go₁, hne, ↓reduceIte, hadd, List.drop_succ_cons,
          Nat.succ_sub_succ_eq_sub]
        have hbIdx : off + (b' + 1) = (off + 1) + b' := by omega
        have heIdx : off + (e' + 1) = (off + 1) + e' := by omega
        rw [hbIdx, heIdx]
        exact ih (off + 1) b' e' (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega)
          (by simp at he; omega)

private theorem rawExtract_ascii_ct (s : String) (b e : Nat)
    (h : ∀ c ∈ s.toList, c.utf8Size = 1) (hbe : b ≤ e) (he : e ≤ s.toList.length) :
    (⟨b⟩ : String.Pos.Raw).extract s ⟨e⟩ = String.ofList ((s.toList.drop b).take (e - b)) := by
  unfold String.Pos.Raw.extract; dsimp only
  split
  · rename_i hge
    have hbeq : b = e := by have : b ≥ e := hge; omega
    subst hbeq; simp
  · exact congrArg String.ofList (by simpa using extract_go1_ascii_ct s.toList 0 b e h hbe he)

private def splitSpaceListGo : List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | c :: rest, cur, acc =>
    if c == ' ' then splitSpaceListGo rest [] (cur.reverse :: acc)
    else splitSpaceListGo rest (c :: cur) acc

private def splitSpaceChars (cs : List Char) : List String :=
  (splitSpaceListGo cs [] []).map String.ofList

private theorem splitSpaceListGo_eq_ct (cs : List Char) (cur : List Char) (acc : List (List Char)) :
    ∀ (s : String) (b i : Nat) (r : List String),
      (∀ c ∈ s.toList, c.utf8Size = 1) →
      b ≤ i → i ≤ s.toList.length →
      cs = s.toList.drop i →
      cur.reverse = (s.toList.drop b).take (i - b) →
      acc.map String.ofList = r →
      String.splitOnAux s " " ⟨b⟩ ⟨i⟩ 0 r =
        (splitSpaceListGo cs cur acc).map String.ofList := by
  induction cs generalizing cur acc with
  | nil =>
    intro s b i r hascii hbi hile hdrop hcur hacc
    have hiEq : i = s.toList.length := by
      have h0 : (s.toList.drop i).length = 0 := by rw [← hdrop]; rfl
      simp at h0; omega
    have hatEnd : (⟨i⟩ : String.Pos.Raw).atEnd s = true := by
      simp [String.Pos.Raw.atEnd, utf8ByteSize_ascii_ct s hascii, hiEq]
    unfold String.splitOnAux
    simp only [hatEnd, ↓reduceIte, splitSpaceListGo, List.map_reverse, List.map_cons, hacc]
    rw [rawExtract_ascii_ct s b i hascii hbi hile, ← hcur]
  | cons c rest ih =>
    intro s b i r hascii hbi hile hdrop hcur hacc
    have hilt : i < s.toList.length := by
      have hpos : (s.toList.drop i).length = rest.length + 1 := by rw [← hdrop]; rfl
      simp at hpos; omega
    have hatEnd : (⟨i⟩ : String.Pos.Raw).atEnd s = false := by
      simp [String.Pos.Raw.atEnd, utf8ByteSize_ascii_ct s hascii]; omega
    have hget : (⟨i⟩ : String.Pos.Raw).get s = c := by
      rw [rawGet_ascii_ct s i hascii hilt]
      have hcons : s.toList[i] :: s.toList.drop (i + 1) = c :: rest := by
        rw [← List.drop_eq_getElem_cons hilt, ← hdrop]
      exact (List.cons.inj hcons).1
    have hdropNext : rest = s.toList.drop (i + 1) := by
      have hcons : s.toList[i] :: s.toList.drop (i + 1) = c :: rest := by
        rw [← List.drop_eq_getElem_cons hilt, ← hdrop]
      exact (List.cons.inj hcons).2.symm
    have hnext : (⟨i⟩ : String.Pos.Raw).next s = ⟨i + 1⟩ := rawNext_ascii_ct s i hascii hilt
    have hsepGet : (0 : String.Pos.Raw).get " " = ' ' := rfl
    have hsepNext : (0 : String.Pos.Raw).next " " = ⟨1⟩ := rfl
    have hsepEnd : (⟨1⟩ : String.Pos.Raw).atEnd " " = true := rfl
    unfold String.splitOnAux
    simp only [hatEnd, Bool.false_eq_true, ↓reduceIte, hget, hsepGet]
    by_cases hsp : (c == ' ') = true
    · have hunoff : (⟨i + 1⟩ : String.Pos.Raw).unoffsetBy ⟨1⟩ = ⟨i⟩ := by
        simp [String.Pos.Raw.unoffsetBy]
      simp only [hsp, ↓reduceIte, hnext, hsepNext, hsepEnd, hunoff, splitSpaceListGo]
      apply ih [] (cur.reverse :: acc) s (i + 1) (i + 1)
        ((⟨b⟩ : String.Pos.Raw).extract s ⟨i⟩ :: r) hascii (Nat.le_refl _)
        (by omega) hdropNext (by simp)
      simp only [List.map_cons, hacc, rawExtract_ascii_ct s b i hascii hbi hile, ← hcur]
    · have hunoff0 : (⟨i⟩ : String.Pos.Raw).unoffsetBy 0 = ⟨i⟩ := by
        simp [String.Pos.Raw.unoffsetBy]
      have hspF : (c == ' ') = false := Bool.eq_false_iff.mpr hsp
      simp only [hspF, Bool.false_eq_true, ↓reduceIte, hunoff0, hnext, splitSpaceListGo]
      have hcurNext : (c :: cur).reverse = (s.toList.drop b).take (i + 1 - b) := by
        rw [List.reverse_cons, hcur]
        have hlen : i - b < (s.toList.drop b).length := by simp; omega
        have hsub : i + 1 - b = (i - b) + 1 := by omega
        rw [hsub, List.take_succ_eq_append_getElem hlen]
        have helem : (s.toList.drop b)[i - b] = c := by
          simp only [List.getElem_drop]
          have hadd : b + (i - b) = i := by omega
          simp only [hadd]
          have hcons : s.toList[i] :: s.toList.drop (i + 1) = c :: rest := by
            rw [← List.drop_eq_getElem_cons hilt, ← hdrop]
          exact (List.cons.inj hcons).1
        rw [helem]
      exact ih (c :: cur) acc s b (i + 1) r hascii (by omega) (by omega) hdropNext hcurNext hacc

private theorem splitOn_space_ascii_ct (s : String) (hascii : ∀ c ∈ s.toList, c.utf8Size = 1) :
    s.splitOn " " = splitSpaceChars s.toList := by
  unfold String.splitOn splitSpaceChars
  have hne : (" " == "") = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact splitSpaceListGo_eq_ct s.toList [] [] s 0 0 [] hascii (Nat.le_refl _) (Nat.zero_le _)
    (by simp) (by simp) rfl

private theorem splitOnAux_noSep2_ascii_ct (sep : String) (c0 c1 : Char)
    (hg0 : (0 : String.Pos.Raw).get sep = c0)
    (hn0 : (0 : String.Pos.Raw).next sep = ⟨1⟩)
    (hne0 : (⟨1⟩ : String.Pos.Raw).atEnd sep = false)
    (hg1 : (⟨1⟩ : String.Pos.Raw).get sep = c1)
    (s : String) (hascii : ∀ c ∈ s.toList, c.utf8Size = 1)
    (hno1 : ∀ c ∈ s.toList, c ≠ c1)
    (rem : Nat) :
    ∀ (i : Nat),
      i + rem = s.toList.length →
      (String.splitOnAux s sep 0 ⟨i⟩ 0 []).length = 1 := by
  induction rem with
  | zero =>
    intro i hlen
    have hiEq : i = s.toList.length := by omega
    have hatEnd : (⟨i⟩ : String.Pos.Raw).atEnd s = true := by
      simp [String.Pos.Raw.atEnd, utf8ByteSize_ascii_ct s hascii, hiEq]
    unfold String.splitOnAux
    simp [hatEnd]
  | succ rem' ih =>
    intro i hlen
    have hilt : i < s.toList.length := by omega
    have hatEnd : (⟨i⟩ : String.Pos.Raw).atEnd s = false := by
      simp [String.Pos.Raw.atEnd, utf8ByteSize_ascii_ct s hascii]; omega
    have hget : (⟨i⟩ : String.Pos.Raw).get s = s.toList[i] := rawGet_ascii_ct s i hascii hilt
    have hnext : (⟨i⟩ : String.Pos.Raw).next s = ⟨i + 1⟩ := rawNext_ascii_ct s i hascii hilt
    unfold String.splitOnAux
    simp only [hatEnd, Bool.false_eq_true, ↓reduceIte, hget, hg0, hn0, hne0]
    by_cases heq : (s.toList[i] == c0) = true
    · simp only [heq, ↓reduceIte, hnext]
      -- Step one more iteration at `(i + 1, j = 1)`: either at end, or char ≠ c1 so resets to `(i + 1, j = 0)`.
      cases rem' with
      | zero =>
        have hiEq : i + 1 = s.toList.length := by omega
        have hatEnd1 : (⟨i + 1⟩ : String.Pos.Raw).atEnd s = true := by
          simp [String.Pos.Raw.atEnd, utf8ByteSize_ascii_ct s hascii, hiEq]
        unfold String.splitOnAux
        simp [hatEnd1]
      | succ rem'' =>
        have hilt1 : i + 1 < s.toList.length := by omega
        have hatEnd1 : (⟨i + 1⟩ : String.Pos.Raw).atEnd s = false := by
          simp [String.Pos.Raw.atEnd, utf8ByteSize_ascii_ct s hascii]; omega
        have hget1 : (⟨i + 1⟩ : String.Pos.Raw).get s = s.toList[i + 1] := rawGet_ascii_ct s (i + 1) hascii hilt1
        have hne1 : (s.toList[i + 1] == c1) = false :=
          beq_false_of_ne (hno1 s.toList[i + 1] (List.getElem_mem hilt1))
        have hunoff1 : (⟨i + 1⟩ : String.Pos.Raw).unoffsetBy ⟨1⟩ = ⟨i⟩ := by
          simp [String.Pos.Raw.unoffsetBy]
        unfold String.splitOnAux
        simp only [hatEnd1, Bool.false_eq_true, ↓reduceIte, hget1, hg1, hne1, hunoff1, hnext]
        exact ih (i + 1) (by omega)
    · have hunoff0 : (⟨i⟩ : String.Pos.Raw).unoffsetBy 0 = ⟨i⟩ := by simp [String.Pos.Raw.unoffsetBy]
      simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte, hunoff0, hnext]
      exact ih (i + 1) (by omega)

private theorem splitOn_emDash_len_one_ct (s : String) (hascii : ∀ c ∈ s.toList, c.utf8Size = 1) :
    (s.splitOn " — ").length ≤ 1 := by
  have hno : ∀ c ∈ s.toList, c ≠ '—' := fun c hc heq => by
    have h1 := hascii c hc
    rw [heq] at h1; exact absurd h1 (by decide)
  unfold String.splitOn
  have hne : (" — " == "") = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have h := splitOnAux_noSep2_ascii_ct " — " ' ' '—' rfl rfl rfl rfl s hascii hno s.toList.length 0 (by omega)
  change (s.splitOnAux " — " 0 ⟨0⟩ 0 []).length ≤ 1
  omega

private theorem splitOn_hyphen_len_one_ct (s : String) (hascii : ∀ c ∈ s.toList, c.utf8Size = 1)
    (hnoHyphen : ∀ c ∈ s.toList, c ≠ '-') :
    (s.splitOn " - ").length ≤ 1 := by
  unfold String.splitOn
  have hne : (" - " == "") = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have h := splitOnAux_noSep2_ascii_ct " - " ' ' '-' rfl rfl rfl rfl s hascii hnoHyphen s.toList.length 0 (by omega)
  change (s.splitOnAux " - " 0 ⟨0⟩ 0 []).length ≤ 1
  omega

private theorem startsWith_false_of_take_ne_ct (s p : String)
    (hne : (s.toList.take p.toList.length == p.toList) = false) :
    s.startsWith p = false := by
  cases hs : s.startsWith p with
  | false => rfl
  | true =>
    rcases String.startsWith_string_iff.mp hs with ⟨u, hu⟩
    have htake : s.toList.take p.toList.length = p.toList := by
      rw [← hu, List.take_left]
    rw [htake] at hne
    simp at hne

private theorem splitSpaceListGo_noSpace_append_ct (a rest cur : List Char) (acc : List (List Char))
    (hno : ∀ c ∈ a, c ≠ ' ') :
    splitSpaceListGo (a ++ rest) cur acc = splitSpaceListGo rest (a.reverse ++ cur) acc := by
  induction a generalizing cur with
  | nil => rfl
  | cons c cs ih =>
    have hne : (c == ' ') = false := beq_false_of_ne (hno c List.mem_cons_self)
    simp only [List.cons_append, splitSpaceListGo, hne, Bool.false_eq_true, ↓reduceIte,
      List.reverse_cons, List.append_assoc]
    exact ih (c :: cur) (fun x hx => hno x (List.mem_cons_of_mem c hx))

private theorem splitSpaceChars_two_words_ct (s1 s2 : String)
    (h1 : ∀ c ∈ s1.toList, c ≠ ' ') (h2 : ∀ c ∈ s2.toList, c ≠ ' ') :
    splitSpaceChars (s1 ++ " " ++ s2).toList = [s1, s2] := by
  unfold splitSpaceChars
  have hl : (s1 ++ " " ++ s2).toList = s1.toList ++ (' ' :: s2.toList) := by
    simp [String.toList_append]
  rw [hl, splitSpaceListGo_noSpace_append_ct s1.toList (' ' :: s2.toList) [] [] h1]
  simp only [splitSpaceListGo, beq_self_eq_true, ↓reduceIte, List.append_nil, List.reverse_reverse]
  have h2' := splitSpaceListGo_noSpace_append_ct s2.toList [] [] [s1.toList] h2
  rw [List.append_nil] at h2'
  rw [h2']
  simp [splitSpaceListGo]

namespace Parser

private theorem trimAscii_copy_eq_self_ct (s : String)
    (hstart : s.toList.head?.all (fun c => !c.isWhitespace) = true)
    (hend : s.toList.getLast?.all (fun c => !c.isWhitespace) = true) :
    s.trimAscii.copy = s := by
  have hs : s.startsWith Char.isWhitespace = false := by
    rw [String.startsWith_bool_eq_head?]
    cases hl : s.toList with
    | nil => rfl
    | cons c rest =>
      rw [hl] at hstart
      simp only [List.head?_cons, Option.all_some, Bool.not_eq_true'] at hstart
      simp [hstart]
  have he : s.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    cases hl : s.toList.getLast? with
    | none => rfl
    | some c =>
      rw [hl] at hend
      simp only [Option.all_some, Bool.not_eq_true'] at hend
      simp [hend]
  change (s.toSlice.trimAsciiStart.trimAsciiEnd).copy = s
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice, String.dropWhile_eq_toSlice hs,
      String.Slice.dropEndWhile_eq_self he, String.copy_toSlice]

private theorem supertype_englishName_toLower_ct (s : Supertype) :
    s.englishName.map Char.toLower = match s with
      | .basic => "basic"
      | .legendary => "legendary"
      | .ongoing => "ongoing"
      | .snow => "snow"
      | .world => "world" := by
  cases s <;> exact str_map_toLower_eq_ct _ _ (by decide)

private theorem supertype_ofOracle?_cardType_none_ct (t : CardType) :
    Supertype.ofOracle? t.englishName = none := by
  unfold Supertype.ofOracle?
  rw [cardType_englishName_toLower_ct t]
  have hfn : (fun s : Supertype => s.englishName.map Char.toLower == cardTypeLowerStr t) =
      (fun s : Supertype =>
        (match s with
          | .basic => "basic"
          | .legendary => "legendary"
          | .ongoing => "ongoing"
          | .snow => "snow"
          | .world => "world") == cardTypeLowerStr t) := by
    funext s; rw [supertype_englishName_toLower_ct s]
  dsimp only; rw [hfn]
  cases t <;> decide

private theorem supertype_ofOracle?_englishName_ct (s : Supertype) :
    Supertype.ofOracle? s.englishName = some s := by
  unfold Supertype.ofOracle?
  rw [supertype_englishName_toLower_ct s]
  have hfn : ∀ lo : String, (fun s' : Supertype => s'.englishName.map Char.toLower == lo) =
      (fun s' : Supertype =>
        (match s' with
          | .basic => "basic"
          | .legendary => "legendary"
          | .ongoing => "ongoing"
          | .snow => "snow"
          | .world => "world") == lo) := by
    intro lo; funext s'; rw [supertype_englishName_toLower_ct s']
  dsimp only; rw [hfn]
  cases s <;> decide

private theorem splitPrintedSubtypes_empty_ct (types : Array CardType) :
    splitPrintedSubtypes types "" = #[] := by
  unfold splitPrintedSubtypes normalizeApostrophes
  have ht : ("".trimAscii).copy = "" := trimAscii_copy_eq_self_ct "" rfl rfl
  simp [ht]

end Parser

private theorem forIn'_range_one_id_ct {β : Type} (n : Nat) (hn : n = 1) (init : β)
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

private theorem forIn_range_one_id_ct {β : Type} (init : β)
    (f : Nat → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) [:1] init f =
      match (f 0 init).run with
      | .done b => pure b
      | .yield b => pure b := by
  change forIn [0:1] init f = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure]
  cases f 0 init <;> rfl

namespace Parser

private theorem parseTypeLine_noDash_eq_ct (line lo : String)
    (htrim : line.trimAscii.copy = line)
    (hlo : OracleNorm.lowerAscii line = lo)
    (hnoEmb : (lo == "emblem") = false)
    (hnoSum : lo.startsWith "summon " = false)
    (hnoPoly : lo.startsWith "poly " = false)
    (hnoEm : (line.splitOn " — ").length ≤ 1)
    (hnoHy : (line.splitOn " - ").length ≤ 1) :
    Parser.parseTypeLine line =
      let words := (line.splitOn " ").filter (· != "")
      if words.isEmpty then .error s!"empty type line: {line}"
      else Id.run do
        let mut supers : Array Supertype := #[]
        let mut types : Array CardType := #[]
        for w in words do
          match parseSupertype w with
          | some s => supers := supers.push s
          | none =>
            match parseCardType w with
            | some t => types := types.push t
            | none => return .error s!"unknown type-line word '{w}' in: {line}"
        if types.isEmpty then return .error s!"type line has no card type: {line}"
        return .ok (supers, types, #[]) := by
  unfold Parser.parseTypeLine
  simp only [htrim, hlo, hnoEmb, hnoSum, hnoPoly, Bool.false_eq_true, ↓reduceIte,
    Nat.not_lt.mpr hnoEm, Nat.not_lt.mpr hnoHy]
  split
  · rfl
  · simp only [Id.run, bind, pure, splitPrintedSubtypes_empty_ct]
    rfl

/-- CR 205.2a: Stage-1 `Parser.parseCardType` delegates directly to `CardType.ofOracle?`. -/
theorem parseCardType_eq_ofOracle? (w : String) :
    Parser.parseCardType w = CardType.ofOracle? w := rfl

/-- CR 205.2a: `Parser.parseCardType` accepts every CR 205.2a card type. -/
theorem parseCardType_englishName (t : CardType) :
    Parser.parseCardType t.englishName = some t :=
  CardType.ofOracle?_englishName t

/-- CR 205.2a: `Parser.parseTypeLine` parses every single CR 205.2a card type cleanly. -/
theorem parseTypeLine_single_cardType (t : CardType) :
    Parser.parseTypeLine t.englishName = .ok (#[], #[t], #[]) := by
  have hascii : ∀ c ∈ t.englishName.toList, c.utf8Size = 1 := by cases t <;> decide
  have hnoHy : ∀ c ∈ t.englishName.toList, c ≠ '-' := by cases t <;> decide
  have htrim : t.englishName.trimAscii.copy = t.englishName :=
    trimAscii_copy_eq_self_ct t.englishName (by cases t <;> decide) (by cases t <;> decide)
  have hlo : OracleNorm.lowerAscii t.englishName = cardTypeLowerStr t :=
    cardType_englishName_toLower_ct t
  have hnoEmb : (cardTypeLowerStr t == "emblem") = false := by cases t <;> decide
  have hnoSum : (cardTypeLowerStr t).startsWith "summon " = false :=
    startsWith_false_of_take_ne_ct _ _ (by cases t <;> decide)
  have hnoPoly : (cardTypeLowerStr t).startsWith "poly " = false :=
    startsWith_false_of_take_ne_ct _ _ (by cases t <;> decide)
  have hnoEm : (t.englishName.splitOn " — ").length ≤ 1 := splitOn_emDash_len_one_ct _ hascii
  have hnoHyL : (t.englishName.splitOn " - ").length ≤ 1 := splitOn_hyphen_len_one_ct _ hascii hnoHy
  have hwords : (t.englishName.splitOn " ").filter (· != "") = [t.englishName] := by
    rw [splitOn_space_ascii_ct _ hascii]; cases t <;> decide
  rw [parseTypeLine_noDash_eq_ct t.englishName (cardTypeLowerStr t) htrim hlo hnoEmb hnoSum hnoPoly hnoEm hnoHyL]
  simp only [hwords, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  simp only [Id.run, List.forIn_cons, List.forIn_nil, parseSupertype, parseCardType,
    supertype_ofOracle?_cardType_none_ct, CardType.ofOracle?_englishName,
    pure, bind]
  rfl

/-- CR 205.2a–b: `Parser.parseTypeLine` parses any two CR 205.2a card types written on a single
type line (e.g. `"Artifact Creature"`, `"Enchantment Creature"`, `"Kindred Instant"`). -/
theorem parseTypeLine_multi_cardTypes (t1 t2 : CardType) :
    Parser.parseTypeLine (t1.englishName ++ " " ++ t2.englishName) = .ok (#[], #[t1, t2], #[]) := by
  have hascii1 : ∀ c ∈ t1.englishName.toList, c.utf8Size = 1 := by cases t1 <;> decide
  have hascii2 : ∀ c ∈ t2.englishName.toList, c.utf8Size = 1 := by cases t2 <;> decide
  have hnoHy1 : ∀ c ∈ t1.englishName.toList, c ≠ '-' := by cases t1 <;> decide
  have hnoHy2 : ∀ c ∈ t2.englishName.toList, c ≠ '-' := by cases t2 <;> decide
  have hnoSp1 : ∀ c ∈ t1.englishName.toList, c ≠ ' ' := by cases t1 <;> decide
  have hnoSp2 : ∀ c ∈ t2.englishName.toList, c ≠ ' ' := by cases t2 <;> decide
  have hne1 : t1.englishName.toList ≠ [] := by cases t1 <;> decide
  have hne2 : t2.englishName.toList ≠ [] := by cases t2 <;> decide
  have hascii : ∀ c ∈ (t1.englishName ++ " " ++ t2.englishName).toList, c.utf8Size = 1 := by
    intro c hc
    rw [String.toList_append, String.toList_append] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · rcases List.mem_append.mp h1 with h11 | h12
      · exact hascii1 c h11
      · exact (by decide : ∀ x ∈ (" ").toList, x.utf8Size = 1) c h12
    · exact hascii2 c h2
  have hnoHy : ∀ c ∈ (t1.englishName ++ " " ++ t2.englishName).toList, c ≠ '-' := by
    intro c hc
    rw [String.toList_append, String.toList_append] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · rcases List.mem_append.mp h1 with h11 | h12
      · exact hnoHy1 c h11
      · exact (by decide : ∀ x ∈ (" ").toList, x ≠ '-') c h12
    · exact hnoHy2 c h2
  have htrim : (t1.englishName ++ " " ++ t2.englishName).trimAscii.copy =
      t1.englishName ++ " " ++ t2.englishName := by
    apply trimAscii_copy_eq_self_ct
    · have hh1 : t1.englishName.toList.head?.all (fun c => !c.isWhitespace) = true := by
        cases t1 <;> decide
      cases h1 : t1.englishName.toList with
      | nil => exact absurd h1 hne1
      | cons c rest =>
        rw [h1] at hh1
        simp only [String.toList_append, h1, List.cons_append, List.head?_cons]
        exact hh1
    · have hl2 : t2.englishName.toList.getLast?.all (fun c => !c.isWhitespace) = true := by
        cases t2 <;> decide
      rw [String.toList_append, String.toList_append, List.getLast?_append]
      cases hgl : t2.englishName.toList.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne2
      | some c =>
        rw [hgl] at hl2
        exact hl2
  have hlo : OracleNorm.lowerAscii (t1.englishName ++ " " ++ t2.englishName) =
      cardTypeLowerStr t1 ++ " " ++ cardTypeLowerStr t2 := by
    unfold OracleNorm.lowerAscii
    apply String.toList_inj.mp
    rw [String.toList_map]
    simp only [String.toList_append, List.map_append]
    have h1 : t1.englishName.toList.map Char.toLower = (cardTypeLowerStr t1).toList := by
      rw [← String.toList_map, cardType_englishName_toLower_ct t1]
    have h2 : t2.englishName.toList.map Char.toLower = (cardTypeLowerStr t2).toList := by
      rw [← String.toList_map, cardType_englishName_toLower_ct t2]
    have hsp : (" ").toList.map Char.toLower = (" ").toList := by decide
    rw [h1, h2, hsp]
  have hnoEmb : (cardTypeLowerStr t1 ++ " " ++ cardTypeLowerStr t2 == "emblem") = false := by
    apply beq_false_of_ne
    intro heq
    have hmem : ' ' ∈ ("emblem").toList := by
      rw [← heq, String.toList_append, String.toList_append]
      simp
    exact absurd hmem (by decide)
  have hlen1 : 4 ≤ (cardTypeLowerStr t1).toList.length := by cases t1 <;> decide
  have hnoSum : (cardTypeLowerStr t1 ++ " " ++ cardTypeLowerStr t2).startsWith "summon " = false := by
    cases hs : (cardTypeLowerStr t1 ++ " " ++ cardTypeLowerStr t2).startsWith "summon " with
    | false => rfl
    | true =>
      rcases String.startsWith_string_iff.mp hs with ⟨u, hu⟩
      have htake4 : (cardTypeLowerStr t1 ++ " " ++ cardTypeLowerStr t2).toList.take 4 =
          ("summon ").toList.take 4 := by
        rw [← hu, List.take_append_of_le_length (by decide)]
      rw [String.toList_append, String.toList_append, List.append_assoc,
          List.take_append_of_le_length hlen1] at htake4
      have hne4 : (cardTypeLowerStr t1).toList.take 4 ≠ ("summon ").toList.take 4 := by
        cases t1 <;> decide
      exact absurd htake4 hne4
  have hnoPoly : (cardTypeLowerStr t1 ++ " " ++ cardTypeLowerStr t2).startsWith "poly " = false := by
    cases hs : (cardTypeLowerStr t1 ++ " " ++ cardTypeLowerStr t2).startsWith "poly " with
    | false => rfl
    | true =>
      rcases String.startsWith_string_iff.mp hs with ⟨u, hu⟩
      have htake4 : (cardTypeLowerStr t1 ++ " " ++ cardTypeLowerStr t2).toList.take 4 =
          ("poly ").toList.take 4 := by
        rw [← hu, List.take_append_of_le_length (by decide)]
      rw [String.toList_append, String.toList_append, List.append_assoc,
          List.take_append_of_le_length hlen1] at htake4
      have hne4 : (cardTypeLowerStr t1).toList.take 4 ≠ ("poly ").toList.take 4 := by
        cases t1 <;> decide
      exact absurd htake4 hne4
  have hnoEm : ((t1.englishName ++ " " ++ t2.englishName).splitOn " — ").length ≤ 1 :=
    splitOn_emDash_len_one_ct _ hascii
  have hnoHyL : ((t1.englishName ++ " " ++ t2.englishName).splitOn " - ").length ≤ 1 :=
    splitOn_hyphen_len_one_ct _ hascii hnoHy
  have hwords : ((t1.englishName ++ " " ++ t2.englishName).splitOn " ").filter (· != "") =
      [t1.englishName, t2.englishName] := by
    rw [splitOn_space_ascii_ct _ hascii, splitSpaceChars_two_words_ct _ _ hnoSp1 hnoSp2]
    have hneS1 : (t1.englishName != "") = true := by cases t1 <;> decide
    have hneS2 : (t2.englishName != "") = true := by cases t2 <;> decide
    simp [hneS1, hneS2]
  rw [parseTypeLine_noDash_eq_ct _ _ htrim hlo hnoEmb hnoSum hnoPoly hnoEm hnoHyL]
  simp only [hwords, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  simp only [Id.run, List.forIn_cons, List.forIn_nil, parseSupertype, parseCardType,
    supertype_ofOracle?_cardType_none_ct, CardType.ofOracle?_englishName,
    pure, bind]
  rfl

/-- CR 205.2a / 205.4a: A type line containing only a supertype and no card type is rejected. -/
theorem parseTypeLine_supertype_only_error (s : Supertype) :
    (Parser.parseTypeLine s.englishName).isOk = false := by
  have hascii : ∀ c ∈ s.englishName.toList, c.utf8Size = 1 := by cases s <;> decide
  have hnoHy : ∀ c ∈ s.englishName.toList, c ≠ '-' := by cases s <;> decide
  have htrim : s.englishName.trimAscii.copy = s.englishName :=
    trimAscii_copy_eq_self_ct s.englishName (by cases s <;> decide) (by cases s <;> decide)
  have hlo := supertype_englishName_toLower_ct s
  have hnoEmb : (OracleNorm.lowerAscii s.englishName == "emblem") = false := by
    unfold OracleNorm.lowerAscii; rw [hlo]; cases s <;> decide
  have hnoSum : (OracleNorm.lowerAscii s.englishName).startsWith "summon " = false := by
    unfold OracleNorm.lowerAscii; rw [hlo]
    exact startsWith_false_of_take_ne_ct _ _ (by cases s <;> decide)
  have hnoPoly : (OracleNorm.lowerAscii s.englishName).startsWith "poly " = false := by
    unfold OracleNorm.lowerAscii; rw [hlo]
    exact startsWith_false_of_take_ne_ct _ _ (by cases s <;> decide)
  have hnoEm : (s.englishName.splitOn " — ").length ≤ 1 := splitOn_emDash_len_one_ct _ hascii
  have hnoHyL : (s.englishName.splitOn " - ").length ≤ 1 := splitOn_hyphen_len_one_ct _ hascii hnoHy
  have hwords : (s.englishName.splitOn " ").filter (· != "") = [s.englishName] := by
    rw [splitOn_space_ascii_ct _ hascii]; cases s <;> decide
  rw [parseTypeLine_noDash_eq_ct s.englishName (OracleNorm.lowerAscii s.englishName)
        htrim rfl hnoEmb hnoSum hnoPoly hnoEm hnoHyL]
  simp only [hwords, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  simp only [Id.run, List.forIn_cons, List.forIn_nil, parseSupertype,
    supertype_ofOracle?_englishName_ct, pure, bind]
  rfl

/-- CR 205.2a: An empty type line is rejected. -/
theorem parseTypeLine_empty_error :
    (Parser.parseTypeLine "").isOk = false := by
  have hascii : ∀ c ∈ ("").toList, c.utf8Size = 1 := by decide
  have hnoHy : ∀ c ∈ ("").toList, c ≠ '-' := by decide
  have htrim : "".trimAscii.copy = "" := trimAscii_copy_eq_self_ct "" rfl rfl
  have hlo : OracleNorm.lowerAscii "" = "" := str_map_toLower_eq_ct "" "" rfl
  have hwords : ("".splitOn " ").filter (· != "") = [] := by
    rw [splitOn_space_ascii_ct "" hascii]; decide
  rw [parseTypeLine_noDash_eq_ct "" "" htrim hlo rfl
      (startsWith_false_of_take_ne_ct "" "summon " (by decide))
      (startsWith_false_of_take_ne_ct "" "poly " (by decide))
      (splitOn_emDash_len_one_ct "" hascii) (splitOn_hyphen_len_one_ct "" hascii hnoHy)]
  simp [hwords, Except.isOk, Except.toBool]

end Parser

namespace TypeSetMod

/-- CR 205.2a / 612.2: Layer-3 text-changing effects (`HasTextChange`) never modify the card
types (`types` or `removeTypes`) of a `TypeSetMod` (text changes only alter colors and subtypes). -/
theorem applyTextChanges_preserves_cardTypes (tcs : Array TextChange) (m : TypeSetMod) :
    (HasTextChange.applyTextChanges tcs m).types = m.types ∧
    (HasTextChange.applyTextChanges tcs m).removeTypes = m.removeTypes := by
  change (if tcs.isEmpty then m else
      { m with
        subtypes := HasTextChange.applyTextChanges tcs m.subtypes
        removeSubtypes := HasTextChange.applyTextChanges tcs m.removeSubtypes }).types = m.types ∧
    (if tcs.isEmpty then m else
      { m with
        subtypes := HasTextChange.applyTextChanges tcs m.subtypes
        removeSubtypes := HasTextChange.applyTextChanges tcs m.removeSubtypes }).removeTypes = m.removeTypes
  split <;> exact ⟨rfl, rfl⟩

end TypeSetMod

namespace ExprTransform

/-- CR 205.2a: The identity `ExprTransform` (`{}`) preserves `ObjectPred.hasType t`. -/
theorem default_mapObjectPred_hasType (t : CardType) :
    ({} : ExprTransform).mapObjectPred (.hasType t) = .hasType t := by
  rw [ExprTransform.mapObjectPred.eq_def]; rfl

/-- CR 205.2a–b: The identity `ExprTransform` (`{}`) preserves `ValueExpr.cardTypeCount e`
when `e` is fixed. -/
theorem default_mapValueExpr_cardTypeCount (e : ObjectExpr)
    (he : ({} : ExprTransform).mapObjectExpr e = e) :
    ({} : ExprTransform).mapValueExpr (.cardTypeCount e) = .cardTypeCount e := by
  rw [ExprTransform.mapValueExpr.eq_def]
  dsimp only [ExprFold.valueExprSingleObj?, rebuildValueExprSingleObj]
  rw [he]; rfl

end ExprTransform

/-! ## Section 2: CR 205.2b — Printed Multi-Type Cards, Layer 4 & Runtime `Game.types` -/

namespace CardDef

/-- CR 205.2a–b: `CardDef.hasType c t` holds iff `t ∈ c.types`. -/
theorem hasType_iff (c : CardDef) (t : CardType) :
    c.hasType t = true ↔ t ∈ c.types :=
  array_any_beq_iff_mem_ct c.types t

/-- CR 205.2b: A printed multi-type card `#[t1, t2]` satisfies `hasType t1`. -/
theorem hasType_multi_left (c : CardDef) (t1 t2 : CardType) (ht : c.types = #[t1, t2]) :
    c.hasType t1 = true :=
  (hasType_iff c t1).mpr (by rw [ht]; simp)

/-- CR 205.2b: A printed multi-type card `#[t1, t2]` satisfies `hasType t2`. -/
theorem hasType_multi_right (c : CardDef) (t1 t2 : CardType) (ht : c.types = #[t1, t2]) :
    c.hasType t2 = true :=
  (hasType_iff c t2).mpr (by rw [ht]; simp)

/-- CR 205.2b: A printed artifact creature (`types = #[.artifact, .creature]`) satisfies both
`isArtifact` and `isCreature` (and `isPermanentCard`), while rejecting unrelated card types. -/
theorem hasType_artifactCreature (c : CardDef) (ht : c.types = #[.artifact, .creature]) :
    c.isArtifact = true ∧ c.isCreature = true ∧ c.isPermanentCard = true ∧
    c.isEnchantment = false ∧ c.isInstant = false := by
  unfold isArtifact isCreature isPermanentCard isEnchantment isInstant hasType
  rw [ht]
  refine ⟨by rw [← Array.any_toList]; decide,
          by rw [← Array.any_toList]; decide,
          by rw [← Array.any_toList]; decide,
          by rw [← Array.any_toList]; decide,
          by rw [← Array.any_toList]; decide⟩

end CardDef

namespace TypeSetMod

private theorem foldl_pushDedup_cardType_mem_iff_ct (acc elems : Array CardType) (t : CardType) :
    t ∈ elems.foldl (fun a x => if a.contains x then a else a.push x) acc ↔ t ∈ acc ∨ t ∈ elems := by
  rw [← Array.foldl_toList]
  have hlist : ∀ (l : List CardType) (a : Array CardType),
      t ∈ l.foldl (fun a x => if a.contains x then a else a.push x) a ↔ t ∈ a ∨ t ∈ l := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x rest ih =>
      intro a
      simp only [List.foldl_cons, ih, List.mem_cons]
      have hstep : t ∈ (if a.contains x then a else a.push x) ↔ t ∈ a ∨ t = x := by
        by_cases h : a.contains x = true
        · simp only [h, ↓reduceIte]
          have hx : x ∈ a := (array_contains_eq_true_iff_ct a x).mp h
          exact ⟨Or.inl, fun h' => h'.elim id (fun heq => heq ▸ hx)⟩
        · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, Array.mem_push]
      rw [hstep]
      constructor
      · rintro ((ha | rfl) | hr)
        · exact Or.inl ha
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hr)
      · rintro (ha | rfl | hr)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hr
  simpa using hlist elems.toList acc

/-- CR 205.2b / 205.1b / 613.1d: Adding card types in Layer 4 (`mode = .add`, no removals)
yields a type array containing `t` iff `t` was already present or added by `m.types`. -/
theorem apply_add_types_mem_iff (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype) (t : CardType)
    (hmode : m.mode = .add) (hrem : m.removeTypes = #[]) :
    t ∈ (m.apply ts subs sups).1 ↔ t ∈ ts ∨ t ∈ m.types := by
  unfold TypeSetMod.apply
  rw [hmode]
  simp only [hrem, Array.isEmpty_empty, ↓reduceIte]
  exact foldl_pushDedup_cardType_mem_iff_ct ts m.types t

/-- CR 205.2b / 205.1b: Adding card types in Layer 4 (`mode = .add`, no removals) preserves
every existing card type. -/
theorem apply_add_preserves_existing (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype) (t : CardType)
    (hmode : m.mode = .add) (hrem : m.removeTypes = #[]) (ht : t ∈ ts) :
    t ∈ (m.apply ts subs sups).1 :=
  (apply_add_types_mem_iff m ts subs sups t hmode hrem).mpr (Or.inl ht)

/-- CR 205.2b / 205.1b: Adding card types in Layer 4 (`mode = .add`, no removals) includes
every newly added card type. -/
theorem apply_add_includes_added (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype) (t : CardType)
    (hmode : m.mode = .add) (hrem : m.removeTypes = #[]) (ht : t ∈ m.types) :
    t ∈ (m.apply ts subs sups).1 :=
  (apply_add_types_mem_iff m ts subs sups t hmode hrem).mpr (Or.inr ht)

/-- CR 205.2b / 205.1b: `mode = .addDedup` with no removals has the identical card-type union
characterization. -/
theorem apply_addDedup_types_mem_iff (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype) (t : CardType)
    (hmode : m.mode = .addDedup) (hrem : m.removeTypes = #[]) :
    t ∈ (m.apply ts subs sups).1 ↔ t ∈ ts ∨ t ∈ m.types := by
  unfold TypeSetMod.apply
  rw [hmode]
  simp only [hrem, Array.isEmpty_empty, ↓reduceIte]
  exact foldl_pushDedup_cardType_mem_iff_ct ts m.types t

/-- CR 205.2b / 205.1a: Replacing card types in Layer 4 (`mode = .set`, non-empty `m.types`,
no removals) sets the object's card types directly to `m.types`. -/
theorem apply_set_types_eq (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .set) (hne : m.types.isEmpty = false) (hrem : m.removeTypes = #[]) :
    (m.apply ts subs sups).1 = m.types := by
  unfold TypeSetMod.apply
  rw [hmode]
  simp [hne, hrem]

/-- CR 205.2b / 613.1d: Removing card types with `mode = .add` and `m.types = #[]` keeps
exactly those existing types not in `m.removeTypes`. -/
theorem apply_removeTypes_mem_iff (m : TypeSetMod) (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype) (t : CardType)
    (hmode : m.mode = .add) (hnoAdd : m.types = #[]) :
    t ∈ (m.apply ts subs sups).1 ↔ t ∈ ts ∧ t ∉ m.removeTypes := by
  unfold TypeSetMod.apply
  rw [hmode]
  simp only [hnoAdd]
  have hfold : ∀ a : Array CardType,
      (#[].foldl (fun (x : Array CardType) (y : CardType) => if x.contains y then x else x.push y) a) = a :=
    fun _ => rfl
  change t ∈ (#[].foldl (fun (x : Array CardType) (y : CardType) => if x.contains y then x else x.push y)
      (if m.removeTypes.isEmpty then ts else ts.filter (!m.removeTypes.contains ·))) ↔ _
  rw [hfold]
  by_cases hrem : m.removeTypes.isEmpty = true
  · simp only [hrem, ↓reduceIte]
    have hremEmpty : m.removeTypes = #[] := Array.isEmpty_iff.mp hrem
    simp [hremEmpty]
  · simp only [Bool.eq_false_iff.mpr hrem, Bool.false_eq_true, ↓reduceIte, Array.mem_filter,
      Bool.not_eq_true']
    constructor
    · rintro ⟨ht, hnc⟩
      exact ⟨ht, fun hm => by
        have hc := (array_contains_eq_true_iff_ct m.removeTypes t).mpr hm
        rw [hc] at hnc; cases hnc⟩
    · rintro ⟨ht, hnm⟩
      refine ⟨ht, ?_⟩
      cases hc : m.removeTypes.contains t with
      | false => rfl
      | true => exact absurd ((array_contains_eq_true_iff_ct m.removeTypes t).mp hc) hnm

end TypeSetMod

namespace EventObject

/-- CR 205.2a–c: `EventObject.hasType` holds iff `t ∈ eo.types`. -/
theorem hasType_iff (eo : EventObject) (t : CardType) :
    eo.hasType t = true ↔ t ∈ eo.types :=
  array_any_beq_iff_mem_ct eo.types t

end EventObject

namespace Game

/-- CR 205.2a–c: `Game.hasType g o t` holds iff `t ∈ g.types o`. -/
theorem hasType_iff (g : Game) (o : GameObject) (t : CardType) :
    g.hasType o t = true ↔ t ∈ g.types o :=
  array_contains_eq_true_iff_ct (g.types o) t

theorem isArtifact_eq_hasType (g : Game) (o : GameObject) :
    g.isArtifact o = g.hasType o .artifact := rfl

theorem isCreature_eq_hasType (g : Game) (o : GameObject) :
    g.isCreature o = g.hasType o .creature := rfl

theorem isEnchantment_eq_hasType (g : Game) (o : GameObject) :
    g.isEnchantment o = g.hasType o .enchantment := rfl

theorem isLand_eq_hasType (g : Game) (o : GameObject) :
    g.isLand o = g.hasType o .land := rfl

theorem isPlaneswalker_eq_hasType (g : Game) (o : GameObject) :
    g.isPlaneswalker o = g.hasType o .planeswalker := rfl

theorem isBattle_eq_hasType (g : Game) (o : GameObject) :
    g.isBattle o = g.hasType o .battle := rfl

theorem isInstant_eq_hasType (g : Game) (o : GameObject) :
    g.isInstant o = g.hasType o .instant := rfl

theorem isSorcery_eq_hasType (g : Game) (o : GameObject) :
    g.isSorcery o = g.hasType o .sorcery := rfl

theorem isInstantOrSorcery_iff (g : Game) (o : GameObject) :
    g.isInstantOrSorcery o = true ↔ g.hasType o .instant = true ∨ g.hasType o .sorcery = true := by
  simp [isInstantOrSorcery, isInstant, isSorcery, Bool.or_eq_true]

theorem isPermanentCard_iff (g : Game) (o : GameObject) :
    g.isPermanentCard o = true ↔ ∃ t ∈ g.types o, t.isPermanentType = true := by
  unfold isPermanentCard
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hp⟩
    exact ⟨(g.types o)[i], Array.getElem_mem hi, hp⟩
  · rintro ⟨t, ht, hp⟩
    obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp ht
    exact ⟨i, hi, by rw [hget]; exact hp⟩

/-- CR 205.2 / 608.2h: Frozen LKI snapshots expose their recorded `printed.types` directly. -/
theorem types_lkiSnapshot_eq (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.types o = o.printed.types := by
  unfold types
  simp [hlki]

/-- CR 205.2: For a clean off-battlefield object (stack, graveyard, hand, library, exile, command)
with no type-modifying CDA or non-battlefield peer type grants, `Game.types` equals `(g.baseCard o).types`. -/
theorem types_clean_nonBattlefield_eq (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hnb : o.isOnBattlefield = false)
    (hnoBestow : isBestowAura o = false)
    (hnoStat : (g.baseCard o).staticAbilities = #[])
    (hnoPeer : g.nonBfPeerAddedNonCreatureTypes o (g.baseCard o).types = #[]) :
    g.types o = (g.baseCard o).types := by
  unfold types
  simp [hlki, hnb, hnoBestow, hnoStat, hnoPeer]

private theorem forIn_list_bf_none_ct (o : GameObject) (p : GameObject → Bool) :
    ∀ (xs : List GameObject) (seen : Bool),
      (∀ src ∈ xs, p src = false) →
      (forIn (m := Id) xs ((none : Option Bool), seen) fun src __s =>
        if (src.id == o.id) = true then
          if p src = true then pure (ForInStep.done (some true, true))
          else pure (ForInStep.yield (none, true))
        else
          if p src = true then pure (ForInStep.done (some true, __s.2))
          else pure (ForInStep.yield (none, __s.2))).1 = none := by
  intro xs
  induction xs with
  | nil => intro seen _; rfl
  | cons x rest ih =>
    intro seen hall
    have hx : p x = false := hall x List.mem_cons_self
    have hrest : ∀ src ∈ rest, p src = false := fun s hs => hall s (List.mem_cons_of_mem x hs)
    rw [List.forIn_cons]
    cases hid : (x.id == o.id) with
    | true =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte, pure, bind]
      exact ih true hrest
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte, pure, bind]
      exact ih seen hrest

private theorem forIn_list_cmd_none_ct (p : GameObject → Bool) :
    ∀ (xs : List GameObject),
      (∀ src ∈ xs, p src = false) →
      (forIn (m := Id) xs ((none : Option Bool), ()) fun src _ =>
        if p src = true then pure (ForInStep.done (some true, ()))
        else pure (ForInStep.yield (none, ()))).1 = none := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro hall
    have hx : p x = false := hall x List.mem_cons_self
    rw [List.forIn_cons]
    simp only [hx, Bool.false_eq_true, ↓reduceIte, pure, bind]
    exact ih (fun s hs => hall s (List.mem_cons_of_mem x hs))

/-- Helper: `hasAnyL4StaticMatching` returns `false` when no battlefield permanent
(nor `o` itself) has static abilities or Living metal and no command-zone object has
static abilities. -/
private theorem hasAnyL4StaticMatching_false_of_clean (g : Game) (o : GameObject)
    (modPred : ContinuousModification → Bool)
    (hbf : ∀ src ∈ g.battlefield,
      (g.fastBaseCard false src).staticAbilities = #[] ∧
      (g.fastBaseCard false src).hasSimpleKeyword (.mechanic .livingMetal) = false)
    (ho : (g.fastBaseCard false o).staticAbilities = #[] ∧
      (g.fastBaseCard false o).hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hcmd : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    g.hasAnyL4StaticMatching o modPred false = false := by
  have hforIn_bf : ∀ (xs : List GameObject) (init : Bool)
      (f : GameObject → Option Bool × Bool → ForInStep (Option Bool × Bool)),
      (∀ x ∈ xs, ∀ b : Bool, ∃ b', f x (none, b) = ForInStep.yield (none, b')) →
      (forIn (m := Id) xs ((none : Option Bool), init) f).1 = none := by
    intro xs init f hf
    induction xs generalizing init with
    | nil => rfl
    | cons x rest ih =>
      rw [List.forIn_cons]
      rcases hf x List.mem_cons_self init with ⟨b', hb'⟩
      rw [hb']
      exact ih b' (fun y hy => hf y (List.mem_cons_of_mem x hy))
  have hforIn_cmd : ∀ (xs : List GameObject)
      (f : GameObject → Option Bool × Unit → ForInStep (Option Bool × Unit)),
      (∀ x ∈ xs, f x (none, ()) = ForInStep.yield (none, ())) →
      (forIn (m := Id) xs ((none : Option Bool), ()) f).1 = none := by
    intro xs f hf
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rw [List.forIn_cons, hf x List.mem_cons_self]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
  unfold hasAnyL4StaticMatching
  dsimp only [Id.run, pure, bind]
  simp only [← Array.forIn_toList]
  rw [hforIn_bf g.battlefield.toList false _ (fun src hsrc b => by
    rcases hbf src (Array.mem_toList_iff.mp hsrc) with ⟨hs, hlm⟩
    split
    · exact ⟨true, by simp [hs, hlm]⟩
    · exact ⟨b, by simp [hs, hlm]⟩)]
  dsimp only
  simp only [ho.1, ho.2, Array.isEmpty_empty, Bool.and_false, Bool.false_and, Bool.or_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hforIn_cmd (g.zoneObjects .command).toList _ (fun src hsrc => by
    have hs := hcmd src (Array.mem_toList_iff.mp hsrc)
    simp [hs])]

/-- CR 205.2: For a clean phased-in battlefield permanent with no active effects,
no Layer-4 static abilities on battlefield or command zone, not bestowed or
reconfigured, not face-down, not a Room, and no `chosenCardType`, `Game.types`
equals `o.printed.types`. -/
theorem types_clean_battlefield_eq (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hnoBestow : isBestowAura o = false)
    (hnoReconf : g.isReconfiguredAttached o false = false)
    (hnoEff : g.activeEffects = #[])
    (hnoBfStat : ∀ src ∈ g.battlefield,
      (g.fastBaseCard false src).staticAbilities = #[] ∧
      (g.fastBaseCard false src).hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hnoCmd : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (hfd : o.status.faceDown = false)
    (hnoRoom : o.printed.isRoomCard = false)
    (hnoProt : o.printed.hasProtectionFromChosenCardType = false)
    (hnoChosen : o.status.chosenCardType = none)
    (hnoOwnStat : o.printed.staticAbilities = #[])
    (hnoOwnLm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false) :
    g.types o = o.printed.types := by
  have hls : g.layerSummary = {} := by
    unfold layerSummary; simp [hnoEff]
  have hbc : g.fastBaseCard false o = o.printed := by
    unfold fastBaseCard
    simp [hfd, hnoRoom]
  have hnoStat := hasAnyL4StaticMatching_false_of_clean g o
    (fun mod => mod.flatten.any fun
      | .modifyTypes tm => !tm.types.isEmpty || !tm.removeTypes.isEmpty
      | _ => false)
    hnoBfStat ⟨by rw [hbc]; exact hnoOwnStat, by rw [hbc]; exact hnoOwnLm⟩ hnoCmd
  unfold types
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hnoBestow, hbf, Bool.not_true, hls,
    hnoReconf, Bool.false_and]
  change (if !g.hasAnyL4StaticMatching o
      (fun mod => mod.flatten.any fun
        | .modifyTypes tm => !tm.types.isEmpty || !tm.removeTypes.isEmpty
        | _ => false)
      false then _ else _) = o.printed.types
  rw [hnoStat]
  simp [hbc, hfd, hnoProt, hnoOwnStat, hnoChosen]

/-- CR 205.2b / 613.1d: Single active Layer-4 `.types` continuous effect on a clean
phased-in battlefield permanent evaluates through `evalLayer4FinishWith` / `evalLayer4Full`
to `(m.apply o.printed.types ...).1`. In particular, adding a type (e.g. animating an
Artifact with `mode := .add, types := #[.creature]`) gives the permanent BOTH card types. -/
theorem evalLayer4Finish_single_eff_types_eq (g : Game) (o : GameObject)
    (prep : Layer4Prepared) (eid : EffectId) (pos : Nat) (m : TypeSetMod)
    (hpend : prep.pending = #[(L4TsSource.eff eid pos, {
      idx := 0, ts := (0, 0), scope := .effScope (.objects #[o.id]), mod := m })])
    (hnoParty : g.hasAnyPartyL4Static none = false) :
    (g.evalLayer4Finish o prep).types =
      (m.apply prep.initTypes prep.initSubs prep.initSups).1 := by
  unfold evalLayer4Finish
  rw [hpend, hnoParty]
  have hne : (#[(L4TsSource.eff eid pos, ({
      idx := 0, ts := (0, 0), scope := .effScope (.objects #[o.id]), mod := m } : Layer4Entry))]).isEmpty = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  let ent : Layer4Entry := { idx := 0, ts := (0, 0), scope := .effScope (.objects #[o.id]), mod := m }
  have hstep1 :
      (g.evalLayer4FinishWith (fun p cur? => g.partySizeBase p cur?) o prep).types =
        (m.apply prep.initTypes prep.initSubs prep.initSups).1 := by
    unfold evalLayer4FinishWith
    rw [hpend]
    have hmap : (#[(L4TsSource.eff eid pos, ({
        idx := 0, ts := (0, 0), scope := .effScope (.objects #[o.id]), mod := m } : Layer4Entry))]).map Prod.snd =
        #[ent] := by
      rw [← Array.toList_inj, Array.toList_map]; rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hmap]
    have hcont : (#[o.id] : Array ObjectId).contains o.id = true :=
      (array_contains_eq_true_iff_ct #[o.id] o.id).mpr (by simp)
    have hloop : ∀ (scopeMatchesL4 : (Array CardType × Array CardSubtype × Array Supertype) → L4Scope → Bool),
        scopeMatchesL4 (prep.initTypes, prep.initSubs, prep.initSups) (.effScope (.objects #[o.id])) = true →
        (evalLayer4Loop scopeMatchesL4 (#[ent] : Array Layer4Entry).size #[ent]
          (prep.initTypes, prep.initSubs, prep.initSups) false).1 =
        m.apply prep.initTypes prep.initSubs prep.initSups := by
      intro scopeMatchesL4 hsm
      have hfilt : (#[ent].filter (fun e => scopeMatchesL4 (prep.initTypes, prep.initSubs, prep.initSups) e.scope)) = #[ent] := by
        rw [← Array.toList_inj, Array.toList_filter]
        simp [ent, hsm]
      have hrem : (#[ent].filter (fun e => e.idx != ent.idx)) = #[] := by
        rw [← Array.toList_inj, Array.toList_filter]
        simp [ent]
      have hsz1 : (#[ent] : Array Layer4Entry).size = 1 := rfl
      rw [hsz1]
      unfold evalLayer4Loop
      simp only [hfilt]
      have hpos : 0 < (#[ent]).size := by simp
      simp only [hpos, ↓reduceDIte]
      have hpred : (!#[ent].any (fun b =>
          ent.idx != b.idx &&
            (scopeMatchesL4 (prep.initTypes, prep.initSubs, prep.initSups) ent.scope !=
             scopeMatchesL4 (b.mod.apply prep.initTypes prep.initSubs prep.initSups) ent.scope))) = true := by
        rw [← Array.any_toList]
        simp [ent]
      have hfind : (#[ent].find? (fun a => !#[ent].any (fun b =>
          a.idx != b.idx &&
            (scopeMatchesL4 (prep.initTypes, prep.initSubs, prep.initSups) a.scope !=
             scopeMatchesL4 (b.mod.apply prep.initTypes prep.initSubs prep.initSups) a.scope)))) = some ent := by
        rw [Array.find?_eq_some_iff_getElem]
        exact ⟨hpred, 0, by simp, rfl, fun j hj => by omega⟩
      rw [hfind]
      simp only [Option.getD_some, hrem]
      rfl
    exact congrArg Prod.fst (hloop _ hcont)
  -- Reduce the `pendingUsesParty` branch via `Array.any_eq_true`
  split
  · rename_i hpu
    exfalso
    obtain ⟨i, hi, hsc⟩ := Array.any_eq_true.mp hpu
    have hsz : (#[(L4TsSource.eff eid pos, ent)]).size = 1 := rfl
    rw [hsz] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    cases hsc
  · exact hstep1

/-- CR 205.2b / 613.1d: Adding `.creature` via a Layer-4 `.add` effect to an artifact
permanent makes it both an artifact and a creature in `evalLayer4Finish`. -/
theorem evalLayer4Finish_single_eff_add_creature_to_artifact (g : Game) (o : GameObject)
    (prep : Layer4Prepared) (eid : EffectId) (pos : Nat)
    (hinit : .artifact ∈ prep.initTypes)
    (hpend : prep.pending = #[(L4TsSource.eff eid pos, {
      idx := 0, ts := (0, 0), scope := .effScope (.objects #[o.id]),
      mod := { mode := .add, types := #[.creature] } })])
    (hnoParty : g.hasAnyPartyL4Static none = false) :
    .artifact ∈ (g.evalLayer4Finish o prep).types ∧
    .creature ∈ (g.evalLayer4Finish o prep).types := by
  rw [evalLayer4Finish_single_eff_types_eq g o prep eid pos _ hpend hnoParty]
  exact ⟨TypeSetMod.apply_add_preserves_existing _ _ _ _ .artifact rfl rfl hinit,
         TypeSetMod.apply_add_includes_added _ _ _ _ .creature rfl rfl (by simp)⟩

private theorem hasAnyPartyL4Static_false_of_clean_ct (g : Game) (ls? : Option LayerSummary)
    (hnoCopy : (ls?.getD g.layerSummary).hasCopy = false)
    (hnoBfStat : ∀ src ∈ g.battlefield, (g.fastBaseCard false src).staticAbilities = #[])
    (hnoCmd : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    g.hasAnyPartyL4Static ls? = false := by
  unfold hasAnyPartyL4Static
  simp only [hnoCopy, Bool.or_eq_false_iff, Array.any_eq_false]
  constructor
  · intro i hi
    have hst := hnoBfStat g.battlefield[i] (Array.getElem_mem hi)
    simp [hst]
  · intro i hi
    have hst := hnoCmd (g.zoneObjects .command)[i] (Array.getElem_mem hi)
    simp [hst]

private theorem layerSummary_single_types_eff_ct (g : Game) (eid : EffectId) (sc : ObjectScope)
    (m : TypeSetMod) (d : EffectDuration)
    (heff : g.activeEffects = #[(eid, .layered sc
      (.types m.mode m.types m.subtypes m.supertypes m.removeTypes m.removeSubtypes
        m.removeSupertypes m.removeAllCreatureTypes m.removeAllLandTypes) d)]) :
    g.layerSummary.hasCopy = false ∧
    g.layerSummary.hasText = false ∧
    g.layerSummary.hasType = true ∧
    (m.mode ≠ .set → g.layerSummary.hasBasicLandSet = false) := by
  unfold layerSummary
  rw [heff]
  have hne : (#[(eid, ContinuousEffectSpec.layered sc
      (.types m.mode m.types m.subtypes m.supertypes m.removeTypes m.removeSubtypes
        m.removeSupertypes m.removeAllCreatureTypes m.removeAllLandTypes) d)]).isEmpty = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.forIn_toList, List.forIn_cons,
    List.forIn_nil, Id.run, pure, bind]
  refine ⟨trivial, trivial, trivial, fun hnm => ?_⟩
  cases hm : m.mode with
  | set => exact absurd hm hnm
  | add => rfl
  | addDedup => rfl
  | setAndKeepNoncreatureSubtypes => rfl
  | setKeepCorrelatedNoncreature => rfl

private theorem evalLayer4PrepareWith_single_eff_ct (g : Game) (partyOf : PartySizeOracle)
    (o : GameObject) (eid : EffectId) (m : TypeSetMod) (d : EffectDuration)
    (heff : g.activeEffects = #[(eid, .layered (.objects #[o.id])
      (.types m.mode m.types m.subtypes m.supertypes m.removeTypes m.removeSubtypes
        m.removeSupertypes m.removeAllCreatureTypes m.removeAllLandTypes) d)])
    (hdur : g.durationActive d = true)
    (hphase : g.effectPhasingAllows o eid (.objects #[o.id]) d = true)
    (hnoBestow : isBestowAura o = false)
    (hfd : o.status.faceDown = false)
    (hnoRoom : o.printed.isRoomCard = false)
    (hnoProt : o.printed.hasProtectionFromChosenCardType = false)
    (hnoChosen : o.status.chosenCardType = none)
    (hnoOwnStat : o.printed.staticAbilities = #[])
    (hnoOwnLm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hnoOwnReconf : o.printed.keywords.any (fun | .reconfigure _ => true | _ => false) = false)
    (hnoOwnChangeling : o.printed.hasSimpleKeyword .changeling = false)
    (hnoRing : g.isLegendaryRingBearer o = false)
    (hnoBfStat : ∀ src ∈ g.battlefield,
      (g.fastBaseCard false src).staticAbilities = #[] ∧
      (g.fastBaseCard false src).hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      (g.fastBaseCard false src).keywords.any (fun | .reconfigure _ => true | _ => false) = false)
    (hnoCmd : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    let prep := g.evalLayer4PrepareWith partyOf o (some g.layerSummary)
    prep.initTypes = o.printed.types ∧
    prep.initSubs = o.printed.subtypes ∧
    prep.initSups = o.printed.supertypes ∧
    prep.pending = #[(L4TsSource.eff eid 0, {
      idx := 0, ts := (0, 0), scope := .effScope (.objects #[o.id]), mod := m })] := by
  have hls := layerSummary_single_types_eff_ct g eid (.objects #[o.id]) m d heff
  have hbc : g.fastBaseCard false o = o.printed := by
    unfold fastBaseCard; simp [hfd, hnoRoom]
  have hforIn_empty : ∀ {α : Type} (xs : List α)
      (f : α → Array (L4TsSource × Layer4Entry) → ForInStep (Array (L4TsSource × Layer4Entry))),
      (∀ x ∈ xs, f x #[] = ForInStep.yield #[]) →
      forIn (m := Id) xs (#[] : Array (L4TsSource × Layer4Entry)) f = #[] := by
    intro α xs f hf
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rw [List.forIn_cons, hf x List.mem_cons_self]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
  unfold evalLayer4PrepareWith
  simp only [Option.getD_some, hls.1, hls.2.1, hls.2.2.1, hbc, hfd, hnoProt, hnoOwnStat,
    hnoChosen, hnoRing, hnoBestow, hnoOwnChangeling, Array.isEmpty_empty, Array.any_empty,
    Bool.false_or, Bool.or_false, Bool.false_and, Bool.and_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Array.foldl_empty]
  refine ⟨trivial, trivial, trivial, ?_⟩
  have hite_f : ∀ {α : Type} (t e : α), (if false = true then t else e) = e := fun _ _ => rfl
  have hite_yield : ∀ (b : Bool) (a : Array (L4TsSource × Layer4Entry)),
      a = #[] → (if b = true then ForInStep.yield a else ForInStep.yield #[]) = ForInStep.yield #[] := by
    intro b a ha; subst ha; cases b <;> rfl
  have hite_branch : ∀ {α : Type} (b : Bool) (t e r : α),
      t = r → e = r → (if b = true then t else e) = r := by
    intro α b t e r ht he; cases b <;> assumption
  have hany_eq : ∀ (xs : Array KeywordAbility) (f1 f2 : KeywordAbility → Bool),
      (∀ k, f1 k = f2 k) → xs.any f1 = xs.any f2 := fun xs f1 f2 h => by
    congr; funext k; exact h k
  dsimp only [Id.run, pure, bind]
  simp only [← Array.forIn_toList]
  rw [hforIn_empty g.battlefield.toList _ (fun src hsrc => by
    rcases hnoBfStat src (Array.mem_toList_iff.mp hsrc) with ⟨hs, hlm, hrec⟩
    apply hite_yield
    rw [hlm, show (true && (src.id == o.id) && false) = false from by simp, hite_f]
    rw [hany_eq (g.fastBaseCard false src).keywords _ (fun | .reconfigure _ => true | _ => false) (fun k => by cases k <;> rfl), hrec]
    rw [show (true && (src.id == o.id) && o.attachedTo.isSome && true && false) = false from by simp, hite_f]
    rw [hs, show (!(#[] : Array StaticAbility).isEmpty) = false from rfl, hite_f])]
  have hget0 : ∀ {α : Type} (x : α), (#[x] : Array α)[0] = x := fun _ => rfl
  have hsz1 : g.activeEffects.size = 1 := by rw [heff]; rfl
  apply hite_branch
  · rw [hnoOwnLm, show (true && (o.id == o.id) && false) = false from by simp, hite_f]
    rw [hany_eq o.printed.keywords _ (fun | .reconfigure _ => true | _ => false) (fun k => by cases k <;> rfl), hnoOwnReconf]
    rw [show (true && (o.id == o.id) && o.attachedTo.isSome && true && false) = false from by simp, hite_f]
    rw [hforIn_empty (g.zoneObjects .command).toList _ (fun src hsrc => by
      have hs := hnoCmd src (Array.mem_toList_iff.mp hsrc)
      rw [hs]
      rw [show (!(#[] : Array StaticAbility).isEmpty && isCommandActiveCard src src.printed) = false from rfl, hite_f])]
    rw [forIn'_range_one_id_ct g.activeEffects.size hsz1]
    simp only [heff, Id.run, pure, hget0, hdur, hphase, Bool.and_true, ↓reduceIte]
    rfl
  · rw [hforIn_empty (g.zoneObjects .command).toList _ (fun src hsrc => by
      have hs := hnoCmd src (Array.mem_toList_iff.mp hsrc)
      rw [hs]
      rw [show (!(#[] : Array StaticAbility).isEmpty && isCommandActiveCard src src.printed) = false from rfl, hite_f])]
    rw [forIn'_range_one_id_ct g.activeEffects.size hsz1]
    simp only [heff, Id.run, pure, hget0, hdur, hphase, Bool.and_true, ↓reduceIte]
    rfl

/-- CR 205.2b / 613.1d: Top-level runtime `Game.types` with a single active Layer-4 `.types`
effect targeting `o` on a clean battlefield evaluates directly to
`(m.apply o.printed.types o.printed.subtypes o.printed.supertypes).1`. -/
theorem types_single_activeEffect_eq (g : Game) (o : GameObject)
    (eid : EffectId) (m : TypeSetMod) (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hnoBestow : isBestowAura o = false)
    (hnoReconf : g.isReconfiguredAttached o false = false)
    (heff : g.activeEffects = #[(eid, .layered (.objects #[o.id])
      (.types m.mode m.types m.subtypes m.supertypes m.removeTypes m.removeSubtypes
        m.removeSupertypes m.removeAllCreatureTypes m.removeAllLandTypes) d)])
    (hdur : g.durationActive d = true)
    (hphase : g.effectPhasingAllows o eid (.objects #[o.id]) d = true)
    (hfd : o.status.faceDown = false)
    (hnoRoom : o.printed.isRoomCard = false)
    (hnoProt : o.printed.hasProtectionFromChosenCardType = false)
    (hnoChosen : o.status.chosenCardType = none)
    (hnoOwnStat : o.printed.staticAbilities = #[])
    (hnoOwnLm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hnoOwnReconf : o.printed.keywords.any (fun | .reconfigure _ => true | _ => false) = false)
    (hnoOwnChangeling : o.printed.hasSimpleKeyword .changeling = false)
    (hnoRing : g.isLegendaryRingBearer o = false)
    (hnoBfStat : ∀ src ∈ g.battlefield,
      (g.fastBaseCard false src).staticAbilities = #[] ∧
      (g.fastBaseCard false src).hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      (g.fastBaseCard false src).keywords.any (fun | .reconfigure _ => true | _ => false) = false)
    (hnoCmd : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    g.types o = (m.apply o.printed.types o.printed.subtypes o.printed.supertypes).1 := by
  have hls := layerSummary_single_types_eff_ct g eid (.objects #[o.id]) m d heff
  have hnoParty : g.hasAnyPartyL4Static none = false :=
    hasAnyPartyL4Static_false_of_clean_ct g none hls.1
      (fun src hs => (hnoBfStat src hs).1) hnoCmd
  have hprep := evalLayer4PrepareWith_single_eff_ct g (fun p cur? => g.partySizeL4 p cur?) o eid m d
    heff hdur hphase hnoBestow hfd hnoRoom hnoProt hnoChosen hnoOwnStat hnoOwnLm hnoOwnReconf
    hnoOwnChangeling hnoRing hnoBfStat hnoCmd
  unfold types
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hnoBestow, hbf, Bool.not_true, hls.1, hls.2.2.1,
    hnoReconf, heff, ← Array.any_toList, List.any_cons, List.any_nil, hdur, Bool.true_and,
    Bool.or_false]
  unfold evalLayer4Full
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbf, Bool.not_true]
  unfold evalLayer4Prepare
  rw [evalLayer4Finish_single_eff_types_eq g o _ eid 0 m hprep.2.2.2 hnoParty,
    hprep.1, hprep.2.1, hprep.2.2.1]

/-- CR 205.2b / 613.1d: Top-level runtime `Game.types` / `Game.isArtifact` / `Game.isCreature`
for an artifact animated into a creature via an active Layer-4 `.add #[.creature]` effect:
the animated permanent is BOTH an artifact AND a creature! -/
theorem types_activeEffect_add_creature_to_artifact (g : Game) (o : GameObject)
    (eid : EffectId) (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hnoBestow : isBestowAura o = false)
    (hnoReconf : g.isReconfiguredAttached o false = false)
    (heff : g.activeEffects = #[(eid, .layered (.objects #[o.id])
      (.types .add #[.creature] #[] #[] #[] #[] #[] false false) d)])
    (hdur : g.durationActive d = true)
    (hphase : g.effectPhasingAllows o eid (.objects #[o.id]) d = true)
    (hfd : o.status.faceDown = false)
    (hnoRoom : o.printed.isRoomCard = false)
    (hnoProt : o.printed.hasProtectionFromChosenCardType = false)
    (hnoChosen : o.status.chosenCardType = none)
    (hnoOwnStat : o.printed.staticAbilities = #[])
    (hnoOwnLm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hnoOwnReconf : o.printed.keywords.any (fun | .reconfigure _ => true | _ => false) = false)
    (hnoOwnChangeling : o.printed.hasSimpleKeyword .changeling = false)
    (hnoRing : g.isLegendaryRingBearer o = false)
    (hnoBfStat : ∀ src ∈ g.battlefield,
      (g.fastBaseCard false src).staticAbilities = #[] ∧
      (g.fastBaseCard false src).hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      (g.fastBaseCard false src).keywords.any (fun | .reconfigure _ => true | _ => false) = false)
    (hnoCmd : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (hart : .artifact ∈ o.printed.types) :
    g.isArtifact o = true ∧ g.isCreature o = true := by
  have hty := types_single_activeEffect_eq g o eid { mode := .add, types := #[.creature] } d
    hlki hbf hnoBestow hnoReconf heff hdur hphase hfd hnoRoom hnoProt hnoChosen
    hnoOwnStat hnoOwnLm hnoOwnReconf hnoOwnChangeling hnoRing hnoBfStat hnoCmd
  rw [isArtifact_eq_hasType, isCreature_eq_hasType, hasType_iff, hasType_iff, hty]
  exact ⟨TypeSetMod.apply_add_preserves_existing _ _ _ _ .artifact rfl rfl hart,
         TypeSetMod.apply_add_includes_added _ _ _ _ .creature rfl rfl (by simp)⟩

/-- CR 205.2b: Layer-4 `evalObjPredL4With` on `.hasType t` checks `t ∈ candL4.1`. -/
theorem evalObjPredL4With_hasType (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype) (t : CardType) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.hasType t) = candL4.1.contains t := by
  rw [evalObjPredL4With.eq_def]

/-- CR 205.2b: Under Layer-4 `evalObjPredL4With`, a multi-type object satisfies `.hasType t`
for EVERY card type `t ∈ candL4.1`. -/
theorem evalObjPredL4With_multi_type_satisfies_each (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    {t : CardType} (ht : t ∈ candL4.1) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.hasType t) = true := by
  rw [evalObjPredL4With_hasType]
  exact (array_contains_eq_true_iff_ct candL4.1 t).mpr ht

/-- CR 205.2b: Under Layer-4 `evalObjPredL4With`, a multi-type object satisfies any disjunction
`.any #[.hasType t1, .hasType t2]` if it has either card type. -/
theorem evalObjPredL4With_any_hasType_of_mem (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype) (t1 t2 : CardType)
    (h : t1 ∈ candL4.1 ∨ t2 ∈ candL4.1) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.any #[.hasType t1, .hasType t2]) = true := by
  rw [evalObjPredL4With.eq_def]
  change (#[ObjectPred.hasType t1, .hasType t2].attach.any fun ⟨p, _⟩ =>
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 p) = true
  rw [Array.any_eq_true]
  rcases h with h1 | h2
  · refine ⟨0, by simp, ?_⟩
    simp only [Array.getElem_attach]
    exact evalObjPredL4With_multi_type_satisfies_each g partyOf src srcCtrl cand candL4 h1
  · refine ⟨1, by simp, ?_⟩
    simp only [Array.getElem_attach]
    exact evalObjPredL4With_multi_type_satisfies_each g partyOf src srcCtrl cand candL4 h2

/-- CR 205.2b: Under Layer-4 `evalObjPredL4With`, `.all #[.hasType t1, .hasType t2]` holds iff
the object has BOTH card types. -/
theorem evalObjPredL4With_all_hasType_iff (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype) (t1 t2 : CardType) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.all #[.hasType t1, .hasType t2]) = true ↔
      t1 ∈ candL4.1 ∧ t2 ∈ candL4.1 := by
  rw [evalObjPredL4With.eq_def]
  change (#[ObjectPred.hasType t1, .hasType t2].attach.all fun ⟨p, _⟩ =>
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 p) = true ↔ _
  rw [Array.all_eq_true]
  constructor
  · intro hall
    have h0 := hall 0 (by simp)
    have h1 := hall 1 (by simp)
    simp only [Array.getElem_attach, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ] at h0 h1
    rw [evalObjPredL4With_hasType, array_contains_eq_true_iff_ct] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h1, h2⟩ i hi
    simp only [Array.getElem_attach]
    have hi2 : i < 2 := by simpa using hi
    match i with
    | 0 => exact evalObjPredL4With_multi_type_satisfies_each g partyOf src srcCtrl cand candL4 h1
    | 1 => exact evalObjPredL4With_multi_type_satisfies_each g partyOf src srcCtrl cand candL4 h2

/-- CR 205.2 / 608.2h: `Game.snapshot` records the Layer-4 evaluated `types` directly on
the resulting `EventObject`. -/
theorem snapshot_types_eq (g : Game) (o : GameObject) :
    (g.snapshot o).types = (g.evalLayer4Full o).types := rfl

end Game

/-! ## Section 3: CR 205.2b — Unified Runtime Effect Consumers -/

namespace EvalExpr

/-- Helper: `viewTypes` on `.live o` equals `st.types o`. -/
theorem viewTypes_live (st : Game) (o : GameObject) :
    viewTypes st (.live o) = st.types o := rfl

/-- Helper: `viewTypes` on `.lki eo` equals `eo.types`. -/
theorem viewTypes_lki (st : Game) (eo : EventObject) :
    viewTypes st (.lki eo) = eo.types := rfl

/-- CR 205.2b / 109.1: Unified `EvalExpr.evalObjectPredWith` on `.hasType t` for any live
object `o` (in any zone, under any `CharacteristicOps`) holds iff `(boardState g env).hasType o t`. -/
theorem evalObjectPredWith_hasType_live (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (o : GameObject) (t : CardType) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.live o) (.hasType t) hoist =
      (boardState g env).hasType o t := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  rfl

/-- CR 205.2b / 608.2h: Unified `EvalExpr.evalObjectPredWith` on `.hasType t` for any LKI
snapshot `eo` (under any `CharacteristicOps`) equals `eo.hasType t`. -/
theorem evalObjectPredWith_hasType_lki (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (eo : EventObject) (t : CardType) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.lki eo) (.hasType t) hoist = eo.hasType t := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change eo.types.contains t = eo.hasType t
  exact Bool.eq_iff_iff.mpr ((array_contains_eq_true_iff_ct eo.types t).trans (EventObject.hasType_iff eo t).symm)

/-- CR 205.2b: `EvalExpr.evalObjectPredWith` on `.not (.hasType t)` negates `hasType`. -/
theorem evalObjectPredWith_not_hasType_live (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (o : GameObject) (t : CardType) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.live o) (.not (.hasType t)) hoist =
      !(boardState g env).hasType o t := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change (!evalObjectPredFuel ops g env (.live o) (.hasType t) hoist 4095) = _
  rw [evalObjectPredFuel.eq_def]
  rfl

/-- CR 205.2b: A live object carrying two card types `t1` and `t2` simultaneously satisfies
`.hasType t1`, `.hasType t2`, `.any #[.hasType t1, .hasType t2]`, and
`.all #[.hasType t1, .hasType t2]` under `EvalExpr.evalObjectPredWith`. -/
theorem evalObjectPredWith_multi_type_satisfies_both (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (t1 t2 : CardType) (hoist : HoistedPredCtx := {})
    (h1 : t1 ∈ (boardState g env).types o) (h2 : t2 ∈ (boardState g env).types o) :
    evalObjectPredWith ops g env (.live o) (.hasType t1) hoist = true ∧
    evalObjectPredWith ops g env (.live o) (.hasType t2) hoist = true ∧
    evalObjectPredWith ops g env (.live o) (.any #[.hasType t1, .hasType t2]) hoist = true ∧
    evalObjectPredWith ops g env (.live o) (.all #[.hasType t1, .hasType t2]) hoist = true := by
  have ht1 : (boardState g env).hasType o t1 = true := (Game.hasType_iff _ o t1).mpr h1
  have ht2 : (boardState g env).hasType o t2 = true := (Game.hasType_iff _ o t2).mpr h2
  have hany : evalObjectPredWith ops g env (.live o) (.any #[.hasType t1, .hasType t2]) hoist = true := by
    unfold evalObjectPredWith defaultEvalFuel
    rw [evalObjectPredFuel.eq_def]
    change (#[ObjectPred.hasType t1, .hasType t2].any fun q =>
      evalObjectPredFuel ops g env (.live o) q hoist 4095) = true
    rw [← Array.any_toList]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    have hp1 : evalObjectPredFuel ops g env (.live o) (.hasType t1) hoist 4095 = true := by
      rw [evalObjectPredFuel.eq_def]; exact ht1
    simp [hp1]
  have hall : evalObjectPredWith ops g env (.live o) (.all #[.hasType t1, .hasType t2]) hoist = true := by
    unfold evalObjectPredWith defaultEvalFuel
    rw [evalObjectPredFuel.eq_def]
    change (#[ObjectPred.hasType t1, .hasType t2].all fun q =>
      evalObjectPredFuel ops g env (.live o) q hoist 4095) = true
    rw [← Array.all_toList]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    have hp1 : evalObjectPredFuel ops g env (.live o) (.hasType t1) hoist 4095 = true := by
      rw [evalObjectPredFuel.eq_def]; exact ht1
    have hp2 : evalObjectPredFuel ops g env (.live o) (.hasType t2) hoist 4095 = true := by
      rw [evalObjectPredFuel.eq_def]; exact ht2
    simp [hp1, hp2]
  exact ⟨by rw [evalObjectPredWith_hasType_live ops g env o t1 hoist]; exact ht1,
         by rw [evalObjectPredWith_hasType_live ops g env o t2 hoist]; exact ht2,
         hany, hall⟩

/-- CR 205.2b: `EvalExpr.evalObjectPredWith` on `.cardTypeCount op n` compares the number
of distinct card types of `o` against `n`. -/
theorem evalObjectPredWith_cardTypeCount_live (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (o : GameObject) (op : CmpOp) (n : Nat) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.live o) (.cardTypeCount op n) hoist =
      op.eval (Int.ofNat (((boardState g env).types o).foldl pushUnique #[]).size) (Int.ofNat n) := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  rfl

/-- CR 205.2b: Any object carrying two distinct card types `t1 ≠ t2` has `.cardTypeCount .ge 2 = true`. -/
theorem evalObjectPredWith_cardTypeCount_ge_two_of_distinct (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (t1 t2 : CardType) (hoist : HoistedPredCtx := {})
    (hne : t1 ≠ t2)
    (h1 : t1 ∈ (boardState g env).types o) (h2 : t2 ∈ (boardState g env).types o) :
    evalObjectPredWith ops g env (.live o) (.cardTypeCount .ge 2) hoist = true := by
  rw [evalObjectPredWith_cardTypeCount_live ops g env o .ge 2 hoist]
  let dedup := ((boardState g env).types o).foldl pushUnique #[]
  have hm1 : t1 ∈ dedup := (foldl_pushUnique_cardType_mem_iff_ct _ #[] t1).mpr (Or.inr h1)
  have hm2 : t2 ∈ dedup := (foldl_pushUnique_cardType_mem_iff_ct _ #[] t2).mpr (Or.inr h2)
  have hge2 : 2 ≤ dedup.size := by
    obtain ⟨i, hi, hgi⟩ := Array.mem_iff_getElem.mp hm1
    obtain ⟨j, hj, hgj⟩ := Array.mem_iff_getElem.mp hm2
    have hij : i ≠ j := fun heq => by subst heq; exact hne (hgi.symm.trans hgj)
    omega
  unfold CmpOp.eval
  exact decide_eq_true (Int.ofNat_le.mpr hge2)

private theorem evalObjectPredFuel_shares_cardType_inZones_step (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (o : GameObject) (zs : ZoneSetSpec) (pred : ObjectPred)
    (hoist : HoistedPredCtx) (fuel : Nat) :
    let ops' := if ops.candidateView?.isNone then { ops with candidateView? := some (.live o) } else ops
    let others := evalObjectsFuel ops' g env (.inZones zs pred) fuel
    evalObjectPredFuel ops g env (.live o) (.shares .cardType (.inZones zs pred)) hoist (fuel + 1) =
      if others.isEmpty then false
      else others.any fun other =>
        ((boardState g env).types o).any (viewTypes (boardState g env) other).contains := by
  rw [evalObjectPredFuel.eq_def]
  rfl

/-- CR 205.2b: `EvalExpr.evalObjectPredWith` on `.shares .cardType (.inZones zs pred)` holds for
a live object `o` iff `evalObjectsFuel` resolves some view `other` that shares at least one card
type with `o` (so a multi-type artifact creature shares a card type with both a plain artifact
and a plain creature). -/
theorem evalObjectPredWith_shares_cardType_inZones_iff (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (zs : ZoneSetSpec) (pred : ObjectPred)
    (hoist : HoistedPredCtx := {}) :
    let ops' := if ops.candidateView?.isNone then { ops with candidateView? := some (.live o) } else ops
    let others := evalObjectsFuel ops' g env (.inZones zs pred) 4095
    evalObjectPredWith ops g env (.live o) (.shares .cardType (.inZones zs pred)) hoist = true ↔
      ∃ other ∈ others,
        ∃ t : CardType, t ∈ (boardState g env).types o ∧ t ∈ viewTypes (boardState g env) other := by
  intro ops' others
  have hstep :
      evalObjectPredWith ops g env (.live o) (.shares .cardType (.inZones zs pred)) hoist =
        if others.isEmpty then false
        else others.any fun other =>
          ((boardState g env).types o).any (viewTypes (boardState g env) other).contains :=
    evalObjectPredFuel_shares_cardType_inZones_step ops g env o zs pred hoist 4095
  rw [hstep]
  by_cases hemp : others.isEmpty = true
  · simp only [hemp, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
    intro other hmem
    have h0 : others = #[] := Array.isEmpty_iff.mp hemp
    rw [h0] at hmem; simp at hmem
  · simp only [Bool.eq_false_iff.mpr hemp, Bool.false_eq_true, ↓reduceIte, Array.any_eq_true]
    constructor
    · rintro ⟨i, hi, j, hj, hcont⟩
      refine ⟨others[i], Array.getElem_mem hi, ((boardState g env).types o)[j],
        Array.getElem_mem hj, (array_contains_eq_true_iff_ct _ _).mp hcont⟩
    · rintro ⟨other, hmem, t, ht1, ht2⟩
      obtain ⟨i, hi, hgi⟩ := Array.mem_iff_getElem.mp hmem
      obtain ⟨j, hj, hgj⟩ := Array.mem_iff_getElem.mp ht1
      refine ⟨i, hi, j, hj, ?_⟩
      rw [hgi, hgj]
      exact (array_contains_eq_true_iff_ct _ _).mpr ht2

/-- CR 205.2a–b: An object with no card types (`types = #[]`, e.g. an emblem or stack ability)
never shares a card type with any object in `.inZones zs pred` (not even itself). -/
theorem evalObjectPredWith_shares_cardType_typeless_false (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (zs : ZoneSetSpec) (pred : ObjectPred)
    (hoist : HoistedPredCtx := {})
    (hempty : (boardState g env).types o = #[]) :
    evalObjectPredWith ops g env (.live o) (.shares .cardType (.inZones zs pred)) hoist = false := by
  cases h : evalObjectPredWith ops g env (.live o) (.shares .cardType (.inZones zs pred)) hoist with
  | false => rfl
  | true =>
    obtain ⟨_, _, t, ht, _⟩ :=
      (evalObjectPredWith_shares_cardType_inZones_iff ops g env o zs pred hoist).mp h
    rw [hempty] at ht
    simp at ht

/-- CR 205.2a–b: `evalValueWith` on `ValueExpr.cardTypeCount e` equals the deduplicated
cardinality of card types across all views resolved by `evalObjectsFuel ops g env e 4095`. -/
theorem evalValueWith_cardTypeCount_eq (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (e : ObjectExpr) :
    evalValueWith ops g env (.cardTypeCount e) =
      Int.ofNat ((evalObjectsFuel ops g env e 4095).foldl
        (fun acc v => (viewTypes (boardState g env) v).foldl pushUnique acc) #[]).size := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
    (.cardTypeCount e) (evalObjectsFuel ops g env e 4095) = _
  rfl

/-- CR 205.2a–b: `ValueExpr.cardTypeCount e` (used by Delirium / Tarmogoyf / Atraxa) is
universally bounded in `[0, 15]` across all games, zones, and object expressions. -/
theorem evalValueWith_cardTypeCount_bounds (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (e : ObjectExpr) :
    0 ≤ evalValueWith ops g env (.cardTypeCount e) ∧
    evalValueWith ops g env (.cardTypeCount e) ≤ 15 := by
  rw [evalValueWith_cardTypeCount_eq]
  let views := evalObjectsFuel ops g env e 4095
  have hnodup : ∀ (vs : List ObjectView) (acc : Array CardType),
      acc.toList.Nodup →
      (vs.foldl (fun a v => (viewTypes (boardState g env) v).foldl pushUnique a) acc).toList.Nodup := by
    intro vs
    induction vs with
    | nil => intro acc h; exact h
    | cons v rest ih =>
      intro acc h
      simp only [List.foldl_cons]
      exact ih _ (foldl_pushUnique_cardType_nodup_ct _ acc h)
  have hnd : (views.foldl (fun acc v => (viewTypes (boardState g env) v).foldl pushUnique acc) #[]).toList.Nodup := by
    rw [← Array.foldl_toList]
    exact hnodup views.toList #[] List.nodup_nil
  have hle : (views.foldl (fun acc v => (viewTypes (boardState g env) v).foldl pushUnique acc) #[]).size ≤ 15 := by
    rw [← Array.length_toList]
    exact CardType.nodup_length_le_fifteen _ hnd
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr hle⟩

/-- CR 205.2b: A single multi-type object carrying two distinct card types `#[t1, t2]` contributes
both card types (`= 2`) to `ValueExpr.cardTypeCount e`. -/
theorem evalValueWith_cardTypeCount_singleton_distinct_two (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (e : ObjectExpr) (o : GameObject) (t1 t2 : CardType)
    (hviews : evalObjectsFuel ops g env e 4095 = #[.live o])
    (htypes : (boardState g env).types o = #[t1, t2]) (hne : t1 ≠ t2) :
    evalValueWith ops g env (.cardTypeCount e) = 2 := by
  rw [evalValueWith_cardTypeCount_eq, hviews]
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, viewTypes_live, htypes]
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold pushUnique
  simp [hne.symm]

/-- CR 205.2a / 110.4a: `evalValueWith` on `ValueExpr.permanentTypeCount e` equals the
deduplicated cardinality of permanent card types across all views resolved by `e`. -/
theorem evalValueWith_permanentTypeCount_eq (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (e : ObjectExpr) :
    evalValueWith ops g env (.permanentTypeCount e) =
      Int.ofNat ((evalObjectsFuel ops g env e 4095).foldl
        (fun acc v => (viewTypes (boardState g env) v).foldl
          (fun a ct => if ct.isPermanentType then pushUnique a ct else a) acc) #[]).size := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
    (.permanentTypeCount e) (evalObjectsFuel ops g env e 4095) = _
  rfl

/-- CR 205.2a / 110.4a: `ValueExpr.permanentTypeCount e` is universally bounded in `[0, 6]`. -/
theorem evalValueWith_permanentTypeCount_bounds (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (e : ObjectExpr) :
    0 ≤ evalValueWith ops g env (.permanentTypeCount e) ∧
    evalValueWith ops g env (.permanentTypeCount e) ≤ 6 := by
  rw [evalValueWith_permanentTypeCount_eq]
  let views := evalObjectsFuel ops g env e 4095
  have hinv : ∀ (vs : List ObjectView) (acc : Array CardType),
      acc.toList.Nodup → (∀ t ∈ acc, t.isPermanentType = true) →
      let res := vs.foldl (fun a v =>
        (viewTypes (boardState g env) v).foldl
          (fun a' ct => if ct.isPermanentType then pushUnique a' ct else a') a) acc
      res.toList.Nodup ∧ ∀ t ∈ res, t.isPermanentType = true := by
    intro vs
    induction vs with
    | nil => intro acc hnd hp; exact ⟨hnd, hp⟩
    | cons v rest ih =>
      intro acc hnd hp
      simp only [List.foldl_cons]
      have hstep := foldl_pushUnique_permanent_nodup_and_perm_ct (viewTypes (boardState g env) v) acc hnd hp
      exact ih _ hstep.1 hstep.2
  have hres := hinv views.toList #[] List.nodup_nil (fun _ h => by simp at h)
  rw [← Array.foldl_toList]
  have hle : (views.toList.foldl (fun acc v =>
      (viewTypes (boardState g env) v).foldl
        (fun a ct => if ct.isPermanentType then pushUnique a ct else a) acc) #[]).size ≤ 6 := by
    rw [← Array.length_toList]
    have hsub : ∀ t ∈ (views.toList.foldl (fun acc v =>
        (viewTypes (boardState g env) v).foldl
          (fun a ct => if ct.isPermanentType then pushUnique a ct else a) acc) #[]).toList,
        t ∈ CardType.all.filter CardType.isPermanentType := by
      intro t ht
      exact List.mem_filter.mpr ⟨CardType.mem_all t, hres.2 t (Array.mem_toList_iff.mp ht)⟩
    exact CardType.permanentTypes_length ▸
      list_nodup_length_le_of_subset_ct _ (CardType.all.filter CardType.isPermanentType) hres.1 hsub
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr hle⟩

end EvalExpr

namespace ManaObjectPred

/-- CR 205.2b / 106.6: `ManaObjectPred.satisfies (.hasType t)` holds iff `t ∈ types`. -/
theorem satisfies_hasType (t : CardType) (types : Array CardType)
    (supertypes : Array Supertype) (subtypes : Array CardSubtype)
    (isCommander : Bool) (manaValue : Nat)
    (hasXInManaCost : Bool) (isColorless : Bool)
    (hasFreerunning : Bool) (hasDevoid : Bool)
    (notOwnedByCaster : Bool) (isFaceDown : Bool)
    (isMulticolored : Bool) (colors : ColorSet) :
    (ManaObjectPred.hasType t).satisfies types supertypes subtypes isCommander manaValue
      hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown
      isMulticolored colors = types.contains t := rfl

end ManaObjectPred

namespace ManaSpendRestriction

/-- CR 205.2b / 106.6: `.onlyForSpells (.hasType t) rs` allows a spend `s` iff
`s.spell = true ∧ t ∈ s.types`. -/
theorem allows_onlyForSpells_hasType_iff (t : CardType) (rs : Array SpellRiderSpec) (s : ManaSpend) :
    (ManaSpendRestriction.onlyForSpells (.hasType t) rs).allows s = true ↔
      s.spell = true ∧ t ∈ s.types := by
  unfold allows
  dsimp only
  rw [ManaObjectPred.satisfies_hasType t s.types s.supertypes s.subtypes s.isCommander s.manaValue
        s.hasXInManaCost s.spellIsColorless s.spellHasFreerunning s.spellHasDevoid
        s.spellNotOwnedByCaster s.spellIsFaceDown s.spellIsMulticolored s.spellColors,
      Bool.and_eq_true, array_contains_eq_true_iff_ct]

end ManaSpendRestriction

namespace Game

/-- CR 205.2b / 702.16: Protection from card type `ct` matches `src` iff `g.hasType src ct`. -/
theorem matchesProtectionQuality_cardType (g : Game) (holder src : GameObject) (ct : CardType)
    (youOverride? : Option PlayerId := none) :
    g.matchesProtectionQuality holder src (.cardType ct) youOverride? = g.hasType src ct := rfl

/-- CR 205.2b / 702.16: If `holder` has protection from card type `ct` and `g.hasType src ct = true`,
then `g.protectedFrom holder src = true`. -/
theorem protectedFrom_cardType_of_mem (g : Game) (holder src : GameObject) (ct : CardType)
    (hprot : KeywordAbility.protection (.cardType ct) ∈ g.effectiveKeywords holder)
    (ht : ct ∈ g.types src) :
    g.protectedFrom holder src = true := by
  unfold protectedFrom
  rw [Array.any_eq_true]
  obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hprot
  refine ⟨i, hi, ?_⟩
  rw [hget]
  dsimp only
  rw [matchesProtectionQuality_cardType]
  exact (hasType_iff g src ct).mpr ht

/-- CR 205.2b / 702.16: A multi-type source (e.g. an artifact creature with `t1, t2 ∈ g.types src`)
triggers protection from `t1` AND protection from `t2`. -/
theorem protectedFrom_cardType_multi_source (g : Game) (h1 h2 src : GameObject) (t1 t2 : CardType)
    (hp1 : KeywordAbility.protection (.cardType t1) ∈ g.effectiveKeywords h1)
    (hp2 : KeywordAbility.protection (.cardType t2) ∈ g.effectiveKeywords h2)
    (ht1 : t1 ∈ g.types src) (ht2 : t2 ∈ g.types src) :
    g.protectedFrom h1 src = true ∧ g.protectedFrom h2 src = true :=
  ⟨protectedFrom_cardType_of_mem g h1 src t1 hp1 ht1,
   protectedFrom_cardType_of_mem g h2 src t2 hp2 ht2⟩

private theorem withSpendAsAnyColor_preserves_type_fields_ct (g : Game) (p : PlayerId)
    (spend : ManaSpend) (forSource? : Option ObjectId) :
    let out := g.withSpendAsAnyColor p spend forSource?
    out.spell = spend.spell ∧
    out.unlockDoor = spend.unlockDoor ∧
    out.turnFaceUp = spend.turnFaceUp ∧
    out.types = spend.types ∧
    out.abilitySourceTypes = spend.abilitySourceTypes := by
  unfold withSpendAsAnyColor
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CR 205.2b / 106.6: For a proposed spell with live stack object `o`, `Game.proposedManaSpend`
populates `types` from `g.types o`. -/
theorem proposedManaSpend_spell_types (g : Game) (prop : ProposedSpell) (o : GameObject)
    (hkind : prop.kind = .spell) (hfind : g.findObject? prop.spellId = some o) :
    (g.proposedManaSpend prop).spell = true ∧
    (g.proposedManaSpend prop).types = g.types o := by
  unfold proposedManaSpend
  rw [hkind, hfind]
  dsimp only
  have hp := withSpendAsAnyColor_preserves_type_fields_ct g prop.caster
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
  exact ⟨hp.1, hp.2.2.2.1⟩

/-- CR 205.2b / 106.6: `Game.restrictionAllowsProposed` for `.onlyForSpells (.hasType t) rs`
allows a proposed spell `o` iff `t ∈ g.types o`. -/
theorem restrictionAllowsProposed_onlyForSpells_hasType_iff (g : Game) (prop : ProposedSpell)
    (o : GameObject) (t : CardType) (rs : Array SpellRiderSpec)
    (hkind : prop.kind = .spell) (hfind : g.findObject? prop.spellId = some o) :
    g.restrictionAllowsProposed (some (.onlyForSpells (.hasType t) rs)) prop = true ↔
      t ∈ g.types o := by
  unfold restrictionAllowsProposed
  rw [ManaSpendRestriction.allows_onlyForSpells_hasType_iff]
  have ⟨hsp, hty⟩ := proposedManaSpend_spell_types g prop o hkind hfind
  simp [hsp, hty]

/-- CR 205.2b / 106.6: A multi-type spell (e.g. an artifact creature spell) satisfies BOTH
`.onlyForSpells (.hasType t1)` AND `.onlyForSpells (.hasType t2)` mana spending restrictions. -/
theorem restrictionAllowsProposed_onlyForSpells_multi_type_both (g : Game) (prop : ProposedSpell)
    (o : GameObject) (t1 t2 : CardType) (rs1 rs2 : Array SpellRiderSpec)
    (hkind : prop.kind = .spell) (hfind : g.findObject? prop.spellId = some o)
    (ht1 : t1 ∈ g.types o) (ht2 : t2 ∈ g.types o) :
    g.restrictionAllowsProposed (some (.onlyForSpells (.hasType t1) rs1)) prop = true ∧
    g.restrictionAllowsProposed (some (.onlyForSpells (.hasType t2) rs2)) prop = true :=
  ⟨(restrictionAllowsProposed_onlyForSpells_hasType_iff g prop o t1 rs1 hkind hfind).mpr ht1,
   (restrictionAllowsProposed_onlyForSpells_hasType_iff g prop o t2 rs2 hkind hfind).mpr ht2⟩

/-- CR 205.2b / 106.6: For an activated-ability proposal with source `src`,
`Game.proposedManaSpend` populates `abilitySourceTypes` from `g.types src`. -/
theorem proposedManaSpend_activatedAbility_sourceTypes (g : Game) (prop : ProposedSpell)
    (src : GameObject) (hkind : prop.kind = .activatedAbility)
    (hsrc : g.proposedRestrictionSource prop = some src) :
    (g.proposedManaSpend prop).spell = false ∧
    (g.proposedManaSpend prop).unlockDoor = false ∧
    (g.proposedManaSpend prop).turnFaceUp = false ∧
    (g.proposedManaSpend prop).abilitySourceTypes = g.types src := by
  unfold proposedManaSpend
  rw [hkind, hsrc]
  dsimp only
  have hp := withSpendAsAnyColor_preserves_type_fields_ct g prop.caster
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
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩

/-- CR 205.2b / 106.6: `Game.restrictionAllowsProposed` for
`.onlyForAbilities (.sourceMatches (.hasType t) false)` allows an activated ability of `src`
iff `t ∈ g.types src`. -/
theorem restrictionAllowsProposed_onlyForAbilities_hasType_iff (g : Game) (prop : ProposedSpell)
    (src : GameObject) (t : CardType)
    (hkind : prop.kind = .activatedAbility)
    (hsrc : g.proposedRestrictionSource prop = some src) :
    g.restrictionAllowsProposed (some (.onlyForAbilities (.sourceMatches (.hasType t) false))) prop = true ↔
      t ∈ g.types src := by
  unfold restrictionAllowsProposed ManaSpendRestriction.allows ManaAbilityPred.satisfies
  have ⟨hsp, hun, htf, hty⟩ := proposedManaSpend_activatedAbility_sourceTypes g prop src hkind hsrc
  simp only [hsp, hun, htf, hty, Bool.not_false, Bool.and_true, Bool.true_and, Bool.true_or]
  rw [ManaObjectPred.satisfies_hasType, array_contains_eq_true_iff_ct]

/-- CR 205.2b / 601.2: `Game.evalCastFilter` on `.hasType t` equals `(boardState g env).hasType o t`. -/
theorem evalCastFilter_hasType (g : Game) (env : EvalEnv) (o : GameObject) (t : CardType) :
    g.evalCastFilter env o (.hasType t) = (EvalExpr.boardState g env).hasType o t := by
  unfold evalCastFilter
  have htr : relaxSpellKindForCastFilterTransform.mapObjectPred (.hasType t) = .hasType t := by
    rw [ExprTransform.mapObjectPred.eq_def]; rfl
  rw [htr]
  exact EvalExpr.evalObjectPredWith_hasType_live EvalExpr.fullOps g env o t {}

/-- CR 205.2b / 305.1 / 601.2: `Game.evalCastFilter` on `.all #[.hasType t, .isKind .spell]`
matches iff `o` has card type `t` and is not a land. -/
theorem evalCastFilter_hasType_spell (g : Game) (env : EvalEnv) (o : GameObject) (t : CardType) :
    g.evalCastFilter env o (.all #[.hasType t, .isKind .spell]) =
      ((EvalExpr.boardState g env).hasType o t && !(EvalExpr.boardState g env).isLand o) := by
  unfold evalCastFilter
  have htr : relaxSpellKindForCastFilterTransform.mapObjectPred (.all #[.hasType t, .isKind .spell]) =
      .all #[.hasType t, .not (.hasType .land)] := by
    rw [ExprTransform.mapObjectPred.eq_def]
    have h1 : relaxSpellKindForCastFilterTransform.mapObjectPred (.hasType t) = .hasType t := by
      rw [ExprTransform.mapObjectPred.eq_def]; rfl
    have h2 : relaxSpellKindForCastFilterTransform.mapObjectPred (.isKind .spell) = .not (.hasType .land) := by
      rw [ExprTransform.mapObjectPred.eq_def]; rfl
    have hmap :
        (#[ObjectPred.hasType t, .isKind .spell].attach.map fun ⟨p, _⟩ =>
          relaxSpellKindForCastFilterTransform.mapObjectPred p) =
        #[.hasType t, .not (.hasType .land)] := by
      apply Array.ext
      · simp
      · intro i hi1 hi2
        simp only [Array.getElem_map, Array.getElem_attach]
        match i with
        | 0 => exact h1
        | 1 => exact h2
    dsimp only; rw [hmap]; rfl
  rw [htr]
  unfold EvalExpr.evalObjectPred EvalExpr.evalObjectPredWith
  have hfuel : EvalExpr.defaultEvalFuel = (EvalExpr.defaultEvalFuel - 3) + 3 := rfl
  rw [hfuel, EvalExpr.evalObjectPredFuel.eq_def]
  change (#[ObjectPred.hasType t, .not (.hasType .land)].all fun q =>
    EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) q {}
      ((EvalExpr.defaultEvalFuel - 3) + 2)) = _
  rw [← Array.all_toList]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  have hp1 : EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) (.hasType t) {}
      ((EvalExpr.defaultEvalFuel - 3) + 2) = (EvalExpr.boardState g env).hasType o t := by
    rw [EvalExpr.evalObjectPredFuel.eq_def]; rfl
  have hp2 : EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) (.not (.hasType .land)) {}
      ((EvalExpr.defaultEvalFuel - 3) + 2) = !(EvalExpr.boardState g env).isLand o := by
    rw [EvalExpr.evalObjectPredFuel.eq_def]
    change (!EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) (.hasType .land) {}
      ((EvalExpr.defaultEvalFuel - 3) + 1)) = _
    rw [EvalExpr.evalObjectPredFuel.eq_def]; rfl
  rw [hp1, hp2]

/-- CR 205.2b / 305.1: A nonland artifact creature matches BOTH `"artifact spell"` and
`"creature spell"` cast filters in `Game.evalCastFilter`. -/
theorem evalCastFilter_artifactCreature_matches_both_spell_filters (g : Game) (env : EvalEnv)
    (o : GameObject)
    (hart : .artifact ∈ (EvalExpr.boardState g env).types o)
    (hcre : .creature ∈ (EvalExpr.boardState g env).types o)
    (hnl : (EvalExpr.boardState g env).isLand o = false) :
    g.evalCastFilter env o (.all #[.hasType .artifact, .isKind .spell]) = true ∧
    g.evalCastFilter env o (.all #[.hasType .creature, .isKind .spell]) = true := by
  rw [evalCastFilter_hasType_spell, evalCastFilter_hasType_spell, hnl,
      (hasType_iff _ o .artifact).mpr hart, (hasType_iff _ o .creature).mpr hcre]
  exact ⟨rfl, rfl⟩

/-- CR 205.2b / 115.1: Exact membership characterization for `legalPermanentTargets` on `.hasType t`. -/
theorem legalPermanentTargets_hasType_mem (g : Game) (caster : PlayerId) (t : CardType)
    (sourceId : Option ObjectId) (oid : ObjectId) :
    Target.permanent oid ∈ g.legalPermanentTargets caster (fun o => g.hasType o t) sourceId ↔
      ∃ o ∈ g.battlefield, o.id = oid ∧ t ∈ g.types o ∧ g.canBeTargetedBy caster o sourceId = true := by
  unfold legalPermanentTargets
  simp only [Array.mem_map, Array.mem_filter, Bool.and_eq_true, Target.permanent.injEq, hasType_iff]
  constructor
  · rintro ⟨o, ⟨hbf, ht, hcan⟩, rfl⟩
    exact ⟨o, hbf, rfl, ht, hcan⟩
  · rintro ⟨o, hbf, rfl, ht, hcan⟩
    exact ⟨o, ⟨hbf, ht, hcan⟩, rfl⟩

/-- CR 205.2b / 115.1: Exact biconditional membership for `legalTargetsForDomainLeaf` on
battlefield `.hasType t` (soundness and completeness). -/
theorem legalTargetsForDomainLeaf_battlefield_hasType_mem (g : Game) (caster : PlayerId)
    (t : CardType) (sourceId selfStackId : Option ObjectId) (env : EvalEnv)
    (hboard : env.lookBackState? = none) (oid : ObjectId) :
    Target.permanent oid ∈ g.legalTargetsForDomainLeaf caster
        (.object .battlefield (.hasType t)) sourceId selfStackId env ↔
      ∃ o ∈ g.battlefield, o.id = oid ∧ o.isOnBattlefield = true ∧
        t ∈ g.types o ∧ g.canBeTargetedBy caster o sourceId = true := by
  have hbd : EvalExpr.boardState g env = g := by
    unfold EvalExpr.boardState; rw [hboard]; rfl
  unfold legalTargetsForDomainLeaf
  have hfold : ∀ (xs : Array Target),
      Target.permanent oid ∈ xs.foldl pushUniqueTarget #[] ↔ Target.permanent oid ∈ xs := by
    intro xs; rw [mem_foldl_pushUniqueTarget_ct]; simp
  change Target.permanent oid ∈
    (g.legalPermanentTargets caster (fun o =>
      o.isOnBattlefield && true && EvalExpr.evalObjectPred g env (.live o) (.hasType t)) sourceId).foldl
      pushUniqueTarget #[] ↔ _
  rw [hfold]
  unfold legalPermanentTargets EvalExpr.evalObjectPred
  simp only [Array.mem_map, Array.mem_filter, Bool.and_eq_true, Bool.and_true,
    Target.permanent.injEq, EvalExpr.evalObjectPredWith_hasType_live, hbd, hasType_iff]
  constructor
  · rintro ⟨o, ⟨hbf, ⟨hon, ht⟩, hcan⟩, rfl⟩
    exact ⟨o, hbf, rfl, hon, ht, hcan⟩
  · rintro ⟨o, hbf, rfl, hon, ht, hcan⟩
    exact ⟨o, ⟨hbf, ⟨hon, ht⟩, hcan⟩, rfl⟩

/-- CR 205.2b–c / 115.1 / 115.5: Exact biconditional membership for `legalTargetsForDomainLeaf`
on stack `.hasType t` (matches both card spells and stack spell copies carrying type `t`, while
excluding self). -/
theorem legalTargetsForDomainLeaf_stack_hasType_mem (g : Game) (caster : PlayerId)
    (t : CardType) (sourceId selfStackId : Option ObjectId) (env : EvalEnv)
    (hboard : env.lookBackState? = none) (oid : ObjectId) :
    Target.card oid ∈ g.legalTargetsForDomainLeaf caster
        (.object .stack (.hasType t)) sourceId selfStackId env ↔
      ∃ e ∈ g.stack, ∃ o : GameObject,
        g.findObject? e.objectId = some o ∧ o.id = oid ∧ o.zone = .stack ∧
        some o.id ≠ selfStackId ∧ t ∈ g.types o := by
  have hbd : EvalExpr.boardState g env = g := by
    unfold EvalExpr.boardState; rw [hboard]; rfl
  unfold legalTargetsForDomainLeaf
  have hfold : ∀ (xs : Array Target),
      Target.card oid ∈ xs.foldl pushUniqueTarget #[] ↔ Target.card oid ∈ xs := by
    intro xs; rw [mem_foldl_pushUniqueTarget_ct]; simp
  change Target.card oid ∈
    (g.stack.filterMap fun e =>
      match g.findObject? e.objectId with
      | some o =>
        if o.zone == .stack && some o.id != selfStackId && true &&
            EvalExpr.evalObjectPred g env (.live o) (.hasType t) then
          some (Target.card o.id)
        else none
      | none => none).foldl pushUniqueTarget #[] ↔ _
  rw [hfold, Array.mem_filterMap]
  constructor
  · rintro ⟨e, he, hfm⟩
    cases hfind : g.findObject? e.objectId with
    | none => simp [hfind] at hfm
    | some o =>
      rw [hfind] at hfm
      dsimp only at hfm
      split at hfm
      · rename_i hcond
        simp only [Option.some.injEq, Target.card.injEq] at hfm
        simp only [Bool.and_eq_true, Bool.and_true, beq_iff_eq, bne_iff_ne] at hcond
        rcases hcond with ⟨⟨hz, hne⟩, hpred⟩
        unfold EvalExpr.evalObjectPred at hpred
        rw [EvalExpr.evalObjectPredWith_hasType_live, hbd, hasType_iff] at hpred
        exact ⟨e, he, o, hfind, hfm, hz, hne, hpred⟩
      · cases hfm
  · rintro ⟨e, he, o, hfind, rfl, hz, hne, ht⟩
    refine ⟨e, he, ?_⟩
    rw [hfind]
    have hpred : EvalExpr.evalObjectPred g env (.live o) (.hasType t) = true := by
      unfold EvalExpr.evalObjectPred
      rw [EvalExpr.evalObjectPredWith_hasType_live, hbd]
      exact (hasType_iff g o t).mpr ht
    have hneB : (some o.id != selfStackId) = true := bne_iff_ne.mpr hne
    simp [hz, hneB, hpred]

/-- CR 205.2b–c / 115.1: Exact biconditional membership for `legalTargetsForDomainLeaf` on
exile `.hasType t` (matches both exiled cards and exiled card copies carrying type `t`). -/
theorem legalTargetsForDomainLeaf_exile_hasType_mem (g : Game) (caster : PlayerId)
    (t : CardType) (sourceId selfStackId : Option ObjectId) (env : EvalEnv)
    (hboard : env.lookBackState? = none) (oid : ObjectId) :
    Target.card oid ∈ g.legalTargetsForDomainLeaf caster
        (.object .exile (.hasType t)) sourceId selfStackId env ↔
      ∃ o ∈ g.zoneObjects .exile, o.id = oid ∧ t ∈ g.types o := by
  have hbd : EvalExpr.boardState g env = g := by
    unfold EvalExpr.boardState; rw [hboard]; rfl
  unfold legalTargetsForDomainLeaf
  have hfold : ∀ (xs : Array Target),
      Target.card oid ∈ xs.foldl pushUniqueTarget #[] ↔ Target.card oid ∈ xs := by
    intro xs; rw [mem_foldl_pushUniqueTarget_ct]; simp
  change Target.card oid ∈
    ((g.zoneObjects .exile).filterMap fun o =>
      if true && EvalExpr.evalObjectPred g env (.live o) (.hasType t) then
        some (Target.card o.id)
      else none).foldl pushUniqueTarget #[] ↔ _
  rw [hfold, Array.mem_filterMap]
  constructor
  · rintro ⟨o, ho, hfm⟩
    split at hfm
    · rename_i hcond
      simp only [Option.some.injEq, Target.card.injEq] at hfm
      simp only [Bool.true_and] at hcond
      unfold EvalExpr.evalObjectPred at hcond
      rw [EvalExpr.evalObjectPredWith_hasType_live, hbd, hasType_iff] at hcond
      exact ⟨o, ho, hfm, hcond⟩
    · cases hfm
  · rintro ⟨o, ho, rfl, ht⟩
    refine ⟨o, ho, ?_⟩
    have hpred : EvalExpr.evalObjectPred g env (.live o) (.hasType t) = true := by
      unfold EvalExpr.evalObjectPred
      rw [EvalExpr.evalObjectPredWith_hasType_live, hbd]
      exact (hasType_iff g o t).mpr ht
    simp [hpred]

/-- CR 205.2b–c / 404.1 / 115.1: Exact biconditional membership for `legalGraveyardCardTargets`
on `.hasType t`: requires `isDiscardableCard o` (excluding tokens and non-card copies) and `t ∈ g.types o`. -/
theorem legalGraveyardCardTargets_hasType_mem (g : Game) (p : PlayerId) (t : CardType)
    (oid : ObjectId) :
    Target.card oid ∈ g.legalGraveyardCardTargets p (fun o => g.hasType o t) ↔
      ∃ pl, g.findPlayer? p = some pl ∧ ∃ id ∈ pl.graveyard, ∃ o,
        g.findObject? id = some o ∧ o.id = oid ∧ isDiscardableCard o = true ∧ t ∈ g.types o := by
  unfold legalGraveyardCardTargets
  cases hpl : g.findPlayer? p with
  | none => simp
  | some pl =>
    simp only [Option.map_some, Option.getD_some, Array.mem_filterMap]
    constructor
    · rintro ⟨id, hid, hfm⟩
      cases hfo : g.findObject? id with
      | none => simp [hfo] at hfm
      | some o =>
        rw [hfo] at hfm
        dsimp only at hfm
        split at hfm
        · rename_i hcond
          simp only [Option.some.injEq, Target.card.injEq] at hfm
          simp only [Bool.and_eq_true, hasType_iff] at hcond
          exact ⟨pl, rfl, id, hid, o, hfo, hfm, hcond.1, hcond.2⟩
        · cases hfm
    · rintro ⟨pl', hpl', id, hid, o, hfo, rfl, hdisc, ht⟩
      cases hpl'
      refine ⟨id, hid, ?_⟩
      simp [hfo, hdisc, (hasType_iff g o t).mpr ht]

/-- CR 205.2b / 115.1: A targetable multi-type battlefield permanent (e.g. an artifact creature)
is simultaneously enumerated by `Game.legalTargetsForDomain` for BOTH `.object .battlefield (.hasType t1)`
AND `.object .battlefield (.hasType t2)`. -/
theorem legalTargetsForDomain_battlefield_hasType_multi_mem (g : Game) (caster : PlayerId)
    (o : GameObject) (t1 t2 : CardType) (sourceId stackObjId : Option ObjectId)
    (hbf : o ∈ g.battlefield) (hon : o.isOnBattlefield = true)
    (ht1 : t1 ∈ g.types o) (ht2 : t2 ∈ g.types o)
    (hcan : g.canBeTargetedBy caster o sourceId = true) :
    Target.permanent o.id ∈ g.legalTargetsForDomain caster (.object .battlefield (.hasType t1)) sourceId stackObjId ∧
    Target.permanent o.id ∈ g.legalTargetsForDomain caster (.object .battlefield (.hasType t2)) sourceId stackObjId := by
  have hmem : ∀ t, t ∈ g.types o →
      Target.permanent o.id ∈ g.legalTargetsForDomain caster (.object .battlefield (.hasType t)) sourceId stackObjId := by
    intro t ht
    unfold legalTargetsForDomain
    rw [legalTargetsForDomainLeaf_battlefield_hasType_mem g caster t sourceId _ _ rfl o.id]
    exact ⟨o, hbf, rfl, hon, ht, hcan⟩
  exact ⟨hmem t1 ht1, hmem t2 ht2⟩

private theorem buildTargetAttrCache_needTypes_lookup_ct (g : Game)
    (gc : PreparedGroupConstraint)
    (hgc : gc = .shareCharacteristic .cardType ∨ ∃ n, gc = .minCardTypes n)
    (targets : Array Target) (useLki : Bool) (t : Target) (ht : t ∈ targets) :
    (buildTargetAttrCache g #[gc] targets useLki).getD t {} =
      computeTargetAttrs g false false false false true false false false false false t useLki := by
  let f : Target → TargetAttrs :=
    fun x => computeTargetAttrs g false false false false true false false false false false x useLki
  have hbuild :
      buildTargetAttrCache g #[gc] targets useLki =
        targets.toList.foldl (fun (c : Std.HashMap Target TargetAttrs) x =>
          if !c.contains x then c.insert x (f x) else c) {} := by
    have hstep :
        buildTargetAttrCache g #[gc] targets useLki =
          (ForIn.forIn (m := Id) targets.toList ({} : Std.HashMap Target TargetAttrs) (fun x r =>
            if (!r.contains x) = true then pure (ForInStep.yield (r.insert x (f x)))
            else pure (ForInStep.yield r))).run := by
      rcases hgc with rfl | ⟨n, rfl⟩
      · unfold buildTargetAttrCache
        simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, Id.run, pure, bind]
        rfl
      · unfold buildTargetAttrCache
        simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, Id.run, pure, bind]
        rfl
    rw [hstep]
    suffices ∀ (xs : List Target) (init : Std.HashMap Target TargetAttrs),
        (ForIn.forIn (m := Id) xs init (fun x r =>
          if (!r.contains x) = true then pure (ForInStep.yield (r.insert x (f x)))
          else pure (ForInStep.yield r))).run =
        xs.foldl (fun c x => if !c.contains x then c.insert x (f x) else c) init from
      this targets.toList {}
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons, List.forIn_cons, pure, bind]
      cases hcx : init.contains x with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih init
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ih (init.insert x (f x))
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
  | nil => intro acc hacc; exact ⟨hacc, fun _ hx => nomatch hx⟩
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

/-- CR 205.2b / 115.1: Public `Game.satisfiesGroupConstraint` for `.shareCharacteristic .cardType`
on any non-empty target tuple holds iff every target resolves to an object and all share at least
one card type evaluated through Layer 4 (`computeTargetAttrs`). -/
theorem satisfiesGroupConstraint_shareCardType_iff (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (targets : Array Target) (useLki : Bool)
    (hne : targets.isEmpty = false) :
    g.satisfiesGroupConstraint caster sourceId (.shareCharacteristic .cardType) targets useLki = true ↔
      (∀ t ∈ targets,
        (computeTargetAttrs g false false false false true false false false false false t useLki).hasObj = true) ∧
      ∃ ct : CardType, ∀ t ∈ targets,
        ct ∈ (computeTargetAttrs g false false false false true false false false false false t useLki).types := by
  have hpos : 0 < targets.size := by
    cases hsz : targets.size with
    | zero => exfalso; exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hsz) (by simp [hne])
    | succ k => exact Nat.zero_lt_succ k
  unfold satisfiesGroupConstraint satisfiesPreparedConstraint prepareGroupConstraint
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  unfold satisfiesPreparedConstraintWith
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hlook := buildTargetAttrCache_needTypes_lookup_ct g (.shareCharacteristic .cardType)
    (Or.inl rfl) targets useLki
  have hallObj : (targets.all fun t => ((buildTargetAttrCache g #[.shareCharacteristic .cardType] targets useLki).getD t {}).hasObj) = true ↔
      ∀ t ∈ targets, (computeTargetAttrs g false false false false true false false false false false t useLki).hasObj = true := by
    rw [Array.all_eq_true]
    constructor
    · intro h t ht
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ht
      have h1 := h i hi
      rwa [hlook targets[i] (Array.getElem_mem hi)] at h1
    · intro h i hi
      rw [hlook targets[i] (Array.getElem_mem hi)]
      exact h targets[i] (Array.getElem_mem hi)
  have ht0 : targets[0]? = some (targets[0]'hpos) := Array.getElem?_eq_getElem hpos
  by_cases hobj : (targets.all fun t => ((buildTargetAttrCache g #[.shareCharacteristic .cardType] targets useLki).getD t {}).hasObj) = true
  · simp only [hobj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht0,
      hlook (targets[0]'hpos) (Array.getElem_mem hpos), Array.any_eq_true, Array.all_eq_true]
    constructor
    · rintro ⟨i, hi, hall⟩
      refine ⟨hallObj.mp hobj, (computeTargetAttrs g false false false false true false false false false false (targets[0]'hpos) useLki).types[i], ?_⟩
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp ht
      have hj' := hall j hj
      rw [hlook targets[j] (Array.getElem_mem hj), array_contains_eq_true_iff_ct] at hj'
      exact hj'
    · rintro ⟨_, ct, hct⟩
      have hct0 := hct (targets[0]'hpos) (Array.getElem_mem hpos)
      obtain ⟨i, hi, hgi⟩ := Array.mem_iff_getElem.mp hct0
      refine ⟨i, hi, fun j hj => ?_⟩
      rw [hgi, hlook targets[j] (Array.getElem_mem hj), array_contains_eq_true_iff_ct]
      exact hct targets[j] (Array.getElem_mem hj)
  · simp only [Bool.eq_false_iff.mpr hobj, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨h1, _⟩
    exact hobj (hallObj.mpr h1)

/-- CR 205.2b / 115.1: `Game.satisfiesGroupConstraint` for `.shareCharacteristic .cardType` on
two live permanents `o1` and `o2` holds iff they share at least one card type `t : CardType`. -/
theorem satisfiesGroupConstraint_shareCardType_pair_iff (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (id1 id2 : ObjectId) (o1 o2 : GameObject)
    (hfind1 : g.findObject? id1 = some o1) (hfind2 : g.findObject? id2 = some o2) :
    g.satisfiesGroupConstraint caster sourceId (.shareCharacteristic .cardType)
      #[.permanent id1, .permanent id2] false = true ↔
      ∃ t : CardType, t ∈ g.types o1 ∧ t ∈ g.types o2 := by
  rw [satisfiesGroupConstraint_shareCardType_iff g caster sourceId
      #[.permanent id1, .permanent id2] false rfl]
  have ha1 : computeTargetAttrs g false false false false true false false false false false (.permanent id1) false =
      { hasObj := true, types := g.types o1 } := by
    simp [computeTargetAttrs, hfind1]
  have ha2 : computeTargetAttrs g false false false false true false false false false false (.permanent id2) false =
      { hasObj := true, types := g.types o2 } := by
    simp [computeTargetAttrs, hfind2]
  constructor
  · rintro ⟨_, t, ht⟩
    have h1 := ht (.permanent id1) (by simp)
    have h2 := ht (.permanent id2) (by simp)
    rw [ha1] at h1; rw [ha2] at h2
    exact ⟨t, h1, h2⟩
  · rintro ⟨t, h1, h2⟩
    refine ⟨?_, t, ?_⟩
    · intro x hx
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [ha1]
      · simp [ha2]
    · intro x hx
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simpa [ha1] using h1
      · simpa [ha2] using h2

/-- CR 205.2b / 115.1: A single multi-type target (e.g. an artifact creature with `t1 ≠ t2`)
satisfies `.minCardTypes 2` on its own! -/
theorem satisfiesGroupConstraint_minCardTypes_single_multi (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (oid : ObjectId) (o : GameObject) (t1 t2 : CardType)
    (hfind : g.findObject? oid = some o)
    (htypes : g.types o = #[t1, t2]) (hne : t1 ≠ t2) :
    g.satisfiesGroupConstraint caster sourceId (.minCardTypes 2) #[.permanent oid] false = true := by
  unfold satisfiesGroupConstraint satisfiesPreparedConstraint prepareGroupConstraint
  have hneArr : (#[Target.permanent oid]).isEmpty = false := rfl
  simp only [hneArr, Bool.false_eq_true, ↓reduceIte]
  unfold satisfiesPreparedConstraintWith
  have hlook := buildTargetAttrCache_needTypes_lookup_ct g (.minCardTypes 2)
    (Or.inr ⟨2, rfl⟩) #[.permanent oid] false (.permanent oid) (by simp)
  have ha : computeTargetAttrs g false false false false true false false false false false (.permanent oid) false =
      { hasObj := true, types := #[t1, t2] } := by
    simp [computeTargetAttrs, hfind, htypes]
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, hlook, ha]
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil]
  simp [hne.symm]

/-- Helper: `evalTriggerPred` on `.hasType t` equals `g.hasType cand t`. -/
theorem evalTriggerPred_hasType (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (t : CardType) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl cand (.hasType t) triggerSubject? matchCtx? = g.hasType cand t := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore
    dsimp only
    rw [EvalExpr.evalObjectPredWith_hasType_live]
    rfl
  | some mc =>
    unfold evalTriggerPred
    dsimp only
    rw [EvalExpr.evalObjectPredWith_hasType_live]
    rfl

/-- CR 205.2b / 603.2: Casting a spell that does NOT have card type `t` never matches
`.castSpell caster (.hasType t) ...`. -/
theorem matchCastAndTargetPattern_castTypedSpell_singleton_nonMatch_empty
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (spellSnap : EventObject) (casterP : PlayerId) (evFrom : Zone)
    (hcast : e.change = .rules (.cast (.spellCast spellSnap casterP evFrom)))
    (src : GameObject) (srcCtrl : PlayerId) (caster : PlayerFilter) (t : CardType)
    (fromZ? : Option ZoneKind) (manaSpent? : Option ManaSpentPred)
    (mustBePrepared : Bool) (nthOfFilter? : Option Nat)
    (targets? : Option RecipientFilter) (manaSymbolColor? : Option Color)
    (duringTurnOf? : Option PlayerFilter) (hasXInManaCost : Bool)
    (notFromZ? : Option ZoneKind) (onlySingleTarget requireTargets : Bool)
    (notOwnedByCaster otherThanFirst : Bool)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool)
    (hnoT : post.hasType (findTriggerEventObj post spellSnap) t = false) :
    matchCastAndTargetPattern pre post #[e] src srcCtrl
      (.castSpell caster (.hasType t) fromZ? manaSpent? mustBePrepared nthOfFilter?
        targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
        requireTargets notOwnedByCaster otherThanFirst)
      limit matchCtx? preferSpellCause = #[] := by
  have htrig : post.evalTriggerPred src srcCtrl (findTriggerEventObj post spellSnap)
      (.hasType t) none matchCtx? = false := by
    rw [evalTriggerPred_hasType post src srcCtrl _ t none matchCtx?]; exact hnoT
  unfold matchCastAndTargetPattern
  simp [hcast, htrig]

/-- CR 205.2b / 603.2: Soundness converse — any trigger match for `.castSpell caster (.hasType t) ...`
on a singleton batch must come from a `.spellCast` event whose spell has card type `t`. -/
theorem matchCastAndTargetPattern_castTypedSpell_singleton_hit_implies_hasType
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (caster : PlayerFilter) (t : CardType)
    (fromZ? : Option ZoneKind) (manaSpent? : Option ManaSpentPred)
    (mustBePrepared : Bool) (nthOfFilter? : Option Nat)
    (targets? : Option RecipientFilter) (manaSymbolColor? : Option Color)
    (duringTurnOf? : Option PlayerFilter) (hasXInManaCost : Bool)
    (notFromZ? : Option ZoneKind) (onlySingleTarget requireTargets : Bool)
    (notOwnedByCaster otherThanFirst : Bool)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool)
    (hne : matchCastAndTargetPattern pre post #[e] src srcCtrl
      (.castSpell caster (.hasType t) fromZ? manaSpent? mustBePrepared nthOfFilter?
        targets? manaSymbolColor? duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget
        requireTargets notOwnedByCaster otherThanFirst)
      limit matchCtx? preferSpellCause ≠ #[]) :
    ∃ spellSnap casterP evFrom,
      e.change = .rules (.cast (.spellCast spellSnap casterP evFrom)) ∧
      t ∈ post.types (findTriggerEventObj post spellSnap) := by
  cases hch : e.change with
  | engine _ => exfalso; apply hne; unfold matchCastAndTargetPattern; simp [hch]
  | rules r =>
    cases r with
    | cast c =>
      cases c with
      | spellCast spellSnap casterP evFrom =>
        refine ⟨spellSnap, casterP, evFrom, rfl, ?_⟩
        cases ht : post.hasType (findTriggerEventObj post spellSnap) t with
        | true => exact (hasType_iff _ _ t).mp ht
        | false =>
          exact absurd (matchCastAndTargetPattern_castTypedSpell_singleton_nonMatch_empty
            pre post e spellSnap casterP evFrom hch src srcCtrl caster t fromZ? manaSpent?
            mustBePrepared nthOfFilter? targets? manaSymbolColor? duringTurnOf? hasXInManaCost
            notFromZ? onlySingleTarget requireTargets notOwnedByCaster otherThanFirst limit
            matchCtx? preferSpellCause ht) hne
      | _ => exfalso; apply hne; unfold matchCastAndTargetPattern; simp [hch]
    | _ => exfalso; apply hne; unfold matchCastAndTargetPattern; simp [hch]

/-- CR 205.2b–c / 603.2 / 707.10: Copying a spell that does NOT have card type `t` never matches
`.copySpell copier (.hasType t)`. -/
theorem matchCastAndTargetPattern_copyTypedSpell_singleton_nonMatch_empty
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (origId : ObjectId) (copySnap : EventObject) (ctrl : PlayerId)
    (hcopy : e.change = .rules (.stackObject (.copied origId copySnap ctrl)))
    (src : GameObject) (srcCtrl : PlayerId) (copier : PlayerFilter) (t : CardType)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool)
    (hnoT : post.hasType (findTriggerEventObj post copySnap) t = false) :
    matchCastAndTargetPattern pre post #[e] src srcCtrl
      (.copySpell copier (.hasType t)) limit matchCtx? preferSpellCause = #[] := by
  have htrig : post.evalTriggerPred src srcCtrl (findTriggerEventObj post copySnap)
      (.hasType t) none matchCtx? = false := by
    rw [evalTriggerPred_hasType post src srcCtrl _ t none matchCtx?]; exact hnoT
  unfold matchCastAndTargetPattern
  simp [hcopy, htrig]

/-- CR 205.2b–c / 603.2 / 707.10: Any trigger match for `.copySpell copier (.hasType t)` on a
singleton batch must come from a `.copied` event whose copy has card type `t`. -/
theorem matchCastAndTargetPattern_copyTypedSpell_singleton_hit_implies_hasType
    (pre : GameSnapshot) (post : Game) (e : GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (copier : PlayerFilter) (t : CardType)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (preferSpellCause : Bool)
    (hne : matchCastAndTargetPattern pre post #[e] src srcCtrl
      (.copySpell copier (.hasType t)) limit matchCtx? preferSpellCause ≠ #[]) :
    ∃ origId copySnap ctrl,
      e.change = .rules (.stackObject (.copied origId copySnap ctrl)) ∧
      t ∈ post.types (findTriggerEventObj post copySnap) := by
  cases hch : e.change with
  | engine _ => exfalso; apply hne; unfold matchCastAndTargetPattern; simp [hch]
  | rules r =>
    cases r with
    | stackObject so =>
      cases so with
      | copied origId copySnap ctrl =>
        refine ⟨origId, copySnap, ctrl, rfl, ?_⟩
        cases ht : post.hasType (findTriggerEventObj post copySnap) t with
        | true => exact (hasType_iff _ _ t).mp ht
        | false =>
          exact absurd (matchCastAndTargetPattern_copyTypedSpell_singleton_nonMatch_empty
            pre post e origId copySnap ctrl hch src srcCtrl copier t limit matchCtx?
            preferSpellCause ht) hne
      | _ => exfalso; apply hne; unfold matchCastAndTargetPattern; simp [hch]
    | _ => exfalso; apply hne; unfold matchCastAndTargetPattern; simp [hch]

private theorem matchZoneAndResourcePattern_singleton_zoneChange_ct
    (pre : GameSnapshot) (post board : Game) (e : GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (subj : ObjectPred) (fromZ toZ : ZoneEndpointSpec)
    (verb? : Option ZoneVerb) (actor? causedBy? : Option PlayerFilter)
    (enteredTapped? : Option Bool) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx) :
    let pat := TriggerPattern.zoneChange subj fromZ toZ verb? actor? causedBy? enteredTapped?
    matchZoneAndResourcePattern pre post #[e] board src srcCtrl grouping pat limit matchCtx? =
      match matchZoneChangeOne pre post board src srcCtrl grouping pat
        subj fromZ toZ verb? actor? causedBy? enteredTapped? matchCtx? 0 e with
      | some h => #[h]
      | none => #[] := by
  dsimp only
  unfold matchZoneAndResourcePattern
  have hsz : (#[e] : Array GameEvent).size = 1 := rfl
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [hsz, forIn_range_one_id_ct, Id.run, pure, bind, hget]
  cases hres : matchZoneChangeOne pre post board src srcCtrl grouping
      (.zoneChange subj fromZ toZ verb? actor? causedBy? enteredTapped?)
      subj fromZ toZ verb? actor? causedBy? enteredTapped? matchCtx? 0 e <;> rfl

/-- CR 205.2b–c / 603.2: A battlefield-created token event (`ZoneEvent.created`) in
`matchZoneChangeOne` matches a `.zoneChange (.hasType t) .any .battlefield ...`
trigger iff the entering token has card type `t` (when not suppressed). -/
theorem matchZoneChangeOne_created_hasType_iff (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (t : CardType)
    (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (e : GameEvent)
    (obj : EventObject) (ctrl : PlayerId)
    (hch : e.change = .rules (.zone (.created obj ctrl)))
    (hbf : obj.zone = .battlefield) (hpo : obj.phasedOut = false)
    (hkarn : post.eventSuppressedByKarn e (some src) = false) :
    let pat := TriggerPattern.zoneChange (.hasType t) .any .battlefield none none none none
    (matchZoneChangeOne pre post board src srcCtrl grouping pat
      (.hasType t) .any .battlefield none none none none matchCtx? eIdx e).isSome = true ↔
      t ∈ board.types (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }) := by
  dsimp only
  unfold matchZoneChangeOne
  rw [hch]
  have hcond : (obj.zone == .battlefield && !obj.phasedOut && !post.eventSuppressedByKarn e (some src)) = true := by
    simp [hbf, hpo, hkarn]
  have hz1 : zoneEndpointMatches board src srcCtrl .any (.outside ctrl) matchCtx? = true := rfl
  have hz2 : zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? = true := by
    unfold zoneEndpointMatches ZoneEndpointSpec.battlefield ZoneEndpointSpec.ofZone
    simp only [Array.contains, ← Array.any_toList, List.any_cons, List.any_nil, Bool.or_false]
    rfl
  have htrig : board.evalTriggerPred src srcCtrl
      (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) })
      (.hasType t) none matchCtx? =
      board.hasType (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }) t :=
    evalTriggerPred_hasType board src srcCtrl _ t none matchCtx?
  simp only [hcond, Bool.and_true, hz1, hz2, ↓reduceIte, Option.isNone_none, Option.all_none, htrig]
  cases ht : board.hasType (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }) t with
  | true =>
    simp only [↓reduceIte, Option.isSome_some, true_iff]
    exact (hasType_iff _ _ t).mp ht
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
    intro hm
    have htrue := (hasType_iff _ _ t).mpr hm
    rw [ht] at htrue; cases htrue

/-- CR 205.2b–c / 603.2: Public `matchZoneAndResourcePattern` for an ETB trigger
`"Whenever a <type> enters"` on a singleton token-creation event matches (non-empty) iff
the created token has card type `t`. -/
theorem matchZoneAndResourcePattern_etb_created_hasType_iff (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (t : CardType)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (e : GameEvent)
    (obj : EventObject) (ctrl : PlayerId)
    (hch : e.change = .rules (.zone (.created obj ctrl)))
    (hbf : obj.zone = .battlefield) (hpo : obj.phasedOut = false)
    (hkarn : post.eventSuppressedByKarn e (some src) = false) :
    let pat := TriggerPattern.zoneChange (.hasType t) .any .battlefield none none none none
    (matchZoneAndResourcePattern pre post #[e] board src srcCtrl grouping pat limit matchCtx?).isEmpty = false ↔
      t ∈ board.types (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }) := by
  dsimp only
  rw [matchZoneAndResourcePattern_singleton_zoneChange_ct]
  have hhit := matchZoneChangeOne_created_hasType_iff pre post board src srcCtrl grouping t
    matchCtx? 0 e obj ctrl hch hbf hpo hkarn
  cases hres : matchZoneChangeOne pre post board src srcCtrl grouping
      (.zoneChange (.hasType t) .any .battlefield none none none none)
      (.hasType t) .any .battlefield none none none none matchCtx? 0 e with
  | none =>
    simp only [hres, Option.isSome_none, Bool.false_eq_true, false_iff] at hhit
    exact ⟨fun h => Bool.noConfusion h, fun hm => absurd hm hhit⟩
  | some p =>
    simp only [hres, Option.isSome_some, true_iff] at hhit
    exact ⟨fun _ => hhit, fun _ => rfl⟩

/-- CR 205.2b / 603.2: A battlefield-entry move (`ZoneEvent.moved`) from non-battlefield `evFrom`
to `.battlefield` matches a `.zoneChange (.hasType t) .any .battlefield` trigger iff the entered
object has card type `t` (so a multi-type artifact creature entering triggers BOTH artifact-ETB
and creature-ETB abilities!). -/
theorem matchZoneChangeOne_etb_moved_hasType_iff (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (t : CardType)
    (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (e : GameEvent)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool)
    (hch : e.change = .rules (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)))
    (hfrom : evFrom ≠ .battlefield) (hpo : after.phasedOut = false)
    (hkarn : post.eventSuppressedByKarn e (some src) = false) :
    let pat := TriggerPattern.zoneChange (.hasType t) .any .battlefield none none none none
    (matchZoneChangeOne pre post board src srcCtrl grouping pat
      (.hasType t) .any .battlefield none none none none matchCtx? eIdx e).isSome = true ↔
      t ∈ board.types (findTriggerEventObj post after) := by
  dsimp only
  unfold matchZoneChangeOne
  rw [hch]
  have hneBf : (evFrom != .battlefield) = true := bne_iff_ne.mpr hfrom
  have hbfEq : (Zone.battlefield == Zone.battlefield) = true := rfl
  have hbfNe : (Zone.battlefield != Zone.battlefield) = false := rfl
  have hlb : (TriggerPattern.zoneChange (.hasType t) .any .battlefield none none none none).usesLookBack = false := by
    unfold TriggerPattern.usesLookBack ZoneEndpointSpec.isBattlefieldOnly
    rfl
  have hz1 : zoneEndpointMatches board src srcCtrl .any evFrom matchCtx? = true := rfl
  have hz2 : zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? = true := by
    unfold zoneEndpointMatches ZoneEndpointSpec.battlefield ZoneEndpointSpec.ofZone
    simp only [Array.contains, ← Array.any_toList, List.any_cons, List.any_nil, Bool.or_false]
    rfl
  have htrig : board.evalTriggerPred src srcCtrl (findTriggerEventObj post after) (.hasType t) none matchCtx? =
      board.hasType (findTriggerEventObj post after) t :=
    evalTriggerPred_hasType board src srcCtrl _ t none matchCtx?
  simp only [hneBf, hbfEq, hbfNe, Bool.and_true, hpo, hkarn, Bool.or_false,
    Bool.not_false, hlb, Bool.and_false, Bool.false_and, Bool.or_true, hz1, hz2,
    Option.all_none, Bool.false_eq_true, ↓reduceIte, htrig]
  cases ht : board.hasType (findTriggerEventObj post after) t with
  | true =>
    simp only [↓reduceIte, Option.isSome_some, true_iff]
    exact (hasType_iff _ _ t).mp ht
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
    intro hm
    have htrue := (hasType_iff _ _ t).mpr hm
    rw [ht] at htrue; cases htrue

/-- CR 205.2b / 603.2: Public `matchZoneAndResourcePattern` for an ETB trigger
`"Whenever a <type> enters"` on a singleton battlefield-entry move matches (non-empty) iff
the entered object has card type `t`. -/
theorem matchZoneAndResourcePattern_etb_moved_hasType_iff (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (t : CardType)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (e : GameEvent)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool)
    (hch : e.change = .rules (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)))
    (hfrom : evFrom ≠ .battlefield) (hpo : after.phasedOut = false)
    (hkarn : post.eventSuppressedByKarn e (some src) = false) :
    let pat := TriggerPattern.zoneChange (.hasType t) .any .battlefield none none none none
    (matchZoneAndResourcePattern pre post #[e] board src srcCtrl grouping pat limit matchCtx?).isEmpty = false ↔
      t ∈ board.types (findTriggerEventObj post after) := by
  dsimp only
  rw [matchZoneAndResourcePattern_singleton_zoneChange_ct]
  have hhit := matchZoneChangeOne_etb_moved_hasType_iff pre post board src srcCtrl grouping t
    matchCtx? 0 e before after evFrom evVerb evActor ew lp meldSec hch hfrom hpo hkarn
  cases hres : matchZoneChangeOne pre post board src srcCtrl grouping
      (.zoneChange (.hasType t) .any .battlefield none none none none)
      (.hasType t) .any .battlefield none none none none matchCtx? 0 e with
  | none =>
    simp only [hres, Option.isSome_none, Bool.false_eq_true, false_iff] at hhit
    exact ⟨fun h => Bool.noConfusion h, fun hm => absurd hm hhit⟩
  | some p =>
    simp only [hres, Option.isSome_some, true_iff] at hhit
    exact ⟨fun _ => hhit, fun _ => rfl⟩

/-- CR 205.2b / 603.10a: A permanent dying (`ZoneEvent.moved` from `.battlefield` to `.graveyard p`)
matches a dies trigger `.zoneChange (.hasType t) .battlefield .graveyard` iff the dying
permanent's pre-event look-back state had card type `t` (so a dying artifact creature triggers
BOTH `"Whenever an artifact is put into a graveyard from the battlefield"` and
`"Whenever a creature dies"`!). -/
theorem matchZoneChangeOne_dies_hasType_iff (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (t : CardType)
    (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (e : GameEvent)
    (before after : EventObject) (gyOwner : PlayerId) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition)
    (hch : e.change = .rules (.zone (.moved before after .battlefield (.graveyard gyOwner) evVerb evActor ew lp false)))
    (hpo : before.phasedOut = false) :
    let pat := TriggerPattern.zoneChange (.hasType t) .battlefield .graveyard none none none none
    (matchZoneChangeOne pre post board src srcCtrl grouping pat
      (.hasType t) .battlefield .graveyard none none none none matchCtx? eIdx e).isSome = true ↔
      t ∈ board.types (findTriggerEventObj pre before) := by
  dsimp only
  unfold matchZoneChangeOne
  rw [hch]
  have hlb : (TriggerPattern.zoneChange (.hasType t) .battlefield .graveyard none none none none).usesLookBack = true := by
    unfold TriggerPattern.usesLookBack ZoneEndpointSpec.isBattlefieldOnly ZoneEndpointSpec.isGraveyardOnly
      ZoneEndpointSpec.battlefield ZoneEndpointSpec.graveyard ZoneEndpointSpec.ofZone
    simp only [← Array.all_toList]
    decide
  have hz1 : zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? = true := by
    unfold zoneEndpointMatches ZoneEndpointSpec.battlefield ZoneEndpointSpec.ofZone
    simp only [Array.contains, ← Array.any_toList, List.any_cons, List.any_nil, Bool.or_false]
    rfl
  have hz2 : zoneEndpointMatches board src srcCtrl .graveyard (.graveyard gyOwner) matchCtx? = true := by
    unfold zoneEndpointMatches ZoneEndpointSpec.graveyard ZoneEndpointSpec.ofZone
    simp only [Array.contains, ← Array.any_toList, List.any_cons, List.any_nil, Bool.or_false]
    rfl
  have hbfNeAny : (ZoneEndpointSpec.battlefield != ZoneEndpointSpec.any) = true := rfl
  have hbfEq : (Zone.battlefield == Zone.battlefield) = true := rfl
  have hbfNe : (Zone.battlefield != Zone.battlefield) = false := rfl
  have hgyNeBf : (Zone.graveyard gyOwner != Zone.battlefield) = true := rfl
  have hgyEqBf : (Zone.graveyard gyOwner == Zone.battlefield) = false := rfl
  have htrig : board.evalTriggerPred src srcCtrl (findTriggerEventObj pre before) (.hasType t) none matchCtx? =
      board.hasType (findTriggerEventObj pre before) t :=
    evalTriggerPred_hasType board src srcCtrl _ t none matchCtx?
  simp only [hbfEq, hbfNe, hgyNeBf, hgyEqBf, Bool.false_and, Bool.and_false, Bool.not_false,
    Bool.and_true, hpo, hlb, hbfNeAny, Bool.true_or, hz1, hz2,
    Option.all_none, ↓reduceIte, htrig]
  cases ht : board.hasType (findTriggerEventObj pre before) t with
  | true =>
    simp only [↓reduceIte, Option.isSome_some, true_iff]
    exact (hasType_iff _ _ t).mp ht
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
    intro hm
    have htrue := (hasType_iff _ _ t).mpr hm
    rw [ht] at htrue; cases htrue

/-- CR 205.2b / 603.10a: Public `matchZoneAndResourcePattern` for a dies trigger
`"Whenever a <type> dies"` on a singleton battlefield→graveyard move matches (non-empty) iff
the dying permanent had card type `t` in pre-event LKI. -/
theorem matchZoneAndResourcePattern_dies_hasType_iff (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (t : CardType)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) (e : GameEvent)
    (before after : EventObject) (gyOwner : PlayerId) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition)
    (hch : e.change = .rules (.zone (.moved before after .battlefield (.graveyard gyOwner) evVerb evActor ew lp false)))
    (hpo : before.phasedOut = false) :
    let pat := TriggerPattern.zoneChange (.hasType t) .battlefield .graveyard none none none none
    (matchZoneAndResourcePattern pre post #[e] board src srcCtrl grouping pat limit matchCtx?).isEmpty = false ↔
      t ∈ board.types (findTriggerEventObj pre before) := by
  dsimp only
  rw [matchZoneAndResourcePattern_singleton_zoneChange_ct]
  have hhit := matchZoneChangeOne_dies_hasType_iff pre post board src srcCtrl grouping t
    matchCtx? 0 e before after gyOwner evVerb evActor ew lp hch hpo
  cases hres : matchZoneChangeOne pre post board src srcCtrl grouping
      (.zoneChange (.hasType t) .battlefield .graveyard none none none none)
      (.hasType t) .battlefield .graveyard none none none none matchCtx? 0 e with
  | none =>
    simp only [hres, Option.isSome_none, Bool.false_eq_true, false_iff] at hhit
    exact ⟨fun h => Bool.noConfusion h, fun hm => absurd hm hhit⟩
  | some p =>
    simp only [hres, Option.isSome_some, true_iff] at hhit
    exact ⟨fun _ => hhit, fun _ => rfl⟩

end Game

/-! ## Section 4: CR 205.2c — Tokens Have Card Types Even Though They Aren't Cards -/

namespace Game

/-- CR 205.2c / 111.6: A token (`o.printed.isToken = true`) is never a discardable card. -/
theorem isDiscardableCard_token_false (o : GameObject) (htok : o.printed.isToken = true) :
    isDiscardableCard o = false := by
  unfold isDiscardableCard; simp [htok]

end Game

namespace EvalExpr

/-- CR 205.2c / 111.6: Any live token has `EvalExpr.viewIsCard = false` in every zone. -/
theorem viewIsCard_live_token_false (st : Game) (o : GameObject) (htok : o.printed.isToken = true) :
    viewIsCard st (.live o) = false := by
  unfold viewIsCard; simp [htok]

/-- CR 205.2c / 111.6: Any live token has `EvalExpr.viewIsPermanentCard = false`. -/
theorem viewIsPermanentCard_live_token_false (st : Game) (o : GameObject)
    (htok : o.printed.isToken = true) :
    viewIsPermanentCard st (.live o) = false := by
  unfold viewIsPermanentCard; rw [viewIsCard_live_token_false st o htok]; rfl

/-- CR 205.2c / 111.6: Any LKI token snapshot (`eo.token = true`) has `EvalExpr.viewIsCard = false`. -/
theorem viewIsCard_lki_token_false (st : Game) (eo : EventObject) (htok : eo.token = true) :
    viewIsCard st (.lki eo) = false := by
  unfold viewIsCard; simp [htok]

/-- CR 205.2c / 111.6: `EvalExpr.evalObjectPredWith` on `.isKind .card` always returns `false`
for any token (under any `CharacteristicOps`, in any zone). -/
theorem evalObjectPredWith_live_token_isCard_false (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (htok : o.printed.isToken = true)
    (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.live o) (.isKind .card) hoist = false := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) (.live o) hoist (.isKind .card) = false
  unfold evalObjectPredLeaf
  exact viewIsCard_live_token_false (boardState g env) o htok

/-- CR 205.2c / 111.6: `EvalExpr.evalObjectPredWith` on `.isToken true` returns `true` for any token. -/
theorem evalObjectPredWith_live_token_isToken_true (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (htok : o.printed.isToken = true)
    (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.live o) (.isToken true) hoist = true := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) (.live o) hoist (.isToken true) = true
  unfold evalObjectPredLeaf viewIsToken
  simp [htok]

/-- CR 205.2c: A token with card type `t` satisfies `.hasType t` while failing `.isKind .card`
under `EvalExpr.evalObjectPredWith`. -/
theorem evalObjectPredWith_live_token_hasType_and_not_card (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (t : CardType)
    (htok : o.printed.isToken = true) (ht : t ∈ (boardState g env).types o)
    (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.live o) (.hasType t) hoist = true ∧
    evalObjectPredWith ops g env (.live o) (.isKind .card) hoist = false :=
  ⟨by rw [evalObjectPredWith_hasType_live ops g env o t hoist]; exact (Game.hasType_iff _ o t).mpr ht,
   evalObjectPredWith_live_token_isCard_false ops g env o htok hoist⟩

end EvalExpr

namespace Game

private theorem putObject_findObject?_of_fresh_ct (g : Game) (o : GameObject)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hnotObj : g.findObjectIdx? o.id = none) :
    (g.putObject o).findObject? o.id = some o := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hcntEq
  unfold putObject
  extract_lets g0
  have hg0 : g0 = g := by dsimp only [g0]; rw [hcntB]; rfl
  split
  · rename_i i hfind
    rw [hg0, hnotObj] at hfind
    cases hfind
  · let idx := g0.objects.size
    have hcnt0 : g0.stateIndex.objCount = g0.objects.size := by rw [hg0]; exact hcntEq
    let g1 : Game :=
      { g0 with
        objects := g0.objects.push o
        stateIndex := g0.stateIndex.recordInsert o idx hcnt0.symm }
    have hg1Cnt : (g1.stateIndex.objCount == g1.objects.size) = true := by
      simp [g1, StateIndex.recordInsert, idx]
    have hg1Find : g1.stateIndex.findObjIdx? o.id = some idx := by
      have ha := StateIndex.addZoneId_objFields (g0.stateIndex.setObjIdx o.id (some idx)) o.id o.zone
      change ({ (g0.stateIndex.setObjIdx o.id (some idx)).addZoneId o.id o.zone with objCount := idx + 1 }).findObjIdx? o.id = some idx
      unfold StateIndex.findObjIdx?
      rw [ha.2.1, ha.2.2]
      exact StateIndex.setObjIdx_findObjIdx?_self g0.stateIndex o.id (some idx)
    have hidEq : (o.id == o.id) = true := Nat.beq_refl o.id.raw
    change g1.findObject? o.id = some o
    unfold findObject? Game.findObjectIdx?
    simp only [hg1Cnt, ↓reduceIte, hg1Find]
    simp [g1, idx]

private theorem putObject_objects_of_fresh_ct (g : Game) (o : GameObject)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hnotObj : g.findObjectIdx? o.id = none) :
    (g.putObject o).objects = g.objects.push o := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hcntEq
  unfold putObject
  extract_lets g0
  have hg0 : g0 = g := by dsimp only [g0]; rw [hcntB]; rfl
  split
  · rename_i i hfind
    rw [hg0, hnotObj] at hfind
    cases hfind
  · change g0.objects.push o = g.objects.push o
    rw [hg0]

private theorem zone_eq_battlefield_of_kind_ct {z : Zone} (h : (z.kind == .battlefield) = true) :
    z = .battlefield := by
  cases z <;> first | rfl | cases h

private theorem zoneObjects_mem_objects_ct (g : Game) (zk : ZoneKind) (x : GameObject)
    (hx : x ∈ g.zoneObjects zk) : x ∈ g.objects ∧ (x.zone.kind == zk) = true := by
  unfold Game.zoneObjects at hx
  simp +zetaHave only [] at hx
  split at hx
  · cases hz : g.stateIndex.zoneIds? zk with
    | none =>
      rw [hz] at hx; dsimp only at hx
      exact Array.mem_filter.mp hx
    | some ids =>
      rw [hz] at hx; dsimp only at hx
      rw [Array.mem_filterMap] at hx
      rcases hx with ⟨id, _, hfm⟩
      cases hfo : g.findObject? id with
      | none => rw [hfo] at hfm; cases hfm
      | some o =>
        rw [hfo] at hfm; dsimp only at hfm
        split at hfm
        · rename_i hzk
          simp only [Option.some.injEq] at hfm
          subst hfm
          unfold Game.findObject? at hfo
          cases hidx : g.findObjectIdx? id with
          | none => rw [hidx] at hfo; cases hfo
          | some i => rw [hidx] at hfo; exact ⟨Array.mem_of_getElem? hfo, hzk⟩
        · cases hfm
  · exact Array.mem_filter.mp hx

private theorem battlefield_mem_objects_ct (g : Game) (x : GameObject)
    (hx : x ∈ g.battlefield) : x ∈ g.objects ∧ x.zone = .battlefield := by
  have h := zoneObjects_mem_objects_ct g .battlefield x (Array.mem_filter.mp hx).1
  exact ⟨h.1, zone_eq_battlefield_of_kind_ct h.2⟩

private theorem baseCard_clean_eq_printed_ct (g : Game) (o : GameObject)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hlki : o.isLkiSnapshot = false)
    (hfd : o.status.faceDown = false)
    (hnoRoom : o.zone ≠ .battlefield ∨ o.printed.isRoomCard = false) :
    g.baseCard o = o.printed := by
  unfold baseCard copiableValues unmaskedCopiableValues isFaceDownMasked isFaceDownExiled
  rcases hnoRoom with hz | hr
  · simp [hnoCopy, hlki, hfd, beq_false_of_ne hz]
  · simp [hnoCopy, hlki, hfd, hr]

private theorem nonBfPeerAddedNonCreatureTypes_empty_of_clean_ct (g : Game) (o : GameObject)
    (baseTypes : Array CardType)
    (hbfStat : ∀ src ∈ g.battlefield, (g.baseCard src).staticAbilities = #[]) :
    g.nonBfPeerAddedNonCreatureTypes o baseTypes = #[] := by
  unfold nonBfPeerAddedNonCreatureTypes
  split
  · rfl
  · rw [← Array.foldl_toList]
    have hL : ∀ src ∈ g.battlefield.toList, (g.baseCard src).staticAbilities = #[] :=
      fun src h => hbfStat src (Array.mem_toList_iff.mp h)
    generalize g.battlefield.toList = xs at hL ⊢
    simp +zetaHave only [← Array.foldl_toList]
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.foldl_cons, hL y List.mem_cons_self, List.foldl_nil, ite_self]
      exact ih (fun z hz => hL z (List.mem_cons_of_mem y hz))

private theorem layerSummary_singleton_permission_hasCopy_false_ct (g : Game)
    (eid : EffectId) (p? : Option PlayerId) (r : PlayPermissionSpec) (d : EffectDuration)
    (heff : g.activeEffects = #[(eid, .permission p? r d)]) :
    g.layerSummary.hasCopy = false := by
  unfold layerSummary
  rw [heff]
  have hne : (#[(eid, ContinuousEffectSpec.permission p? r d)]).isEmpty = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run, pure, bind, ← Array.forIn_toList,
    List.forIn_cons, List.forIn_nil]
  cases r <;> rfl

/-- CR 205.2c / 111.6: Under Layer-4 `evalObjPredL4With`, any token fails `.isKind .card`. -/
theorem evalObjPredL4With_token_isCard_false (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (htok : cand.printed.isToken = true) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.isKind .card) = false := by
  rw [evalObjPredL4With.eq_def]
  exact isDiscardableCard_token_false cand htok

/-- CR 205.2c: Under Layer-4 `evalObjPredL4With`, a token with `t ∈ candL4.1` satisfies
`.hasType t` while failing `.isKind .card`. -/
theorem evalObjPredL4With_token_hasType_and_not_card (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype) (t : CardType)
    (htok : cand.printed.isToken = true) (ht : t ∈ candL4.1) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.hasType t) = true ∧
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.isKind .card) = false :=
  ⟨evalObjPredL4With_multi_type_satisfies_each g partyOf src srcCtrl cand candL4 ht,
   evalObjPredL4With_token_isCard_false g partyOf src srcCtrl cand candL4 htok⟩

/-- CR 205.2c / 115.1: A targetable battlefield token with card type `t` IS a legal target for
`.object .battlefield (.hasType t)` and is NOT a legal target for
`.object .battlefield (.all #[.hasType t, .isKind .card])`. -/
theorem legalTargetsForDomainLeaf_battlefield_token_hasType_vs_card (g : Game) (caster : PlayerId)
    (tok : GameObject) (t : CardType) (sourceId selfStackId : Option ObjectId) (env : EvalEnv)
    (hboard : env.lookBackState? = none)
    (hbf : tok ∈ g.battlefield) (hon : tok.isOnBattlefield = true)
    (htok : tok.printed.isToken = true) (ht : t ∈ g.types tok)
    (hcan : g.canBeTargetedBy caster tok sourceId = true)
    (huniq : ∀ o ∈ g.battlefield, o.id = tok.id → o = tok) :
    Target.permanent tok.id ∈ g.legalTargetsForDomainLeaf caster
        (.object .battlefield (.hasType t)) sourceId selfStackId env ∧
    Target.permanent tok.id ∉ g.legalTargetsForDomainLeaf caster
        (.object .battlefield (.all #[.hasType t, .isKind .card])) sourceId selfStackId env := by
  refine ⟨(legalTargetsForDomainLeaf_battlefield_hasType_mem g caster t sourceId selfStackId env
            hboard tok.id).mpr ⟨tok, hbf, rfl, hon, ht, hcan⟩, ?_⟩
  intro hmem
  unfold legalTargetsForDomainLeaf at hmem
  have hfold : ∀ (xs : Array Target),
      Target.permanent tok.id ∈ xs.foldl pushUniqueTarget #[] ↔ Target.permanent tok.id ∈ xs := by
    intro xs; rw [mem_foldl_pushUniqueTarget_ct]; simp
  change Target.permanent tok.id ∈
    (g.legalPermanentTargets caster (fun o =>
      o.isOnBattlefield && true &&
        EvalExpr.evalObjectPred g env (.live o) (.all #[.hasType t, .isKind .card])) sourceId).foldl
      pushUniqueTarget #[] at hmem
  rw [hfold] at hmem
  unfold legalPermanentTargets at hmem
  simp only [Array.mem_map, Array.mem_filter, Bool.and_eq_true, Bool.and_true,
    Target.permanent.injEq] at hmem
  rcases hmem with ⟨o, ⟨hobf, ⟨_, hpred⟩, _⟩, hoid⟩
  have htokO : o.printed.isToken = true := (huniq o hobf hoid) ▸ htok
  unfold EvalExpr.evalObjectPred EvalExpr.evalObjectPredWith EvalExpr.defaultEvalFuel at hpred
  rw [EvalExpr.evalObjectPredFuel.eq_def] at hpred
  change (#[ObjectPred.hasType t, .isKind .card].all fun q =>
    EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) q {} 4095) = true at hpred
  rw [← Array.all_toList] at hpred
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hpred
  have hcard := hpred.2
  rw [EvalExpr.evalObjectPredFuel.eq_def] at hcard
  change EvalExpr.viewIsCard (EvalExpr.boardState g env) (.live o) = true at hcard
  rw [EvalExpr.viewIsCard_live_token_false _ o htokO] at hcard
  cases hcard

/-- CR 205.2c / 111.6 / 404.1: Tokens are excluded from `legalGraveyardCardTargets`. -/
theorem legalGraveyardCardTargets_token_not_mem (g : Game) (p : PlayerId) (pred : GameObject → Bool)
    (oid : ObjectId) (tok : GameObject)
    (htok : tok.printed.isToken = true)
    (hobjId : ∀ id o, g.findObject? id = some o → o.id = oid → o = tok) :
    Target.card oid ∉ g.legalGraveyardCardTargets p pred := by
  intro hmem
  unfold legalGraveyardCardTargets at hmem
  cases hpl : g.findPlayer? p with
  | none => simp [hpl] at hmem
  | some pl =>
    simp only [hpl, Option.map_some, Option.getD_some, Array.mem_filterMap] at hmem
    rcases hmem with ⟨id, _, hfm⟩
    cases hfo : g.findObject? id with
    | none => simp [hfo] at hfm
    | some o =>
      rw [hfo] at hfm; dsimp only at hfm
      split at hfm
      · rename_i hcond
        simp only [Option.some.injEq, Target.card.injEq] at hfm
        have htokO : o.printed.isToken = true := (hobjId id o hfo hfm) ▸ htok
        simp only [Bool.and_eq_true] at hcond
        rw [isDiscardableCard_token_false o htokO] at hcond
        cases hcond.1
      · cases hfm

/-- CR 205.2c / 111.10: Every CR 111.10 predefined token is a token (`isToken = true`) and carries
at least one permanent card type. -/
theorem predefinedTokenPrinted_has_permanent_cardType (p : PredefinedToken) :
    (predefinedTokenPrinted p).isToken = true ∧
    (predefinedTokenPrinted p).types.any CardType.isPermanentType = true := by
  cases p <;> exact ⟨rfl, by unfold predefinedTokenPrinted; rw [← Array.any_toList]; decide⟩

private theorem snapshot_fields_ct (g : Game) (o : GameObject) :
    (g.snapshot o).id = some o.id ∧
    (g.snapshot o).zone = o.zone ∧
    (g.snapshot o).owner = o.owner ∧
    (g.snapshot o).token = o.printed.isToken ∧
    (g.snapshot o).phasedOut = o.status.phasedOut ∧
    (g.snapshot o).faceDown = o.status.faceDown ∧
    (g.snapshot o).prepared = o.status.prepared ∧
    (g.snapshot o).toCardDef = o.printed ∧
    (g.snapshot o).copiable.isSome = true ∧
    (o.isCopy = true → (g.snapshot o).isCopy = true) ∧
    (g.snapshot o).attachedTo = o.attachedTo ∧
    (g.snapshot o).chosenCardType = o.status.chosenCardType := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro hcopy
  change snapshotIsCopy g o = true
  unfold snapshotIsCopy
  simp [hcopy]

private theorem putObject_activeEffects_batch_ct (g : Game) (o : GameObject) :
    (g.putObject o).activeEffects = g.activeEffects ∧
    (g.putObject o).currentBatch = g.currentBatch := by
  unfold putObject
  dsimp only
  split <;> split <;> exact ⟨rfl, rfl⟩

private theorem insertIntoZoneList_meta_ct (g : Game) (id : ObjectId) (dest : Zone)
    (libPos : Option LibraryPosition := none) :
    (g.insertIntoZoneList id dest libPos).activeEffects = g.activeEffects ∧
    (g.insertIntoZoneList id dest libPos).currentBatch = g.currentBatch ∧
    (∀ oid, (g.insertIntoZoneList id dest libPos).findObject? oid = g.findObject? oid) ∧
    (g.insertIntoZoneList id dest libPos).objects = g.objects := by
  have hmod : ∀ (p : PlayerId) (f : Player → Player),
      (g.modifyPlayer p f).activeEffects = g.activeEffects ∧
      (g.modifyPlayer p f).currentBatch = g.currentBatch ∧
      (∀ oid, (g.modifyPlayer p f).findObject? oid = g.findObject? oid) ∧
      (g.modifyPlayer p f).objects = g.objects := by
    intro p f
    unfold modifyPlayer
    split <;> exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
  unfold insertIntoZoneList
  cases dest with
  | library p => exact hmod p _
  | hand p => exact hmod p _
  | graveyard p => exact hmod p _
  | _ => exact ⟨rfl, rfl, fun _ => rfl, rfl⟩

private theorem applyZoneCreatedEvent_token_core_ct (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? (object.id.getD ⟨g.nextObjectId⟩) = none)
    (hz : object.zone = .battlefield) (htok : object.token = true) :
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    ∃ tok : GameObject,
      g'.findObject? newId = some tok ∧
      g'.objects = g.objects.push tok ∧
      tok.zone = .battlefield ∧
      tok.isLkiSnapshot = false ∧
      tok.printed = adjustTokenCardDef true object.toCardDef ∧
      tok.printed.isToken = true ∧
      tok.printed.types = object.toCardDef.types ∧
      tok.attachedTo = object.attachedTo ∧
      tok.status.phasedOut = object.phasedOut ∧
      tok.status.faceDown = object.faceDown ∧
      tok.status.bestowed = (object.attachedTo.isSome && object.bestowed) ∧
      tok.status.chosenCardType = (if !object.faceDown then object.chosenCardType else none) ∧
      isDiscardableCard tok = false ∧
      EvalExpr.viewIsCard g' (.live tok) = false ∧
      (object.faceDown = false → object.prepared = false → object.copiable.isSome = true →
        tok.status.prepared = false) := by
  intro g' newId
  have heffZ : object.zone.toOwnerZone object.owner = .battlefield := by rw [hz]; rfl
  have hprTok : (adjustTokenCardDef true object.toCardDef).isToken = true := by
    unfold adjustTokenCardDef
    cases h : object.toCardDef.isToken <;> simp [h]
  have hprTypes : (adjustTokenCardDef true object.toCardDef).types = object.toCardDef.types := by
    unfold adjustTokenCardDef
    cases object.toCardDef.isToken <;> simp
  have hput : ∀ (fresh : GameObject),
      fresh.id = newId →
      ({ g.putObject fresh with
        nextObjectId := max (g.putObject fresh).nextObjectId (newId.raw + 1)
        timestamp := max (g.putObject fresh).timestamp (g.timestamp + 1) } : Game).findObject? newId =
      some fresh := by
    intro fresh hid
    have h1 : (g.putObject fresh).findObject? fresh.id = some fresh :=
      putObject_findObject?_of_fresh_ct g fresh hcntEq (by rw [hid]; exact hfresh)
    rw [← hid]
    simpa [findObject?, findObjectIdx?] using h1
  dsimp only [g', newId]
  unfold applyZoneCreatedEvent
  simp only [heffZ, htok, beq_self_eq_true, ↓reduceIte]
  refine ⟨_, ((insertIntoZoneList_meta_ct _ _ .battlefield none).2.2.1 _).trans (hput _ rfl),
    ((insertIntoZoneList_meta_ct _ _ .battlefield none).2.2.2).trans
      (putObject_objects_of_fresh_ct g _ hcntEq hfresh),
    rfl, rfl, rfl, hprTok, hprTypes, rfl,
    by dsimp only; split <;> simp [Status.withCounterBag],
    by dsimp only; split <;> simp [Status.withCounterBag],
    by dsimp only; split <;> simp [Status.withCounterBag],
    by dsimp only; split <;> simp [Status.withCounterBag],
    isDiscardableCard_token_false _ hprTok,
    EvalExpr.viewIsCard_live_token_false _ _ hprTok, ?_⟩
  intro hfd hprep _
  dsimp only
  split <;> simp [hfd, hprep, Status.withCounterBag]

/-- CR 205.2c / 111.1: `Game.applyZoneCreatedEvent` for a battlefield token snapshot creates a
live object whose `printed.isToken = true` (hence `viewIsCard = false` and `isDiscardableCard = false`)
and whose `printed.types` equals `object.toCardDef.types`. -/
theorem applyZoneCreatedEvent_token_hasTypes_notCard (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? (object.id.getD ⟨g.nextObjectId⟩) = none)
    (hz : object.zone = .battlefield) (htok : object.token = true) :
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    ∃ tok : GameObject,
      g'.findObject? newId = some tok ∧
      tok.zone = .battlefield ∧
      tok.printed.isToken = true ∧
      tok.printed.types = object.toCardDef.types ∧
      isDiscardableCard tok = false ∧
      EvalExpr.viewIsCard g' (.live tok) = false := by
  rcases applyZoneCreatedEvent_token_core_ct g object controller evIdx? hcntEq hfresh hz htok with
    ⟨tok, h1, _, h2, _, _, h3, h4, _, _, _, _, _, h5, h6, _⟩
  exact ⟨tok, h1, h2, h3, h4, h5, h6⟩

private theorem pushEvent_objFields_ct (g : Game) (e : GameEvent) :
    (g.pushEvent e).objects = g.objects ∧
    (g.pushEvent e).activeEffects = g.activeEffects ∧
    (g.pushEvent e).currentBatch = g.currentBatch ∧
    (g.pushEvent e).stateIndex.objCount = g.stateIndex.objCount ∧
    (g.pushEvent e).stateIndex.objSlots = g.stateIndex.objSlots ∧
    (g.pushEvent e).stateIndex.objOverflow = g.stateIndex.objOverflow := by
  unfold pushEvent
  dsimp only
  split
  · have h := StateIndex.recordEvent_objFields g.stateIndex e g.events.size
    exact ⟨rfl, rfl, rfl, h.1, h.2.1, h.2.2⟩
  · have h := StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e)
    exact ⟨rfl, rfl, rfl, h.1, h.2.1, h.2.2⟩

private theorem findObject?_eq_of_same_objState_ct {g1 g2 : Game}
    (hobj : g1.objects = g2.objects)
    (hcnt : g1.stateIndex.objCount = g2.stateIndex.objCount)
    (hslots : g1.stateIndex.objSlots = g2.stateIndex.objSlots)
    (hov : g1.stateIndex.objOverflow = g2.stateIndex.objOverflow)
    (id : ObjectId) :
    g1.findObject? id = g2.findObject? id := by
  have hidx : g1.findObjectIdx? id = g2.findObjectIdx? id :=
    Game.findObjectIdx?_eq_of_sameObjIds (by rw [hobj]) (fun k hk => by simp [hobj]) hcnt hslots hov id
  unfold findObject?
  rw [hidx, hobj]

private theorem logMsg_preserves_meta_ct (g : Game) (msg : String) :
    (∀ id, (g.logMsg msg).findObject? id = g.findObject? id) ∧
    (g.logMsg msg).objects = g.objects ∧
    (g.logMsg msg).activeEffects = g.activeEffects := by
  unfold logMsg change applyEngineEvent
  dsimp only [GameEvent.change]
  have hp := pushEvent_objFields_ct g (GameEvent.engine g.turnNumber (.logMsg msg))
  have hch : ∀ (g1 : Game) (evIdx? : Option Nat),
      g1.applyChange (.engine (.logMsg msg)) evIdx? = { g1 with log := g1.log.push msg } :=
    fun _ _ => rfl
  rw [hch]
  exact ⟨fun id => findObject?_eq_of_same_objState_ct hp.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 id,
    hp.1, hp.2.1⟩

private theorem logMsg_preserves_findObject?_ct (g : Game) (msg : String) (id : ObjectId) :
    (g.logMsg msg).findObject? id = g.findObject? id :=
  (logMsg_preserves_meta_ct g msg).1 id

private theorem applyChange_stackObjectCopied_eq_ct (g : Game) (orig : ObjectId)
    (copy : EventObject) (ctrl : PlayerId) (evIdx? : Option Nat) :
    g.applyChange (.rules (.stackObject (.copied orig copy ctrl))) evIdx? =
      g.applyStackObjectEvent (.copied orig copy ctrl) evIdx? :=
  rfl

private theorem record_zoneCreated_openBatch_ct (g : Game) (bid : BatchId)
    (bCause : Option EventCause) (eo : EventObject) (ctrl : PlayerId) (cause : EventCause)
    (newId : ObjectId)
    (hbat : g.currentBatch = some (bid, bCause))
    (heff : g.activeEffects = #[])
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hid : eo.id = some newId)
    (hfresh : g.findObjectIdx? newId = none)
    (hph : (eo.zone != .battlefield || !eo.phasedOut) = true) :
    let g' := g.record (GameEvent.created g.turnNumber ctrl eo (cause := cause))
    ∃ (gPre : Game) (evIdx? : Option Nat),
      gPre.objects = g.objects ∧
      gPre.stateIndex.objCount = gPre.objects.size ∧
      gPre.findObjectIdx? newId = none ∧
      (∀ id, g'.findObject? id = (gPre.applyZoneCreatedEvent eo ctrl evIdx?).findObject? id) ∧
      g'.objects = (gPre.applyZoneCreatedEvent eo ctrl evIdx?).objects ∧
      g'.currentBatch.isSome = true ∧
      g'.activeEffects = #[] := by
  unfold record applyEvent GameEvent.created
  rw [hbat]
  unfold applySingleRulesEventInBatch
  rw [hbat]
  dsimp only [GameEvent.change]
  generalize g.resolveCauseInBatch ((Option.map (fun (x : BatchId × Option EventCause) => x.2) (some (bid, bCause))).join) cause = rc
  rcases rc with ⟨cause', bumpId?, nextBatchCause?⟩
  simp only [hid, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  let e' : GameEvent := .rules g.turnNumber (.zone (.created eo ctrl)) cause' (some bid)
  let gPre : Game :=
    { g.pushEvent e' with
      nextBatchId := max (g.pushEvent e').nextBatchId (bid.raw + 1)
      currentBatch := (g.pushEvent e').currentBatch.map (fun (b, _) => (b, nextBatchCause?)) }
  have hp := pushEvent_objFields_ct g e'
  have hpreObjs : gPre.objects = g.objects := hp.1
  have hpreCnt : gPre.stateIndex.objCount = gPre.objects.size := by
    change (g.pushEvent e').stateIndex.objCount = (g.pushEvent e').objects.size
    rw [hp.2.2.2.1, hp.1]; exact hcntEq
  have hpreFresh : gPre.findObjectIdx? newId = none := by
    have hidxEq := Game.findObjectIdx?_eq_of_sameObjIds (g1 := gPre) (g2 := g)
      (by exact congrArg Array.size hp.1) (fun k hk => by simp [gPre, hp.1])
      hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 newId
    rw [hidxEq]; exact hfresh
  have hpreEff : gPre.activeEffects = #[] := hp.2.1.trans heff
  have hpreBat : gPre.currentBatch = some (bid, nextBatchCause?) := by
    change (g.pushEvent e').currentBatch.map (fun (b, _) => (b, nextBatchCause?)) = _
    rw [hp.2.2.1, hbat]; rfl
  have happ : gPre.applyChange (.rules (.zone (.created eo ctrl))) (some g.events.size) =
      gPre.applyZoneCreatedEvent eo ctrl (some g.events.size) :=
    applyChange_zoneCreated_noEff gPre eo ctrl (some g.events.size) hpreEff hph
  have hzcEff : (gPre.applyZoneCreatedEvent eo ctrl (some g.events.size)).activeEffects = #[] := by
    unfold applyZoneCreatedEvent
    dsimp only
    rw [(insertIntoZoneList_meta_ct _ _ _ none).1]
    exact (putObject_activeEffects_batch_ct gPre _).1.trans hpreEff
  have hzcBat : (gPre.applyZoneCreatedEvent eo ctrl (some g.events.size)).currentBatch.isSome = true := by
    unfold applyZoneCreatedEvent
    dsimp only
    rw [(insertIntoZoneList_meta_ct _ _ _ none).2.1]
    change (gPre.putObject _).currentBatch.isSome = true
    rw [(putObject_activeEffects_batch_ct gPre _).2, hpreBat]
    rfl
  refine ⟨gPre, some g.events.size, hpreObjs, hpreCnt, hpreFresh, ?_, ?_, ?_, ?_⟩
  · intro id
    rw [happ]
    cases bumpId? <;> rfl
  · rw [happ]
    cases bumpId? <;> rfl
  · rw [happ]
    cases bumpId? <;> exact hzcBat
  · rw [happ]
    cases bumpId? <;> exact hzcEff

private theorem record_stackObjectCopied_openBatch_ct (g : Game) (bid : BatchId)
    (bCause : Option EventCause) (orig : ObjectId) (copy : EventObject) (ctrl : PlayerId)
    (cause : EventCause) (newId : ObjectId)
    (hbat : g.currentBatch = some (bid, bCause))
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hid : copy.id = some newId)
    (hfresh : g.findObjectIdx? newId = none) :
    let g' := g.record (GameEvent.stackObjectCopied g.turnNumber orig copy ctrl (cause := cause))
    ∃ (gPre : Game) (evIdx? : Option Nat),
      gPre.objects = g.objects ∧
      gPre.activeEffects = g.activeEffects ∧
      gPre.stateIndex.objCount = gPre.objects.size ∧
      gPre.findObjectIdx? newId = none ∧
      (∀ id, gPre.findObject? id = g.findObject? id) ∧
      (∀ id, g'.findObject? id = (gPre.applyStackObjectEvent (.copied orig copy ctrl) evIdx?).findObject? id) ∧
      g'.objects = (gPre.applyStackObjectEvent (.copied orig copy ctrl) evIdx?).objects ∧
      g'.activeEffects = (gPre.applyStackObjectEvent (.copied orig copy ctrl) evIdx?).activeEffects := by
  unfold record applyEvent GameEvent.stackObjectCopied
  rw [hbat]
  unfold applySingleRulesEventInBatch
  rw [hbat]
  dsimp only [GameEvent.change]
  generalize g.resolveCauseInBatch ((Option.map (fun (x : BatchId × Option EventCause) => x.2) (some (bid, bCause))).join) cause = rc
  rcases rc with ⟨cause', bumpId?, nextBatchCause?⟩
  simp only [hid, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  let e' : GameEvent := .rules g.turnNumber (.stackObject (.copied orig copy ctrl)) cause' (some bid)
  let gPre : Game :=
    { g.pushEvent e' with
      nextBatchId := max (g.pushEvent e').nextBatchId (bid.raw + 1)
      currentBatch := (g.pushEvent e').currentBatch.map (fun (b, _) => (b, nextBatchCause?)) }
  have hp := pushEvent_objFields_ct g e'
  have hpreCnt : gPre.stateIndex.objCount = gPre.objects.size := by
    change (g.pushEvent e').stateIndex.objCount = (g.pushEvent e').objects.size
    rw [hp.2.2.2.1, hp.1]; exact hcntEq
  have hpreFresh : gPre.findObjectIdx? newId = none := by
    have hidxEq := Game.findObjectIdx?_eq_of_sameObjIds (g1 := gPre) (g2 := g)
      (by exact congrArg Array.size hp.1) (fun k hk => by simp [gPre, hp.1])
      hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 newId
    rw [hidxEq]; exact hfresh
  have hpreFind : ∀ id, gPre.findObject? id = g.findObject? id :=
    findObject?_eq_of_same_objState_ct hp.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
  have happ := applyChange_stackObjectCopied_eq_ct gPre orig copy ctrl (some g.events.size)
  refine ⟨gPre, some g.events.size, hp.1, hp.2.1, hpreCnt, hpreFresh, hpreFind, ?_, ?_, ?_⟩
  · intro id; rw [happ]; cases bumpId? <;> rfl
  · rw [happ]; cases bumpId? <;> rfl
  · rw [happ]; cases bumpId? <;> rfl

private theorem createOneTokenCommit_clean_core_ct (g : Game) (controller : PlayerId)
    (printed : CardDef) (newId : ObjectId) (obj : GameObject)
    (bid : BatchId) (bCause : Option EventCause)
    (hbat : g.currentBatch = some (bid, bCause))
    (heff : g.activeEffects = #[])
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? newId = none)
    (hid : obj.id = newId)
    (hz : obj.zone = .battlefield)
    (htok : obj.printed.isToken = true)
    (hnoPo : obj.status.phasedOut = false)
    (hnoAtk : obj.status.attackingTarget = none)
    (hnoPrep : obj.status.prepared = false)
    (hnoFd : obj.status.faceDown = false) :
    let res := createOneTokenCommit g controller printed newId { candidate := obj } false
    ∃ tok : GameObject,
      res.1.findObject? newId = some tok ∧
      res.2 = tok ∧
      res.1.objects = g.objects.push tok ∧
      res.1.activeEffects = #[] ∧
      tok.zone = .battlefield ∧
      tok.isLkiSnapshot = false ∧
      tok.printed = obj.printed ∧
      tok.printed.isToken = true ∧
      tok.printed.types = obj.printed.types ∧
      tok.attachedTo = obj.attachedTo ∧
      tok.status.phasedOut = false ∧
      tok.status.faceDown = false ∧
      tok.status.bestowed = (obj.attachedTo.isSome && obj.status.bestowed) ∧
      tok.status.chosenCardType = obj.status.chosenCardType ∧
      isDiscardableCard tok = false ∧
      EvalExpr.viewIsCard res.1 (.live tok) = false := by
  dsimp only
  unfold createOneTokenCommit
  simp only [Bool.false_eq_true, ↓reduceIte, createOneTokenProbeAndSnap_clean g controller newId obj hnoAtk,
    createTokenEtbPersistentEffects, recordEnteredAttackingIfNeeded, Array.isEmpty_empty,
    Bool.false_and, Nat.not_lt_zero]
  let eo := g.snapshot obj
  have hsf := snapshot_fields_ct g obj
  have heoId : eo.id = some newId := by rw [hsf.1, hid]
  have heoZ : eo.zone = .battlefield := by rw [hsf.2.1, hz]
  have heoTok : eo.token = true := by rw [hsf.2.2.2.1, htok]
  have heoPo : eo.phasedOut = false := by rw [hsf.2.2.2.2.1, hnoPo]
  have heoFd : eo.faceDown = false := by rw [hsf.2.2.2.2.2.1, hnoFd]
  have heoPrep : eo.prepared = false := by rw [hsf.2.2.2.2.2.2.1, hnoPrep]
  have heoToCard : eo.toCardDef = obj.printed := hsf.2.2.2.2.2.2.2.1
  have heoCop : eo.copiable.isSome = true := hsf.2.2.2.2.2.2.2.2.1
  have heoAtt : eo.attachedTo = obj.attachedTo := hsf.2.2.2.2.2.2.2.2.2.2.1
  have heoChCt : eo.chosenCardType = obj.status.chosenCardType := hsf.2.2.2.2.2.2.2.2.2.2.2
  have heoBest : eo.bestowed = obj.status.bestowed := rfl
  rcases record_zoneCreated_openBatch_ct g bid bCause eo controller
      (g.resolveOptionalCause none (fallbackCtrl := some controller)) newId
      hbat heff hcntEq heoId hfresh (by simp [heoPo]) with
    ⟨gPre, evIdx?, hpreObjs, hpreCnt, hpreFresh, hrecFind, hrecObjs, _, hrecEff⟩
  have hzc := applyZoneCreatedEvent_token_core_ct gPre eo controller evIdx? hpreCnt
    (by simp [heoId, hpreFresh]) heoZ heoTok
  simp only [heoId, Option.getD_some, heoToCard] at hzc
  rcases hzc with ⟨tok, htokFind, htokObjs, htokZ, htokLki, htokPr, htokIs, htokTypes,
    htokAtt, htokPo, htokFd, htokBest, htokCh, htokDisc, _, htokPrepFn⟩
  have htokPrepFalse : tok.status.prepared = false := htokPrepFn heoFd heoPrep heoCop
  have hadj : adjustTokenCardDef true obj.printed = obj.printed := by
    unfold adjustTokenCardDef; simp [htok]
  let gRec := g.record (GameEvent.created g.turnNumber controller eo
    (cause := g.resolveOptionalCause none (fallbackCtrl := some controller)))
  have hrecTok : gRec.findObject? newId = some tok := (hrecFind newId).trans htokFind
  have hrecObjsEq : gRec.objects = g.objects.push tok := hrecObjs.trans (htokObjs.trans (by rw [hpreObjs]))
  have hstep : ∀ (msg : String),
      let gLog := gRec.logMsg msg
      let gFin := match gLog.findObject? newId with
        | some curObj => if curObj.isOnBattlefield then gLog.ensurePreparedCopy curObj else gLog
        | none => gLog
      let retObj := (gFin.findObject? newId).orElse (fun _ => gFin.followMovedToZone? newId (fun _ => true))
        |>.getD (noTokenCreated controller printed)
      ∃ tok' : GameObject,
        gFin.findObject? newId = some tok' ∧
        retObj = tok' ∧
        gFin.objects = g.objects.push tok' ∧
        gFin.activeEffects = #[] ∧
        tok'.zone = .battlefield ∧
        tok'.isLkiSnapshot = false ∧
        tok'.printed = obj.printed ∧
        tok'.printed.isToken = true ∧
        tok'.printed.types = obj.printed.types ∧
        tok'.attachedTo = obj.attachedTo ∧
        tok'.status.phasedOut = false ∧
        tok'.status.faceDown = false ∧
        tok'.status.bestowed = (obj.attachedTo.isSome && obj.status.bestowed) ∧
        tok'.status.chosenCardType = obj.status.chosenCardType ∧
        isDiscardableCard tok' = false ∧
        EvalExpr.viewIsCard gFin (.live tok') = false := by
    intro msg
    dsimp only
    have hlm := logMsg_preserves_meta_ct gRec msg
    have hgLogFind : (gRec.logMsg msg).findObject? newId = some tok :=
      (hlm.1 newId).trans hrecTok
    rw [hgLogFind]
    dsimp only
    have hens : (if tok.isOnBattlefield then (gRec.logMsg msg).ensurePreparedCopy tok else gRec.logMsg msg) =
        gRec.logMsg msg := by
      split
      · unfold ensurePreparedCopy; simp [htokPrepFalse]
      · rfl
    rw [hens, hgLogFind]
    refine ⟨tok, rfl, rfl, hlm.2.1.trans hrecObjsEq, hlm.2.2.trans hrecEff,
      htokZ, htokLki, htokPr.trans hadj, htokIs, htokTypes,
      htokAtt.trans heoAtt, htokPo.trans heoPo, htokFd.trans heoFd,
      by rw [htokBest, heoAtt, heoBest],
      by rw [htokCh, heoFd]; exact heoChCt,
      htokDisc, EvalExpr.viewIsCard_live_token_false (gRec.logMsg msg) tok htokIs⟩
  exact hstep _

/-- CR 205.2c / 111.1: End-to-end `Game.createOneTokenCommit` on a clean open-batch state
creates a live battlefield token `tok` (`tok.printed.isToken = true`, `isDiscardableCard tok = false`,
`EvalExpr.viewIsCard g' (.live tok) = false`) carrying the token's card types `obj.printed.types`. -/
theorem createOneTokenCommit_clean_hasTypes_notCard (g : Game) (controller : PlayerId)
    (printed : CardDef) (newId : ObjectId) (obj : GameObject)
    (bid : BatchId) (bCause : Option EventCause)
    (hbat : g.currentBatch = some (bid, bCause))
    (heff : g.activeEffects = #[])
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? newId = none)
    (hid : obj.id = newId)
    (hz : obj.zone = .battlefield)
    (htok : obj.printed.isToken = true)
    (hnoPo : obj.status.phasedOut = false)
    (hnoAtk : obj.status.attackingTarget = none)
    (hnoPrep : obj.status.prepared = false)
    (hnoFd : obj.status.faceDown = false) :
    let res := createOneTokenCommit g controller printed newId { candidate := obj } false
    ∃ tok : GameObject,
      res.1.findObject? newId = some tok ∧
      res.2 = tok ∧
      tok.zone = .battlefield ∧
      tok.printed.isToken = true ∧
      tok.printed.types = obj.printed.types ∧
      isDiscardableCard tok = false ∧
      EvalExpr.viewIsCard res.1 (.live tok) = false := by
  rcases createOneTokenCommit_clean_core_ct g controller printed newId obj bid bCause
      hbat heff hcntEq hfresh hid hz htok hnoPo hnoAtk hnoPrep hnoFd with
    ⟨tok, h1, h2, _, _, h3, _, _, h4, h5, _, _, _, _, _, h6, h7⟩
  exact ⟨tok, h1, h2, h3, h4, h5, h6, h7⟩

/-- CR 205.2c / 111.1 / 613.1d: End-to-end `Game.createOneTokenCommit` on a clean open-batch
board creates a live battlefield token whose runtime `Game.types` equals `obj.printed.types` and
which satisfies `EvalExpr.evalObjectPred ... (.hasType t) = true` for every `t ∈ obj.printed.types`
while failing `.isKind .card`! -/
theorem createOneTokenCommit_clean_live_types_notCard (g : Game) (controller : PlayerId)
    (printed : CardDef) (newId : ObjectId) (obj : GameObject)
    (bid : BatchId) (bCause : Option EventCause) (env : EvalEnv)
    (hboard : env.lookBackState? = none)
    (hbat : g.currentBatch = some (bid, bCause))
    (heff : g.activeEffects = #[])
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? newId = none)
    (hid : obj.id = newId)
    (hz : obj.zone = .battlefield)
    (htok : obj.printed.isToken = true)
    (hnoPo : obj.status.phasedOut = false)
    (hnoAtk : obj.status.attackingTarget = none)
    (hnoPrep : obj.status.prepared = false)
    (hnoFd : obj.status.faceDown = false)
    (hnoAtt : obj.attachedTo = none)
    (hnoRoom : obj.printed.isRoomCard = false)
    (hnoProt : obj.printed.hasProtectionFromChosenCardType = false)
    (hnoChosen : obj.status.chosenCardType = none)
    (hnoOwnStat : obj.printed.staticAbilities = #[])
    (hnoOwnLm : obj.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hobjsClean : ∀ src ∈ g.objects,
      src.status.faceDown = false ∧ src.printed.isRoomCard = false ∧
      src.printed.staticAbilities = #[] ∧
      src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false) :
    let res := createOneTokenCommit g controller printed newId { candidate := obj } false
    ∃ tok : GameObject,
      res.1.findObject? newId = some tok ∧
      res.2 = tok ∧
      tok.zone = .battlefield ∧
      tok.printed.isToken = true ∧
      res.1.types tok = obj.printed.types ∧
      isDiscardableCard tok = false ∧
      EvalExpr.viewIsCard res.1 (.live tok) = false ∧
      EvalExpr.evalObjectPred res.1 env (.live tok) (.isKind .card) = false ∧
      (∀ t ∈ obj.printed.types,
        EvalExpr.evalObjectPred res.1 env (.live tok) (.hasType t) = true) := by
  dsimp only
  have hcore := createOneTokenCommit_clean_core_ct g controller printed newId obj bid bCause
      hbat heff hcntEq hfresh hid hz htok hnoPo hnoAtk hnoPrep hnoFd
  generalize createOneTokenCommit g controller printed newId { candidate := obj } false = res at hcore ⊢
  rcases hcore with
    ⟨tok, hfind, hret, hobjs, heff', htz, htlki, htpr, htis, htty, htatt, htpo, htfd, htbest,
      htch, htdisc, htvc⟩
  have honBf : tok.isOnBattlefield = true := by
    unfold GameObject.isOnBattlefield; simp [htz, htpo]
  have hnoBestow : isBestowAura tok = false := by
    unfold isBestowAura; rw [htbest, hnoAtt]; simp
  have hnoReconf : res.1.isReconfiguredAttached tok false = false := by
    unfold isReconfiguredAttached; simp [htatt, hnoAtt]
  have hbfStat : ∀ src ∈ res.1.battlefield,
      (res.1.fastBaseCard false src).staticAbilities = #[] ∧
      (res.1.fastBaseCard false src).hasSimpleKeyword (.mechanic .livingMetal) = false := by
    intro src hsrc
    have hm := (battlefield_mem_objects_ct res.1 src hsrc).1
    rw [hobjs, Array.mem_push] at hm
    rcases hm with hold | hEq
    · rcases hobjsClean src hold with ⟨hsfd, hsr, hss, hslm⟩
      have hfb : res.1.fastBaseCard false src = src.printed := by
        unfold fastBaseCard; simp [hsfd, hsr]
      rw [hfb]; exact ⟨hss, hslm⟩
    · rw [hEq]
      have hfb : res.1.fastBaseCard false tok = obj.printed := by
        unfold fastBaseCard; simp [htfd, htpr, hnoRoom]
      rw [hfb]; exact ⟨hnoOwnStat, hnoOwnLm⟩
  have hcmdStat : ∀ src ∈ res.1.zoneObjects .command,
      src.printed.staticAbilities = #[] := by
    intro src hsrc
    have hm := (zoneObjects_mem_objects_ct res.1 .command src hsrc).1
    rw [hobjs, Array.mem_push] at hm
    rcases hm with hold | hEq
    · exact (hobjsClean src hold).2.2.1
    · rw [hEq, htpr]; exact hnoOwnStat
  have hliveTypes : res.1.types tok = obj.printed.types :=
    (types_clean_battlefield_eq res.1 tok htlki honBf hnoBestow hnoReconf heff' hbfStat hcmdStat
      htfd (by rw [htpr]; exact hnoRoom) (by rw [htpr]; exact hnoProt)
      (by rw [htch]; exact hnoChosen) (by rw [htpr]; exact hnoOwnStat)
      (by rw [htpr]; exact hnoOwnLm)).trans htty
  refine ⟨tok, hfind, hret, htz, htis, hliveTypes, htdisc, htvc,
    EvalExpr.evalObjectPredWith_live_token_isCard_false EvalExpr.fullOps res.1 env tok htis {},
    fun t ht => ?_⟩
  unfold EvalExpr.evalObjectPred
  rw [EvalExpr.evalObjectPredWith_hasType_live EvalExpr.fullOps res.1 env tok t {}]
  have hbs : EvalExpr.boardState res.1 env = res.1 := by
    unfold EvalExpr.boardState; rw [hboard]; rfl
  rw [hbs]
  exact (hasType_iff res.1 tok t).mpr (hliveTypes ▸ ht)

end Game

/-! ## Section 5: CR 205.2c — Copies of Spells Have Card Types Even Though They Aren't Cards -/

namespace Game

/-- CR 205.2c / 707.10a: A non-card copy (`o.isCopy = true`) is never a discardable card. -/
theorem isDiscardableCard_copy_false (o : GameObject) (hcopy : o.isCopy = true) :
    isDiscardableCard o = false := by
  unfold isDiscardableCard; simp [hcopy]

end Game

namespace EvalExpr

/-- CR 205.2c / 707.10a / 707.12: Any live copy of a spell or card (`o.isCopy = true`) has
`EvalExpr.viewIsCard = false` in every zone. -/
theorem viewIsCard_live_copy_false (st : Game) (o : GameObject) (hcopy : o.isCopy = true) :
    viewIsCard st (.live o) = false := by
  unfold viewIsCard; simp [hcopy]

/-- CR 205.2c: Any live copy of a spell or card has `EvalExpr.viewIsPermanentCard = false`. -/
theorem viewIsPermanentCard_live_copy_false (st : Game) (o : GameObject)
    (hcopy : o.isCopy = true) :
    viewIsPermanentCard st (.live o) = false := by
  unfold viewIsPermanentCard; rw [viewIsCard_live_copy_false st o hcopy]; rfl

/-- CR 205.2c / 707.10a: Any LKI snapshot of a copy of a spell (`eo.zone = .stack`, `eo.isCopy = true`)
has `EvalExpr.viewIsCard = false`. -/
theorem viewIsCard_lki_stackCopy_false (st : Game) (eo : EventObject)
    (hz : eo.zone = .stack) (hcopy : eo.isCopy = true) :
    viewIsCard st (.lki eo) = false := by
  unfold viewIsCard; simp [hz, hcopy]

/-- CR 205.2c: `EvalExpr.evalObjectPredWith` on `.isKind .card` always returns `false` for any
copy of a spell or copy of a card (`o.isCopy = true`). -/
theorem evalObjectPredWith_live_copy_isCard_false (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hcopy : o.isCopy = true)
    (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.live o) (.isKind .card) hoist = false := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) (.live o) hoist (.isKind .card) = false
  unfold evalObjectPredLeaf
  exact viewIsCard_live_copy_false (boardState g env) o hcopy

/-- CR 205.2c / 112.1 / 707.10: A non-ability copy of a spell on `.stack` with non-empty card
types IS a spell (`viewIsSpell = true`) even though it is NOT a card (`viewIsCard = false`). -/
theorem viewIsSpell_live_stackCopy_true (st : Game) (o : GameObject)
    (hz : o.zone = .stack) (hcopy : o.isCopy = true)
    (hnoAb : o.abilityEffect = none) (hnoTrig : o.triggeredAbility = none)
    (hnoRefl : o.isReflexive = false)
    (hnoDel : st.stack.any (fun e => e.objectId == o.id && e.delayedTrigger.isSome) = false)
    (htypes : (st.types o).isEmpty = false) :
    viewIsSpell st (.live o) = true ∧ viewIsCard st (.live o) = false := by
  refine ⟨?_, viewIsCard_live_copy_false st o hcopy⟩
  unfold viewIsSpell viewIsStackAbility
  simp [hz, hnoAb, hnoTrig, hnoRefl, hnoDel, htypes]

/-- CR 205.2c / 707.10: A copy of a spell with card type `t` satisfies `.hasType t` while
failing `.isKind .card` under `EvalExpr.evalObjectPredWith`. -/
theorem evalObjectPredWith_live_stackCopy_hasType_and_not_card (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (t : CardType)
    (hcopy : o.isCopy = true) (ht : t ∈ (boardState g env).types o)
    (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.live o) (.hasType t) hoist = true ∧
    evalObjectPredWith ops g env (.live o) (.isKind .card) hoist = false :=
  ⟨by rw [evalObjectPredWith_hasType_live ops g env o t hoist]; exact (Game.hasType_iff _ o t).mpr ht,
   evalObjectPredWith_live_copy_isCard_false ops g env o hcopy hoist⟩

end EvalExpr

namespace Game

/-- CR 205.2c: Under Layer-4 `evalObjPredL4With`, any copy (`cand.isCopy = true`) fails `.isKind .card`. -/
theorem evalObjPredL4With_copy_isCard_false (g : Game) (partyOf : PlayerId → Nat)
    (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (hcopy : cand.isCopy = true) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.isKind .card) = false := by
  rw [evalObjPredL4With.eq_def]
  exact isDiscardableCard_copy_false cand hcopy

/-- CR 205.2c / 115.1 / 707.10: A stack spell copy carrying card type `t` IS a legal target for
`.object .stack (.hasType t)` and is NOT a legal target for
`.object .stack (.all #[.hasType t, .isKind .card])`. -/
theorem legalTargetsForDomainLeaf_stack_spellCopy_hasType_vs_card (g : Game) (caster : PlayerId)
    (e : StackEntry) (copyObj : GameObject) (t : CardType)
    (sourceId selfStackId : Option ObjectId) (env : EvalEnv)
    (hboard : env.lookBackState? = none)
    (he : e ∈ g.stack) (hfind : g.findObject? e.objectId = some copyObj)
    (hz : copyObj.zone = .stack) (hne : some copyObj.id ≠ selfStackId)
    (hcopy : copyObj.isCopy = true) (ht : t ∈ g.types copyObj)
    (huniq : ∀ e' ∈ g.stack, ∀ o', g.findObject? e'.objectId = some o' → o'.id = copyObj.id → o' = copyObj) :
    Target.card copyObj.id ∈ g.legalTargetsForDomainLeaf caster
        (.object .stack (.hasType t)) sourceId selfStackId env ∧
    Target.card copyObj.id ∉ g.legalTargetsForDomainLeaf caster
        (.object .stack (.all #[.hasType t, .isKind .card])) sourceId selfStackId env := by
  refine ⟨(legalTargetsForDomainLeaf_stack_hasType_mem g caster t sourceId selfStackId env
            hboard copyObj.id).mpr ⟨e, he, copyObj, hfind, rfl, hz, hne, ht⟩, ?_⟩
  intro hmem
  unfold legalTargetsForDomainLeaf at hmem
  have hfold : ∀ (xs : Array Target),
      Target.card copyObj.id ∈ xs.foldl pushUniqueTarget #[] ↔ Target.card copyObj.id ∈ xs := by
    intro xs; rw [mem_foldl_pushUniqueTarget_ct]; simp
  change Target.card copyObj.id ∈
    (g.stack.filterMap fun e' =>
      match g.findObject? e'.objectId with
      | some o =>
        if o.zone == .stack && some o.id != selfStackId && true &&
            EvalExpr.evalObjectPred g env (.live o) (.all #[.hasType t, .isKind .card]) then
          some (Target.card o.id)
        else none
      | none => none).foldl pushUniqueTarget #[] at hmem
  rw [hfold, Array.mem_filterMap] at hmem
  rcases hmem with ⟨e', he', hfm⟩
  cases hfo : g.findObject? e'.objectId with
  | none => simp [hfo] at hfm
  | some o =>
    rw [hfo] at hfm; dsimp only at hfm
    split at hfm
    · rename_i hcond
      simp only [Option.some.injEq, Target.card.injEq] at hfm
      have hcopyO : o.isCopy = true := (huniq e' he' o hfo hfm) ▸ hcopy
      simp only [Bool.and_eq_true, Bool.and_true] at hcond
      have hpred := hcond.2
      unfold EvalExpr.evalObjectPred EvalExpr.evalObjectPredWith EvalExpr.defaultEvalFuel at hpred
      rw [EvalExpr.evalObjectPredFuel.eq_def] at hpred
      change (#[ObjectPred.hasType t, .isKind .card].all fun q =>
        EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) q {} 4095) = true at hpred
      rw [← Array.all_toList] at hpred
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hpred
      have hcard := hpred.2
      rw [EvalExpr.evalObjectPredFuel.eq_def] at hcard
      change EvalExpr.viewIsCard (EvalExpr.boardState g env) (.live o) = true at hcard
      rw [EvalExpr.viewIsCard_live_copy_false _ o hcopyO] at hcard
      cases hcard
    · cases hfm

private theorem applyStackObjectEvent_copied_core_ct (g : Game) (original : ObjectId)
    (copy : EventObject) (controller : PlayerId) (evIdx? : Option Nat) (copiableCard : CardDef)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? (copy.id.getD ⟨g.nextObjectId⟩) = none)
    (hfd : copy.faceDown = false)
    (hnoOrigFd : ((g.findObject? original).filter (·.zone == .stack)).any (·.status.faceDown) = false)
    (hcop : copy.copiable = some copiableCard) :
    let g' := g.applyStackObjectEvent (.copied original copy controller) evIdx?
    let newId : ObjectId := copy.id.getD ⟨g.nextObjectId⟩
    ∃ fresh : GameObject,
      g'.findObject? newId = some fresh ∧
      g'.objects = g.objects.push fresh ∧
      g'.activeEffects = g.activeEffects ∧
      fresh.zone = .stack ∧
      fresh.isLkiSnapshot = false ∧
      fresh.status.faceDown = false ∧
      fresh.status.bestowed = false ∧
      fresh.isCopy = true ∧
      fresh.printed = copiableCard ∧
      fresh.printed.types = copiableCard.types ∧
      isDiscardableCard fresh = false ∧
      EvalExpr.viewIsCard g' (.live fresh) = false := by
  intro g' newId
  have hput : ∀ (fresh : GameObject) (stk : Array StackEntry),
      fresh.id = newId →
      ({ g.putObject fresh with
        stack := stk
        nextObjectId := max (g.putObject fresh).nextObjectId (newId.raw + 1)
        timestamp := max (g.putObject fresh).timestamp (g.timestamp + 1) } : Game).findObject? newId =
      some fresh := by
    intro fresh stk hid
    have h1 := putObject_findObject?_of_fresh_ct g fresh hcntEq (by rw [hid]; exact hfresh)
    rw [← hid]
    simpa [findObject?, findObjectIdx?] using h1
  have hputObj : ∀ (fresh : GameObject),
      fresh.id = newId → (g.putObject fresh).objects = g.objects.push fresh := by
    intro fresh hid
    exact putObject_objects_of_fresh_ct g fresh hcntEq (by rw [hid]; exact hfresh)
  have hstatusFd : ∀ (cond : Prop) [Decidable cond] (tr : Bool) (cb : Array (CounterKind × Nat)),
      (if cond then ({ faceDown := false, faceDownWard := false, transformed := tr, counters := cb } : Status)
        else { faceDown := false, faceDownWard := false, transformed := tr }).faceDown = false :=
    fun _ _ _ _ => by split <;> rfl
  have hstatusBest : ∀ (cond : Prop) [Decidable cond] (tr : Bool) (cb : Array (CounterKind × Nat)),
      (if cond then ({ faceDown := false, faceDownWard := false, transformed := tr, counters := cb } : Status)
        else { faceDown := false, faceDownWard := false, transformed := tr }).bestowed = false :=
    fun _ _ _ _ => by split <;> rfl
  dsimp only [g', newId]
  unfold applyStackObjectEvent
  simp only [hfd, hnoOrigFd, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hcop, Option.orElse_some]
  refine ⟨_, hput _ _ (by split <;> rfl),
    hputObj _ (by split <;> rfl),
    (putObject_activeEffects_batch_ct g _).1,
    by split <;> rfl, by split <;> rfl,
    by split <;> exact hstatusFd _ _ _,
    by split <;> exact hstatusBest _ _ _,
    by split <;> rfl, by split <;> rfl, by split <;> rfl, ?_, ?_⟩
  · exact isDiscardableCard_copy_false _ (by split <;> rfl)
  · exact EvalExpr.viewIsCard_live_copy_false _ _ (by split <;> rfl)

/-- CR 205.2c / 707.10: `Game.applyStackObjectEvent` for `.copied original copy controller`
creates a live stack object `fresh` with `fresh.zone = .stack`, `fresh.isCopy = true` (hence
`viewIsCard = false` and `isDiscardableCard = false`), and `fresh.printed` equal to `copiableCard`
when face-up with `copy.copiable = some copiableCard`! -/
theorem applyStackObjectEvent_copied_hasTypes_notCard (g : Game) (original : ObjectId)
    (copy : EventObject) (controller : PlayerId) (evIdx? : Option Nat) (copiableCard : CardDef)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? (copy.id.getD ⟨g.nextObjectId⟩) = none)
    (hfd : copy.faceDown = false)
    (hnoOrigFd : ((g.findObject? original).filter (·.zone == .stack)).any (·.status.faceDown) = false)
    (hcop : copy.copiable = some copiableCard) :
    let g' := g.applyStackObjectEvent (.copied original copy controller) evIdx?
    let newId : ObjectId := copy.id.getD ⟨g.nextObjectId⟩
    ∃ fresh : GameObject,
      g'.findObject? newId = some fresh ∧
      fresh.zone = .stack ∧
      fresh.isCopy = true ∧
      fresh.printed = copiableCard ∧
      fresh.printed.types = copiableCard.types ∧
      isDiscardableCard fresh = false ∧
      EvalExpr.viewIsCard g' (.live fresh) = false := by
  rcases applyStackObjectEvent_copied_core_ct g original copy controller evIdx? copiableCard
      hcntEq hfresh hfd hnoOrigFd hcop with
    ⟨fresh, h1, _, _, h2, _, _, _, h3, h4, h5, h6, h7⟩
  exact ⟨fresh, h1, h2, h3, h4, h5, h6, h7⟩

private theorem copyStackSpellWithId_clean_core_ct (g : Game) (src : GameObject)
    (controller : PlayerId) (cause : Option EventCause := none)
    (nonlegendary : Bool := false) (addTypes : Array CardType := #[])
    (bid : BatchId) (bCause : Option EventCause)
    (hbat : g.currentBatch = some (bid, bCause))
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hlive : g.stillInGame controller = true)
    (hcop : g.spellCantBeCopied src = false)
    (hfd : src.status.faceDown = false)
    (hnoOrigFd : ((g.findObject? src.id).filter (·.zone == .stack)).any (·.status.faceDown) = false)
    (hfresh : g.findObjectIdx? ⟨g.nextObjectId⟩ = none) :
    let res := g.copyStackSpellWithId src controller cause nonlegendary none addTypes
    res.2 = some ⟨g.nextObjectId⟩ ∧
    ∃ fresh : GameObject,
      res.1.findObject? ⟨g.nextObjectId⟩ = some fresh ∧
      res.1.objects = g.objects.push fresh ∧
      res.1.activeEffects = g.activeEffects ∧
      fresh.zone = .stack ∧
      fresh.isLkiSnapshot = false ∧
      fresh.status.faceDown = false ∧
      fresh.status.bestowed = false ∧
      fresh.isCopy = true ∧
      fresh.printed.staticAbilities = (g.copiableValues src).staticAbilities ∧
      (∀ t ∈ (g.copiableValues src).types, t ∈ fresh.printed.types) ∧
      (∀ t ∈ addTypes, t ∈ fresh.printed.types) ∧
      isDiscardableCard fresh = false ∧
      EvalExpr.viewIsCard res.1 (.live fresh) = false := by
  dsimp only
  unfold copyStackSpellWithId
  simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcop, hfd]
  refine ⟨trivial, ?_⟩
  let copyId : ObjectId := ⟨g.nextObjectId⟩
  let baseSnap := g.snapshot src
  let applyCopyMod (c : CardDef) : CardDef :=
    let c1 :=
      if nonlegendary then
        { c with
          supertypes := c.supertypes.filter (· != Supertype.legendary)
          otherFace := c.otherFace.map fun f =>
            { f with supertypes := f.supertypes.filter (· != Supertype.legendary) } }
      else c
    if addTypes.isEmpty then c1
    else
      let mergedTypes := addTypes.foldl (fun acc t => if acc.contains t then acc else acc.push t) c1.types
      { c1 with types := mergedTypes }
  let effCard : CardDef :=
    if nonlegendary || !addTypes.isEmpty then applyCopyMod (g.copiableValues src)
    else g.copiableValues src
  let copySnapTypes :=
    if addTypes.isEmpty then baseSnap.types
    else addTypes.foldl (fun acc t => if acc.contains t then acc else acc.push t) baseSnap.types
  let effCard? : Option CardDef :=
    if nonlegendary || !addTypes.isEmpty then some (applyCopyMod (g.copiableValues src)) else none
  let copySnap : EventObject :=
    { baseSnap with
      id := some copyId
      owner := controller
      controller := some controller
      zone := .stack
      supertypes := if nonlegendary then baseSnap.supertypes.filter (· != Supertype.legendary) else baseSnap.supertypes
      types := copySnapTypes
      printed := effCard?.orElse (fun _ => baseSnap.printed)
      copiable := effCard?.orElse (fun _ => baseSnap.copiable)
      isCopy := true
      isCommander := false }
  let resolvedCause : EventCause :=
    match cause with
    | some c => c
    | none => g.resolveOptionalCause (g.resolvingOneShotCause controller (some src.id)) (some src.id) (some controller)
  have hcopyCop : copySnap.copiable = some effCard := by
    dsimp only [copySnap, effCard?, effCard, baseSnap]
    cases (nonlegendary || !addTypes.isEmpty) <;> rfl
  have hcopyFd : copySnap.faceDown = false := by
    dsimp only [copySnap, baseSnap, snapshot]; exact hfd
  rcases record_stackObjectCopied_openBatch_ct g bid bCause src.id copySnap controller resolvedCause
      copyId hbat hcntEq rfl hfresh with
    ⟨gPre, evIdx?, hpreObjs, hpreEff, hpreCnt, hpreFresh, hpreFind, hrecFind, hrecObjs, hrecEff⟩
  have hnoOrigFdPre : ((gPre.findObject? src.id).filter (·.zone == .stack)).any (·.status.faceDown) = false := by
    rw [hpreFind src.id]; exact hnoOrigFd
  rcases applyStackObjectEvent_copied_core_ct gPre src.id copySnap controller evIdx?
      effCard hpreCnt hpreFresh hcopyFd hnoOrigFdPre hcopyCop with
    ⟨fresh, hfrFind, hfrObjs, hfrEff, hfrZ, hfrLki, hfrFd, hfrBest, hfrCopy, hfrPr, hfrTypes, hfrDisc, _⟩
  have heffStat : effCard.staticAbilities = (g.copiableValues src).staticAbilities := by
    dsimp only [effCard]
    split
    · dsimp only [applyCopyMod]
      split <;> (split <;> rfl)
    · rfl
  have hmemOrig : ∀ t ∈ (g.copiableValues src).types, t ∈ effCard.types := by
    intro t ht
    dsimp only [effCard]
    split
    · dsimp only [applyCopyMod]
      have hc1T : (if nonlegendary then
          { g.copiableValues src with
            supertypes := (g.copiableValues src).supertypes.filter (· != Supertype.legendary)
            otherFace := (g.copiableValues src).otherFace.map fun f =>
              { f with supertypes := f.supertypes.filter (· != Supertype.legendary) } }
        else g.copiableValues src).types = (g.copiableValues src).types := by
        split <;> rfl
      split
      · rw [hc1T]; exact ht
      · exact (TypeSetMod.foldl_pushDedup_cardType_mem_iff_ct _ addTypes t).mpr (Or.inl (by rw [hc1T]; exact ht))
    · exact ht
  have hmemAdd : ∀ t ∈ addTypes, t ∈ effCard.types := by
    intro t ht
    have hne : addTypes.isEmpty = false := by
      cases hemp : addTypes.isEmpty with
      | false => rfl
      | true => exfalso; rw [Array.isEmpty_iff.mp hemp] at ht; simp at ht
    dsimp only [effCard]
    simp only [hne, Bool.not_false, Bool.or_true, ↓reduceIte, applyCopyMod, Bool.false_eq_true]
    exact (TypeSetMod.foldl_pushDedup_cardType_mem_iff_ct _ addTypes t).mpr (Or.inr ht)
  let gRec := g.record (GameEvent.stackObjectCopied g.turnNumber src.id copySnap controller (cause := resolvedCause))
  let gOut := gRec.logMsg s!"A copy of {g.name src} is created"
  have hlm := logMsg_preserves_meta_ct gRec s!"A copy of {g.name src} is created"
  have hgOutFind : gOut.findObject? copyId = some fresh :=
    (hlm.1 copyId).trans ((hrecFind copyId).trans hfrFind)
  exact ⟨fresh, hgOutFind,
    hlm.2.1.trans (hrecObjs.trans (hfrObjs.trans (by rw [hpreObjs]))),
    hlm.2.2.trans (hrecEff.trans (hfrEff.trans hpreEff)),
    hfrZ, hfrLki, hfrFd, hfrBest, hfrCopy,
    by rw [hfrPr, heffStat],
    fun t ht => hfrTypes ▸ hmemOrig t ht,
    fun t ht => hfrTypes ▸ hmemAdd t ht,
    hfrDisc, EvalExpr.viewIsCard_live_copy_false gOut fresh hfrCopy⟩

/-- CR 205.2c / 707.10: End-to-end `Game.copyStackSpellWithId` on a live face-up stack spell
in an open batch creates a stack copy `fresh` (`fresh.isCopy = true`, `isDiscardableCard = false`,
`viewIsCard = false`) carrying every card type of `g.copiableValues src` plus every type in
`addTypes`! -/
theorem copyStackSpellWithId_clean_hasTypes_notCard (g : Game) (src : GameObject)
    (controller : PlayerId) (cause : Option EventCause := none)
    (nonlegendary : Bool := false) (addTypes : Array CardType := #[])
    (bid : BatchId) (bCause : Option EventCause)
    (hbat : g.currentBatch = some (bid, bCause))
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hlive : g.stillInGame controller = true)
    (hcop : g.spellCantBeCopied src = false)
    (hfd : src.status.faceDown = false)
    (hnoOrigFd : ((g.findObject? src.id).filter (·.zone == .stack)).any (·.status.faceDown) = false)
    (hfresh : g.findObjectIdx? ⟨g.nextObjectId⟩ = none) :
    let res := g.copyStackSpellWithId src controller cause nonlegendary none addTypes
    res.2 = some ⟨g.nextObjectId⟩ ∧
    ∃ fresh : GameObject,
      res.1.findObject? ⟨g.nextObjectId⟩ = some fresh ∧
      fresh.zone = .stack ∧
      fresh.isCopy = true ∧
      (∀ t ∈ (g.copiableValues src).types, t ∈ fresh.printed.types) ∧
      (∀ t ∈ addTypes, t ∈ fresh.printed.types) ∧
      isDiscardableCard fresh = false ∧
      EvalExpr.viewIsCard res.1 (.live fresh) = false := by
  rcases copyStackSpellWithId_clean_core_ct g src controller cause nonlegendary addTypes
      bid bCause hbat hcntEq hlive hcop hfd hnoOrigFd hfresh with
    ⟨hcid, fresh, h1, _, _, h2, _, _, _, h3, _, h4, h5, h6, h7⟩
  exact ⟨hcid, fresh, h1, h2, h3, h4, h5, h6, h7⟩

/-- CR 205.2c / 707.10 / 613.1d: End-to-end `Game.copyStackSpellWithId` on a clean open-batch
state creates a live stack spell copy whose runtime `Game.types` contains every copied and added
card type and satisfies `EvalExpr.evalObjectPred ... (.hasType t) = true` while failing
`.isKind .card`! -/
theorem copyStackSpellWithId_clean_live_types_notCard (g : Game) (src : GameObject)
    (controller : PlayerId) (cause : Option EventCause := none)
    (nonlegendary : Bool := false) (addTypes : Array CardType := #[])
    (bid : BatchId) (bCause : Option EventCause) (env : EvalEnv)
    (hboard : env.lookBackState? = none)
    (hbat : g.currentBatch = some (bid, bCause))
    (heff : g.activeEffects = #[])
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hlive : g.stillInGame controller = true)
    (hcop : g.spellCantBeCopied src = false)
    (hfd : src.status.faceDown = false)
    (hnoOrigFd : ((g.findObject? src.id).filter (·.zone == .stack)).any (·.status.faceDown) = false)
    (hfresh : g.findObjectIdx? ⟨g.nextObjectId⟩ = none)
    (hsrcStat : (g.copiableValues src).staticAbilities = #[])
    (hbfClean : ∀ x ∈ g.objects, x.zone = .battlefield →
      x.isLkiSnapshot = false ∧ x.status.faceDown = false ∧
      x.printed.isRoomCard = false ∧ x.printed.staticAbilities = #[]) :
    let res := g.copyStackSpellWithId src controller cause nonlegendary none addTypes
    res.2 = some ⟨g.nextObjectId⟩ ∧
    ∃ fresh : GameObject,
      res.1.findObject? ⟨g.nextObjectId⟩ = some fresh ∧
      fresh.zone = .stack ∧
      fresh.isCopy = true ∧
      res.1.types fresh = fresh.printed.types ∧
      (∀ t ∈ (g.copiableValues src).types,
        t ∈ res.1.types fresh ∧
        EvalExpr.evalObjectPred res.1 env (.live fresh) (.hasType t) = true) ∧
      (∀ t ∈ addTypes,
        t ∈ res.1.types fresh ∧
        EvalExpr.evalObjectPred res.1 env (.live fresh) (.hasType t) = true) ∧
      isDiscardableCard fresh = false ∧
      EvalExpr.viewIsCard res.1 (.live fresh) = false ∧
      EvalExpr.evalObjectPred res.1 env (.live fresh) (.isKind .card) = false := by
  dsimp only
  have hcore := copyStackSpellWithId_clean_core_ct g src controller cause nonlegendary addTypes
      bid bCause hbat hcntEq hlive hcop hfd hnoOrigFd hfresh
  generalize g.copyStackSpellWithId src controller cause nonlegendary none addTypes = res at hcore ⊢
  rcases hcore with
    ⟨hcid, fresh, hfind, hobjs, heff', hfz, hflki, hffd, hfbest, hfcopy, hfstat, hmemOrig, hmemAdd,
      hfdisc, hfvc⟩
  have hnoCopy : res.1.layerSummary.hasCopy = false := by
    unfold layerSummary; simp [heff', heff]
  have hfzNeBf : fresh.zone ≠ .battlefield := by intro h; rw [hfz] at h; cases h
  have hbc : res.1.baseCard fresh = fresh.printed :=
    baseCard_clean_eq_printed_ct res.1 fresh hnoCopy hflki hffd (Or.inl hfzNeBf)
  have hnb : fresh.isOnBattlefield = false := by unfold GameObject.isOnBattlefield; simp [hfz]
  have hnoBest : isBestowAura fresh = false := by unfold isBestowAura; simp [hfbest]
  have hpeer : res.1.nonBfPeerAddedNonCreatureTypes fresh (res.1.baseCard fresh).types = #[] := by
    apply nonBfPeerAddedNonCreatureTypes_empty_of_clean_ct
    intro x hx
    rcases battlefield_mem_objects_ct res.1 x hx with ⟨hxm, hxz⟩
    rw [hobjs, Array.mem_push] at hxm
    rcases hxm with hold | hEq
    · rcases hbfClean x hold hxz with ⟨hxlki, hxfd, hxr, hxs⟩
      rw [baseCard_clean_eq_printed_ct res.1 x hnoCopy hxlki hxfd (Or.inr hxr)]
      exact hxs
    · subst hEq; rw [hfz] at hxz; cases hxz
  have hliveTypes : res.1.types fresh = fresh.printed.types :=
    (types_clean_nonBattlefield_eq res.1 fresh hflki hnb hnoBest
      (by rw [hbc, hfstat, hsrcStat]) hpeer).trans (by rw [hbc])
  have hbs : EvalExpr.boardState res.1 env = res.1 := by
    unfold EvalExpr.boardState; rw [hboard]; rfl
  have hev : ∀ t ∈ fresh.printed.types,
      t ∈ res.1.types fresh ∧
      EvalExpr.evalObjectPred res.1 env (.live fresh) (.hasType t) = true := by
    intro t ht
    have hmt : t ∈ res.1.types fresh := hliveTypes ▸ ht
    refine ⟨hmt, ?_⟩
    unfold EvalExpr.evalObjectPred
    rw [EvalExpr.evalObjectPredWith_hasType_live EvalExpr.fullOps res.1 env fresh t {}, hbs]
    exact (hasType_iff res.1 fresh t).mpr hmt
  exact ⟨hcid, fresh, hfind, hfz, hfcopy, hliveTypes,
    fun t ht => hev t (hmemOrig t ht),
    fun t ht => hev t (hmemAdd t ht),
    hfdisc, hfvc,
    EvalExpr.evalObjectPredWith_live_copy_isCard_false EvalExpr.fullOps res.1 env fresh hfcopy {}⟩

end Game

/-! ## Section 6: CR 205.2c — Copies of Cards Have Card Types & Typeless/Face-Down Contrasts -/

namespace EvalExpr

/-- CR 205.2c / 707.12: Any LKI snapshot of a non-battlefield copy of a card (`eo.zone ≠ .battlefield`,
`eo.isCopy = true`, e.g. in exile, graveyard, hand, library, or stack) has `viewIsCard = false`. -/
theorem viewIsCard_lki_offBfCopy_false (st : Game) (eo : EventObject)
    (hnb : eo.zone ≠ .battlefield) (hcopy : eo.isCopy = true) :
    viewIsCard st (.lki eo) = false := by
  unfold viewIsCard
  have hbne : (eo.zone != .battlefield) = true := bne_iff_ne.mpr hnb
  simp [hbne, hcopy]

/-- CR 205.2a / 113.1c: A stack ability (`abilityEffect = some _` or `triggeredAbility = some _`)
is neither a card (`viewIsCard = false`) nor a spell (`viewIsSpell = false`). -/
theorem viewIsCard_stackAbility_false (st : Game) (o : GameObject)
    (hab : o.abilityEffect.isSome = true ∨ o.triggeredAbility.isSome = true) :
    viewIsCard st (.live o) = false ∧ viewIsSpell st (.live o) = false := by
  have hsa : viewIsStackAbility st (.live o) = true := by
    unfold viewIsStackAbility
    rcases hab with h | h <;> simp [h]
  exact ⟨by unfold viewIsCard; simp [hsa], by unfold viewIsSpell; simp [hsa]⟩

/-- CR 205.2a / 114.4: A typeless command-zone emblem (`zone = .command`, `types = #[]`) is
not a card (`viewIsCard = false`) and has `hasType t = false` for every card type `t`. -/
theorem viewIsCard_emblem_and_typeless_false (st : Game) (o : GameObject)
    (hz : o.zone = .command) (htypes : st.types o = #[]) :
    viewIsCard st (.live o) = false ∧ ∀ t : CardType, st.hasType o t = false := by
  refine ⟨by unfold viewIsCard; simp [hz, htypes], fun t => ?_⟩
  unfold Game.hasType
  simp [htypes]

end EvalExpr

namespace Game

/-- CR 205.2c / 707.12 / 115.1: An exiled copy of a card carrying card type `t` IS a legal target
for `.object .exile (.hasType t)` and is NOT a legal target for
`.object .exile (.all #[.hasType t, .isKind .card])`. -/
theorem legalTargetsForDomainLeaf_exile_cardCopy_hasType_vs_card (g : Game) (caster : PlayerId)
    (copyObj : GameObject) (t : CardType) (sourceId selfStackId : Option ObjectId) (env : EvalEnv)
    (hboard : env.lookBackState? = none)
    (hex : copyObj ∈ g.zoneObjects .exile)
    (hcopy : copyObj.isCopy = true) (ht : t ∈ g.types copyObj)
    (huniq : ∀ o ∈ g.zoneObjects .exile, o.id = copyObj.id → o = copyObj) :
    Target.card copyObj.id ∈ g.legalTargetsForDomainLeaf caster
        (.object .exile (.hasType t)) sourceId selfStackId env ∧
    Target.card copyObj.id ∉ g.legalTargetsForDomainLeaf caster
        (.object .exile (.all #[.hasType t, .isKind .card])) sourceId selfStackId env := by
  refine ⟨(legalTargetsForDomainLeaf_exile_hasType_mem g caster t sourceId selfStackId env
            hboard copyObj.id).mpr ⟨copyObj, hex, rfl, ht⟩, ?_⟩
  intro hmem
  unfold legalTargetsForDomainLeaf at hmem
  have hfold : ∀ (xs : Array Target),
      Target.card copyObj.id ∈ xs.foldl pushUniqueTarget #[] ↔ Target.card copyObj.id ∈ xs := by
    intro xs; rw [mem_foldl_pushUniqueTarget_ct]; simp
  change Target.card copyObj.id ∈
    ((g.zoneObjects .exile).filterMap fun o =>
      if true && EvalExpr.evalObjectPred g env (.live o) (.all #[.hasType t, .isKind .card]) then
        some (Target.card o.id)
      else none).foldl pushUniqueTarget #[] at hmem
  rw [hfold, Array.mem_filterMap] at hmem
  rcases hmem with ⟨o, hoex, hfm⟩
  split at hfm
  · rename_i hcond
    simp only [Option.some.injEq, Target.card.injEq] at hfm
    have hcopyO : o.isCopy = true := (huniq o hoex hfm) ▸ hcopy
    simp only [Bool.true_and] at hcond
    unfold EvalExpr.evalObjectPred EvalExpr.evalObjectPredWith EvalExpr.defaultEvalFuel at hcond
    rw [EvalExpr.evalObjectPredFuel.eq_def] at hcond
    change (#[ObjectPred.hasType t, .isKind .card].all fun q =>
      EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) q {} 4095) = true at hcond
    rw [← Array.all_toList] at hcond
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hcond
    have hcard := hcond.2
    rw [EvalExpr.evalObjectPredFuel.eq_def] at hcard
    change EvalExpr.viewIsCard (EvalExpr.boardState g env) (.live o) = true at hcard
    rw [EvalExpr.viewIsCard_live_copy_false _ o hcopyO] at hcard
    cases hcard
  · cases hfm

private theorem applyZoneCreatedEvent_exiledCardCopy_core_ct (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? (object.id.getD ⟨g.nextObjectId⟩) = none)
    (hz : object.zone = .exile) (htok : object.token = false) (hcopy : object.isCopy = true)
    (hprTok : object.toCardDef.isToken = false) :
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    ∃ copyObj : GameObject,
      g'.findObject? newId = some copyObj ∧
      g'.objects = g.objects.push copyObj ∧
      copyObj.zone = .exile ∧
      copyObj.isLkiSnapshot = false ∧
      copyObj.status.faceDown = object.faceDown ∧
      copyObj.isCopy = true ∧
      copyObj.printed = object.toCardDef ∧
      copyObj.printed.isToken = false ∧
      copyObj.printed.types = object.toCardDef.types ∧
      isDiscardableCard copyObj = false ∧
      EvalExpr.viewIsCard g' (.live copyObj) = false := by
  intro g' newId
  have heffZ : object.zone.toOwnerZone object.owner = .exile := by rw [hz]; rfl
  have hpr : adjustTokenCardDef false object.toCardDef = object.toCardDef := by
    unfold adjustTokenCardDef; simp
  have hput : ∀ (fresh : GameObject),
      fresh.id = newId →
      ({ g.putObject fresh with
        nextObjectId := max (g.putObject fresh).nextObjectId (newId.raw + 1)
        timestamp := max (g.putObject fresh).timestamp (g.timestamp + 1) } : Game).findObject? newId =
      some fresh := by
    intro fresh hid
    have h1 := putObject_findObject?_of_fresh_ct g fresh hcntEq (by rw [hid]; exact hfresh)
    rw [← hid]
    simpa [findObject?, findObjectIdx?] using h1
  dsimp only [g', newId]
  unfold applyZoneCreatedEvent
  simp only [heffZ, htok, hpr, hcopy, insertIntoZoneList]
  refine ⟨_, hput _ rfl,
    putObject_objects_of_fresh_ct g _ hcntEq hfresh,
    rfl, rfl, by dsimp only; split <;> simp [Status.withCounterBag], rfl, rfl, hprTok, rfl,
    isDiscardableCard_copy_false _ rfl,
    EvalExpr.viewIsCard_live_copy_false _ _ rfl⟩

/-- CR 205.2c / 707.12 / 723: `Game.applyZoneCreatedEvent` for an exiled copy of a card
(`zone = .exile`, `token = false`, `isCopy = true`) creates a live exiled object with
`isCopy = true`, `printed.isToken = false`, `viewIsCard = false`, and `printed.types = object.toCardDef.types`. -/
theorem applyZoneCreatedEvent_exiledCardCopy_hasTypes_notCard (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? (object.id.getD ⟨g.nextObjectId⟩) = none)
    (hz : object.zone = .exile) (htok : object.token = false) (hcopy : object.isCopy = true)
    (hprTok : object.toCardDef.isToken = false) :
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    ∃ copyObj : GameObject,
      g'.findObject? newId = some copyObj ∧
      copyObj.zone = .exile ∧
      copyObj.isCopy = true ∧
      copyObj.printed.isToken = false ∧
      copyObj.printed.types = object.toCardDef.types ∧
      isDiscardableCard copyObj = false ∧
      EvalExpr.viewIsCard g' (.live copyObj) = false := by
  rcases applyZoneCreatedEvent_exiledCardCopy_core_ct g object controller evIdx?
      hcntEq hfresh hz htok hcopy hprTok with
    ⟨copyObj, h1, _, h2, _, _, h3, _, h4, h5, h6, h7⟩
  exact ⟨copyObj, h1, h2, h3, h4, h5, h6, h7⟩

private theorem createEffectNoReconcile_permission_openBatch_meta_ct
    (g : Game) (bid : BatchId) (bCause : Option EventCause)
    (p? : Option PlayerId) (r : PlayPermissionSpec) (d : EffectDuration) (cause : EventCause)
    (hbat : g.currentBatch = some (bid, bCause)) (heff : g.activeEffects = #[]) :
    let g' := g.createEffectNoReconcile (.permission p? r d) (some cause)
    (∀ id, g'.findObject? id = g.findObject? id) ∧
    g'.objects = g.objects ∧
    g'.layerSummary.hasCopy = false := by
  have hrecEff : ∀ (st : Game) (b : BatchId) (bc : Option EventCause) (eid : EffectId) (c : EventCause),
      st.currentBatch = some (b, bc) →
      st.activeEffects = #[] →
      let st' := st.record (GameEvent.effectCreated st.turnNumber eid (.permission p? r d) (cause := c))
      (∀ id, st'.findObject? id = st.findObject? id) ∧
      st'.objects = st.objects ∧
      st'.layerSummary.hasCopy = false := by
    intro st b bc eid c hsb hse
    unfold record applyEvent GameEvent.effectCreated
    rw [hsb]
    unfold applySingleRulesEventInBatch
    rw [hsb]
    dsimp only [GameEvent.change]
    generalize st.resolveCauseInBatch ((Option.map (fun (x : BatchId × Option EventCause) => x.2) (some (b, bc))).join) c = rc
    rcases rc with ⟨cause', bumpId?, nextBatchCause?⟩
    let e' : GameEvent := .rules st.turnNumber (.continuousEffect (.created eid (.permission p? r d))) cause' (some b)
    have hp := pushEvent_objFields_ct st e'
    have happ : ∀ (st1 : Game) (evIdx? : Option Nat),
        st1.activeEffects = #[] →
        (∀ id, (st1.applyChange (.rules (.continuousEffect (.created eid (.permission p? r d)))) evIdx?).findObject? id = st1.findObject? id) ∧
        (st1.applyChange (.rules (.continuousEffect (.created eid (.permission p? r d)))) evIdx?).objects = st1.objects ∧
        (st1.applyChange (.rules (.continuousEffect (.created eid (.permission p? r d)))) evIdx?).layerSummary.hasCopy = false := by
      intro st1 evIdx? h1e
      refine ⟨fun _ => rfl, rfl, ?_⟩
      apply layerSummary_singleton_permission_hasCopy_false_ct _ eid p? r d
      change st1.activeEffects.push (eid, .permission p? r d) = #[(eid, .permission p? r d)]
      rw [h1e]; rfl
    have hpre : ∀ (st1 : Game),
        st1.objects = (st.pushEvent e').objects →
        st1.activeEffects = (st.pushEvent e').activeEffects →
        st1.stateIndex.objCount = (st.pushEvent e').stateIndex.objCount →
        st1.stateIndex.objSlots = (st.pushEvent e').stateIndex.objSlots →
        st1.stateIndex.objOverflow = (st.pushEvent e').stateIndex.objOverflow →
        let st2 := st1.applyChange (.rules (.continuousEffect (.created eid (.permission p? r d)))) (some st.events.size)
        (∀ id, st2.findObject? id = st.findObject? id) ∧
        st2.objects = st.objects ∧
        st2.layerSummary.hasCopy = false := by
      intro st1 h1 h1e h2 h3 h4
      have ha := happ st1 (some st.events.size) (h1e.trans (hp.2.1.trans hse))
      refine ⟨fun id => (ha.1 id).trans
          (findObject?_eq_of_same_objState_ct (h1.trans hp.1) (h2.trans hp.2.2.2.1)
            (h3.trans hp.2.2.2.2.1) (h4.trans hp.2.2.2.2.2) id),
        ha.2.1.trans (h1.trans hp.1), ha.2.2⟩
    cases bumpId? <;> exact hpre _ rfl rfl rfl rfl rfl
  have hchangeNext : ∀ (st : Game) (n : Nat),
      (∀ id, (st.change (.nextEffectId n)).findObject? id = st.findObject? id) ∧
      (st.change (.nextEffectId n)).objects = st.objects ∧
      (st.change (.nextEffectId n)).activeEffects = st.activeEffects ∧
      (st.change (.nextEffectId n)).currentBatch = st.currentBatch := by
    intro st n
    unfold change applyEngineEvent
    dsimp only [GameEvent.change]
    have hp := pushEvent_objFields_ct st (GameEvent.engine st.turnNumber (.nextEffectId n))
    have hch : ∀ (st1 : Game) (evIdx? : Option Nat),
        st1.applyChange (.engine (.nextEffectId n)) evIdx? = { st1 with nextEffectId := n } :=
      fun _ _ => rfl
    rw [hch]
    exact ⟨fun id => findObject?_eq_of_same_objState_ct hp.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 id,
      hp.1, hp.2.1, hp.2.2.1⟩
  have hstep : ∀ (n : Nat) (eid : EffectId) (c : EventCause),
      let st1 := g.change (.nextEffectId n)
      let st2 := st1.record (GameEvent.effectCreated st1.turnNumber eid (.permission p? r d) (cause := c))
      (∀ id, st2.findObject? id = g.findObject? id) ∧
      st2.objects = g.objects ∧
      st2.layerSummary.hasCopy = false := by
    intro n eid c
    have hc := hchangeNext g n
    have hr := hrecEff (g.change (.nextEffectId n)) bid bCause eid c (hc.2.2.2.trans hbat) (hc.2.2.1.trans heff)
    exact ⟨fun id => (hr.1 id).trans (hc.1 id), hr.2.1.trans hc.2.1, hr.2.2⟩
  unfold createEffectNoReconcile createEffectWith
  dsimp only
  cases cause with
  | oneShotEffect eid? src? ctrl? =>
    cases eid? with
    | some cid =>
      dsimp only
      split
      · exact hstep _ _ _
      · exact hrecEff g bid bCause _ _ hbat heff
    | none =>
      dsimp only
      split
      · exact hstep _ _ _
      · exact hrecEff g bid bCause _ _ hbat heff
  | _ => exact hrecEff g bid bCause _ _ hbat heff

private theorem createEffectNoReconcile_playPerm_openBatch_meta_ct
    (g : Game) (bid : BatchId) (bCause : Option EventCause)
    (copyId : ObjectId) (perm : PlayPermission) (cause : EventCause)
    (hbat : g.currentBatch = some (bid, bCause)) (heff : g.activeEffects = #[]) :
    let g' := g.createEffectNoReconcile (.playPermission copyId perm) (some cause)
    (∀ id, g'.findObject? id = g.findObject? id) ∧
    g'.objects = g.objects ∧
    g'.layerSummary.hasCopy = false :=
  createEffectNoReconcile_permission_openBatch_meta_ct g bid bCause _ _ _ cause hbat heff

private theorem createPreparedCopy_clean_core_ct (g : Game) (o : GameObject) (face : SubFace)
    (cause : Option EventCause := none) (bid : BatchId) (bCause : Option EventCause)
    (hbat : g.currentBatch = some (bid, bCause))
    (heff : g.activeEffects = #[])
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? ⟨g.nextObjectId⟩ = none) :
    let g' := g.createPreparedCopy o face cause
    ∃ copyObj : GameObject,
      g'.findObject? ⟨g.nextObjectId⟩ = some copyObj ∧
      g'.objects = g.objects.push copyObj ∧
      g'.layerSummary.hasCopy = false ∧
      copyObj.zone = .exile ∧
      copyObj.isLkiSnapshot = false ∧
      copyObj.status.faceDown = false ∧
      copyObj.isCopy = true ∧
      copyObj.printed = face.toCardDef ∧
      copyObj.printed.isToken = false ∧
      copyObj.printed.types = face.types ∧
      isDiscardableCard copyObj = false ∧
      EvalExpr.viewIsCard g' (.live copyObj) = false := by
  dsimp only
  unfold createPreparedCopy
  let p := (g.controllerOf o).getD o.owner
  let copyId : ObjectId := ⟨g.nextObjectId⟩
  let copyObj0 : GameObject := {
    id := copyId, printed := face.toCardDef, owner := p, zone := .exile,
    timestamp := g.timestamp + 1, isCopy := true }
  let resolvedCause := g.resolveOptionalCause cause (fallbackSrc := some o.id) (fallbackCtrl := some p)
  let eo := g.snapshot copyObj0
  have hsf := snapshot_fields_ct g copyObj0
  have heoId : eo.id = some copyId := hsf.1
  have heoZ : eo.zone = .exile := hsf.2.1
  have heoTok : eo.token = false := hsf.2.2.2.1
  have heoFd : eo.faceDown = false := hsf.2.2.2.2.2.1
  have heoCopy : eo.isCopy = true := hsf.2.2.2.2.2.2.2.2.2.1 rfl
  have heoToCard : eo.toCardDef = face.toCardDef := hsf.2.2.2.2.2.2.2.1
  have hprTok : eo.toCardDef.isToken = false := by rw [heoToCard]; rfl
  rcases record_zoneCreated_openBatch_ct g bid bCause eo p resolvedCause copyId
      hbat heff hcntEq heoId hfresh (by rw [heoZ]; rfl) with
    ⟨gPre, evIdx?, hpreObjs, hpreCnt, hpreFresh, hrecFind, hrecObjs, hrecBat, hrecEff⟩
  rcases applyZoneCreatedEvent_exiledCardCopy_core_ct gPre eo p evIdx? hpreCnt
      (by simp [heoId, hpreFresh]) heoZ heoTok heoCopy hprTok with
    ⟨copyObj, hfind, hobjs, hcz, hclki, hcfd, hccopy, hcpr, hctok, hctypes, hcdisc, _⟩
  simp only [heoId, Option.getD_some] at hfind
  let gRec := g.record (GameEvent.created g.turnNumber p eo (cause := resolvedCause))
  cases hcb : gRec.currentBatch with
  | none => rw [hcb] at hrecBat; cases hrecBat
  | some pair =>
    have hpermMeta := createEffectNoReconcile_playPerm_openBatch_meta_ct
      gRec pair.1 pair.2 copyId { player := p, whileExiled := true, prepareSource := some o.id }
      resolvedCause hcb hrecEff
    refine ⟨copyObj, (hpermMeta.1 copyId).trans ((hrecFind copyId).trans hfind),
      hpermMeta.2.1.trans (hrecObjs.trans (hobjs.trans (by rw [hpreObjs]))),
      hpermMeta.2.2,
      hcz, hclki, hcfd.trans heoFd, hccopy, hcpr.trans heoToCard, hctok,
      by rw [hctypes, heoToCard]; rfl, hcdisc,
      EvalExpr.viewIsCard_live_copy_false _ copyObj hccopy⟩

/-- CR 205.2c / 723: End-to-end `Game.createPreparedCopy` on a clean open-batch state creates a
live exiled card copy (`zone = .exile`, `isCopy = true`, `printed.isToken = false`,
`isDiscardableCard = false`, `viewIsCard = false`) carrying `face.types`! -/
theorem createPreparedCopy_clean_hasTypes_notCard (g : Game) (o : GameObject) (face : SubFace)
    (cause : Option EventCause := none) (bid : BatchId) (bCause : Option EventCause)
    (hbat : g.currentBatch = some (bid, bCause))
    (heff : g.activeEffects = #[])
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? ⟨g.nextObjectId⟩ = none) :
    let g' := g.createPreparedCopy o face cause
    ∃ copyObj : GameObject,
      g'.findObject? ⟨g.nextObjectId⟩ = some copyObj ∧
      copyObj.zone = .exile ∧
      copyObj.isCopy = true ∧
      copyObj.printed.isToken = false ∧
      copyObj.printed.types = face.types ∧
      isDiscardableCard copyObj = false ∧
      EvalExpr.viewIsCard g' (.live copyObj) = false := by
  rcases createPreparedCopy_clean_core_ct g o face cause bid bCause hbat heff hcntEq hfresh with
    ⟨copyObj, h1, _, _, h2, _, _, h3, _, h4, h5, h6, h7⟩
  exact ⟨copyObj, h1, h2, h3, h4, h5, h6, h7⟩

/-- CR 205.2c / 723 / 613.1d: End-to-end `Game.createPreparedCopy` on a clean open-batch board
creates a live exiled card copy whose runtime `Game.types` equals `face.types` and which satisfies
`EvalExpr.evalObjectPred ... (.hasType t) = true` for every `t ∈ face.types` while failing
`.isKind .card`! -/
theorem createPreparedCopy_clean_live_types_notCard (g : Game) (o : GameObject) (face : SubFace)
    (cause : Option EventCause := none) (bid : BatchId) (bCause : Option EventCause) (env : EvalEnv)
    (hboard : env.lookBackState? = none)
    (hbat : g.currentBatch = some (bid, bCause))
    (heff : g.activeEffects = #[])
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? ⟨g.nextObjectId⟩ = none)
    (hfaceStat : face.toCardDef.staticAbilities = #[])
    (hbfClean : ∀ x ∈ g.objects, x.zone = .battlefield →
      x.isLkiSnapshot = false ∧ x.status.faceDown = false ∧
      x.printed.isRoomCard = false ∧ x.printed.staticAbilities = #[]) :
    let g' := g.createPreparedCopy o face cause
    ∃ copyObj : GameObject,
      g'.findObject? ⟨g.nextObjectId⟩ = some copyObj ∧
      copyObj.zone = .exile ∧
      copyObj.isCopy = true ∧
      copyObj.printed.isToken = false ∧
      g'.types copyObj = face.types ∧
      isDiscardableCard copyObj = false ∧
      EvalExpr.viewIsCard g' (.live copyObj) = false ∧
      EvalExpr.evalObjectPred g' env (.live copyObj) (.isKind .card) = false ∧
      (∀ t ∈ face.types,
        EvalExpr.evalObjectPred g' env (.live copyObj) (.hasType t) = true) := by
  dsimp only
  have hcore := createPreparedCopy_clean_core_ct g o face cause bid bCause hbat heff hcntEq hfresh
  generalize g.createPreparedCopy o face cause = g' at hcore ⊢
  rcases hcore with
    ⟨copyObj, hfind, hobjs, hnoCopy, hcz, hclki, hcfd, hccopy, hcpr, hctok, hctypes, hcdisc, hcvc⟩
  have hczNeBf : copyObj.zone ≠ .battlefield := by intro h; rw [hcz] at h; cases h
  have hbc : g'.baseCard copyObj = face.toCardDef :=
    (baseCard_clean_eq_printed_ct g' copyObj hnoCopy hclki hcfd (Or.inl hczNeBf)).trans hcpr
  have hnb : copyObj.isOnBattlefield = false := by unfold GameObject.isOnBattlefield; simp [hcz]
  have hnoBest : isBestowAura copyObj = false := by unfold isBestowAura; simp [hcz]
  have hpeer : g'.nonBfPeerAddedNonCreatureTypes copyObj (g'.baseCard copyObj).types = #[] := by
    apply nonBfPeerAddedNonCreatureTypes_empty_of_clean_ct
    intro x hx
    rcases battlefield_mem_objects_ct g' x hx with ⟨hxm, hxz⟩
    rw [hobjs, Array.mem_push] at hxm
    rcases hxm with hold | hEq
    · rcases hbfClean x hold hxz with ⟨hxlki, hxfd, hxr, hxs⟩
      rw [baseCard_clean_eq_printed_ct g' x hnoCopy hxlki hxfd (Or.inr hxr)]
      exact hxs
    · subst hEq; rw [hcz] at hxz; cases hxz
  have hliveTypes : g'.types copyObj = face.types :=
    (types_clean_nonBattlefield_eq g' copyObj hclki hnb hnoBest
      (by rw [hbc, hfaceStat]) hpeer).trans (by rw [hbc]; rfl)
  have hbs : EvalExpr.boardState g' env = g' := by
    unfold EvalExpr.boardState; rw [hboard]; rfl
  refine ⟨copyObj, hfind, hcz, hccopy, hctok, hliveTypes, hcdisc, hcvc,
    EvalExpr.evalObjectPredWith_live_copy_isCard_false EvalExpr.fullOps g' env copyObj hccopy {},
    fun t ht => ?_⟩
  unfold EvalExpr.evalObjectPred
  rw [EvalExpr.evalObjectPredWith_hasType_live EvalExpr.fullOps g' env copyObj t {}, hbs]
  exact (hasType_iff g' copyObj t).mpr (hliveTypes ▸ ht)

private theorem change_setPausedBatchCause_meta_ct (g : Game)
    (c : Option EventCause) :
    (∀ id, (g.change (.setPausedBatchCause c)).findObject? id = g.findObject? id) ∧
    (g.change (.setPausedBatchCause c)).objects = g.objects ∧
    (g.change (.setPausedBatchCause c)).activeEffects = g.activeEffects ∧
    (g.currentBatch.isSome = true → (g.change (.setPausedBatchCause c)).currentBatch.isSome = true) := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  have hp := pushEvent_objFields_ct g (GameEvent.engine g.turnNumber (.setPausedBatchCause c))
  have hch : ∀ (st1 : Game) (evIdx? : Option Nat),
      (∀ id, (st1.applyChange (.engine (.setPausedBatchCause c)) evIdx?).findObject? id = st1.findObject? id) ∧
      (st1.applyChange (.engine (.setPausedBatchCause c)) evIdx?).objects = st1.objects ∧
      (st1.applyChange (.engine (.setPausedBatchCause c)) evIdx?).activeEffects = st1.activeEffects ∧
      (st1.currentBatch.isSome = true → (st1.applyChange (.engine (.setPausedBatchCause c)) evIdx?).currentBatch.isSome = true) := by
    intro st1 evIdx?
    change (∀ id, (match st1.currentBatch with | some (bid, _) => { st1 with currentBatch := some (bid, c) } | none => st1).findObject? id = st1.findObject? id) ∧
      (match st1.currentBatch with | some (bid, _) => { st1 with currentBatch := some (bid, c) } | none => st1).objects = st1.objects ∧
      (match st1.currentBatch with | some (bid, _) => { st1 with currentBatch := some (bid, c) } | none => st1).activeEffects = st1.activeEffects ∧
      (st1.currentBatch.isSome = true →
        (match st1.currentBatch with | some (bid, _) => { st1 with currentBatch := some (bid, c) } | none => st1).currentBatch.isSome = true)
    cases hcb : st1.currentBatch with
    | none => exact ⟨fun _ => rfl, rfl, rfl, fun h => by cases h⟩
    | some p => exact ⟨fun _ => rfl, rfl, rfl, fun _ => rfl⟩
  have h1 := hch (g.pushEvent (GameEvent.engine g.turnNumber (.setPausedBatchCause c))) (some g.events.size)
  refine ⟨fun id => (h1.1 id).trans (findObject?_eq_of_same_objState_ct hp.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 id),
    h1.2.1.trans hp.1, h1.2.2.1.trans hp.2.1,
    fun hb => h1.2.2.2 (by rw [hp.2.2.1]; exact hb)⟩

private theorem withBatchReturn_openBatch_res_ct {α : Type} (g : Game) (bid : BatchId)
    (bCause : Option EventCause) (sharedCause? : Option EventCause)
    (f : Game → Game × α) (hbat : g.currentBatch = some (bid, bCause)) :
    let g0 : Game :=
      { g with
        currentBatch := some (bid, bCause.orElse (fun _ => sharedCause?))
        openBatchSuppressInteractive := false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
    let pair := f g0
    pair.1.currentBatch.isSome = true →
    (g.withBatchReturn sharedCause? f).2 = pair.2 ∧
    (∀ id, (g.withBatchReturn sharedCause? f).1.findObject? id = pair.1.findObject? id) ∧
    (g.withBatchReturn sharedCause? f).1.objects = pair.1.objects ∧
    (g.withBatchReturn sharedCause? f).1.activeEffects = pair.1.activeEffects := by
  intro g0
  unfold withBatchReturn withBatchCoreReturn
  rw [hbat]
  dsimp only
  generalize f g0 = pair
  rcases pair with ⟨g1, res⟩
  intro hbat1
  cases hcb : g1.currentBatch with
  | none => rw [hcb] at hbat1; cases hbat1
  | some p =>
    dsimp only
    have hcore : ∀ (rpb? : Option (BatchId × Option EventCause)) (tc? : Option EventCause),
        let g2 : Game :=
          { match rpb? with
            | some (pBid, pCause?) =>
              if pBid == bid && pCause? != tc? then
                g1.change (.setPausedBatchCause tc?)
              else
                { g1 with currentBatch := some (bid, tc?) }
            | none =>
              { g1 with currentBatch := some (bid, tc?) }
            with openBatchSuppressInteractive := g.openBatchSuppressInteractive }
        let gOut := if g2.currentBatch.isSome || g2.queuedLinkedExile.isEmpty then g2 else g2.flushQueuedLinkedExile
        (∀ id, gOut.findObject? id = g1.findObject? id) ∧
        gOut.objects = g1.objects ∧
        gOut.activeEffects = g1.activeEffects := by
      intro rpb? tc? g2 gOut
      have hg2 : g2.currentBatch.isSome = true ∧ (∀ id, g2.findObject? id = g1.findObject? id) ∧
          g2.objects = g1.objects ∧ g2.activeEffects = g1.activeEffects := by
        dsimp only [g2]
        cases rpb? with
        | none => exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
        | some rp =>
          dsimp only
          split
          · have hm := change_setPausedBatchCause_meta_ct g1 tc?
            exact ⟨hm.2.2.2 hbat1, hm.1, hm.2.1, hm.2.2.1⟩
          · exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
      dsimp only [gOut]
      simp only [hg2.1, Bool.true_or, ↓reduceIte]
      exact hg2.2
    exact ⟨rfl, hcore _ _⟩

private theorem copySingleStackOrCardCollecting_cardCopy_clean_core_ct (g : Game)
    (copier : PlayerId) (spell : GameObject) (cause : EventCause) (nonlegendary : Bool := false)
    (bid : BatchId) (bCause : Option EventCause)
    (hbat : g.currentBatch = some (bid, bCause))
    (heff : g.activeEffects = #[])
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? ⟨g.nextObjectId⟩ = none)
    (hnoStk : spell.zone ≠ .stack)
    (hnoBf : spell.zone ≠ .battlefield)
    (hnoCmd : spell.zone ≠ .command)
    (hnoTok : spell.printed.isToken = false) :
    let res := g.copySingleStackOrCardCollecting copier spell 1 cause nonlegendary
    res.2.1 = #[⟨g.nextObjectId⟩] ∧
    ∃ copyObj : GameObject,
      res.1.findObject? ⟨g.nextObjectId⟩ = some copyObj ∧
      res.1.objects = g.objects.push copyObj ∧
      res.1.activeEffects = #[] ∧
      copyObj.zone = spell.zone.toOwnerZone copier ∧
      copyObj.isLkiSnapshot = false ∧
      copyObj.status.faceDown = false ∧
      copyObj.isCopy = true ∧
      copyObj.printed.isToken = false ∧
      copyObj.printed.types = (g.copiableValues spell).types ∧
      copyObj.printed.staticAbilities = (g.copiableValues spell).staticAbilities ∧
      isDiscardableCard copyObj = false ∧
      EvalExpr.viewIsCard res.1 (.live copyObj) = false := by
  dsimp only
  have hns : (spell.zone == .stack) = false := beq_false_of_ne hnoStk
  have hnb : (spell.zone != .battlefield) = true := bne_iff_ne.mpr hnoBf
  have hnc : (spell.zone != .command) = true := bne_iff_ne.mpr hnoCmd
  unfold copySingleStackOrCardCollecting
  simp only [hns, hnb, hnc, hnoTok, Bool.false_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte]
  let g0 : Game :=
    { g with
      currentBatch := some (bid, bCause.orElse (fun _ => some cause))
      openBatchSuppressInteractive := false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
  let base0 := g.copiableValues spell
  let base : CardDef :=
    if nonlegendary then
      { base0 with
        supertypes := base0.supertypes.filter (· != Supertype.legendary)
        otherFace := base0.otherFace.map fun f =>
          { f with supertypes := f.supertypes.filter (· != Supertype.legendary) } }
    else base0
  let copyId : ObjectId := ⟨g.nextObjectId⟩
  let copyObj0 : GameObject := {
    id := copyId
    printed := { base with isToken := false, otherFace := base.otherFace.map (fun f => { f with isToken := false }) }
    owner := copier
    controller := some copier
    zone := spell.zone
    timestamp := g.timestamp + 1
    isCopy := true }
  let eo := g0.snapshot copyObj0
  have hsf := snapshot_fields_ct g0 copyObj0
  have heoId : eo.id = some copyId := hsf.1
  have heoZ : eo.zone = spell.zone := hsf.2.1
  have heoOwner : eo.owner = copier := hsf.2.2.1
  have heoTok : eo.token = false := hsf.2.2.2.1
  have heoFd : eo.faceDown = false := hsf.2.2.2.2.2.1
  have heoCopy : eo.isCopy = true := hsf.2.2.2.2.2.2.2.2.2.1 rfl
  have heoToCard : eo.toCardDef = copyObj0.printed := hsf.2.2.2.2.2.2.2.1
  have hbaseTypes : copyObj0.printed.types = (g.copiableValues spell).types := by
    dsimp only [copyObj0, base, base0]; split <;> rfl
  have hbaseStat : copyObj0.printed.staticAbilities = (g.copiableValues spell).staticAbilities := by
    dsimp only [copyObj0, base, base0]; split <;> rfl
  have hph : (eo.zone != .battlefield || !eo.phasedOut) = true := by
    rw [heoZ, hnb]; rfl
  rcases record_zoneCreated_openBatch_ct g0 bid (bCause.orElse (fun _ => some cause)) eo copier cause copyId
      rfl heff hcntEq heoId hfresh hph with
    ⟨gPre, evIdx?, hpreObjs, hpreCnt, hpreFresh, hrecFind, hrecObjs, hrecBat, hrecEff⟩
  have hwb := withBatchReturn_openBatch_res_ct g bid bCause (some cause)
    (fun g =>
      (List.range 1).foldl (fun (acc : Game × Array ObjectId) _ =>
        let (g, cids) := acc
        let copyId : ObjectId := ⟨g.nextObjectId⟩
        let copyObj : GameObject := {
          id := copyId
          printed := { base with
            isToken := false
            otherFace := base.otherFace.map (fun f => { f with isToken := false }) }
          owner := copier
          controller := some copier
          zone := spell.zone
          timestamp := g.timestamp + 1
          isCopy := true
        }
        (g.record (GameEvent.created g.turnNumber copier (g.snapshot copyObj) (cause := cause)),
          cids.push copyId)) (g, #[]))
    hbat hrecBat
  rcases hwb with ⟨hwbRes, hwbFind, hwbObjs, hwbEff⟩
  dsimp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil] at hwbRes hwbFind hwbObjs hwbEff
  have hzc : ∃ copyObj : GameObject,
      (gPre.applyZoneCreatedEvent eo copier evIdx?).findObject? copyId = some copyObj ∧
      (gPre.applyZoneCreatedEvent eo copier evIdx?).objects = gPre.objects.push copyObj ∧
      copyObj.zone = spell.zone.toOwnerZone copier ∧
      copyObj.isLkiSnapshot = false ∧
      copyObj.status.faceDown = false ∧
      copyObj.isCopy = true ∧
      copyObj.printed.isToken = false ∧
      copyObj.printed.types = (g.copiableValues spell).types ∧
      copyObj.printed.staticAbilities = (g.copiableValues spell).staticAbilities := by
    have hpr : adjustTokenCardDef false eo.toCardDef = copyObj0.printed := by
      unfold adjustTokenCardDef; simp [heoToCard]
    have hputZ : ∀ (fresh : GameObject) (z : Zone),
        fresh.id = copyId →
        (({ gPre.putObject fresh with
          nextObjectId := max (gPre.putObject fresh).nextObjectId (copyId.raw + 1)
          timestamp := max (gPre.putObject fresh).timestamp (gPre.timestamp + 1) } : Game).insertIntoZoneList copyId z).findObject? copyId =
        some fresh := by
      intro fresh z hid
      have h1 := putObject_findObject?_of_fresh_ct gPre fresh hpreCnt (by rw [hid]; exact hpreFresh)
      rw [(insertIntoZoneList_meta_ct _ copyId z none).2.2.1 copyId]
      rw [← hid]
      simpa [findObject?, findObjectIdx?] using h1
    have hznobf : (spell.zone.toOwnerZone copier == .battlefield) = false := by
      cases hz : spell.zone <;> first | exact (hnoBf hz).elim | rfl
    have heoCntEmpty : eo.counters.isEmpty = true := rfl
    unfold applyZoneCreatedEvent
    simp only [heoId, Option.getD_some, heoTok, hpr, heoCopy, heoZ, heoOwner, hznobf, heoFd,
      heoCntEmpty, ↓reduceIte]
    refine ⟨_, hputZ _ (spell.zone.toOwnerZone copier) rfl,
      ((insertIntoZoneList_meta_ct _ copyId (spell.zone.toOwnerZone copier) none).2.2.2).trans
        (putObject_objects_of_fresh_ct gPre _ hpreCnt hpreFresh),
      rfl, rfl,
      by dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl,
      rfl, rfl, hbaseTypes, hbaseStat⟩
  rcases hzc with ⟨copyObj, hfind, hobjs, hcz, hclki, hcfd, hccopy, hctok, hctypes, hcstat⟩
  refine ⟨hwbRes, copyObj,
    (hwbFind copyId).trans ((hrecFind copyId).trans hfind),
    hwbObjs.trans (hrecObjs.trans (hobjs.trans (by rw [hpreObjs]))),
    hwbEff.trans hrecEff,
    hcz, hclki, hcfd, hccopy, hctok, hctypes, hcstat,
    isDiscardableCard_copy_false copyObj hccopy,
    EvalExpr.viewIsCard_live_copy_false _ copyObj hccopy⟩

/-- CR 205.2c / 707.12: End-to-end `Game.copySingleStackOrCardCollecting` for a non-stack,
non-battlefield, non-command non-token card (`copiesN = 1`, e.g. an exiled, hand, or graveyard
card) in an open batch creates a card copy in `spell.zone` (`isCopy = true`, `isToken = false`,
`viewIsCard = false`) carrying all card types `(g.copiableValues spell).types`! -/
theorem copySingleStackOrCardCollecting_cardCopy_clean_hasTypes_notCard (g : Game)
    (copier : PlayerId) (spell : GameObject) (cause : EventCause) (nonlegendary : Bool := false)
    (bid : BatchId) (bCause : Option EventCause)
    (hbat : g.currentBatch = some (bid, bCause))
    (heff : g.activeEffects = #[])
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? ⟨g.nextObjectId⟩ = none)
    (hnoStk : spell.zone ≠ .stack)
    (hnoBf : spell.zone ≠ .battlefield)
    (hnoCmd : spell.zone ≠ .command)
    (hnoTok : spell.printed.isToken = false) :
    let res := g.copySingleStackOrCardCollecting copier spell 1 cause nonlegendary
    res.2.1 = #[⟨g.nextObjectId⟩] ∧
    ∃ copyObj : GameObject,
      res.1.findObject? ⟨g.nextObjectId⟩ = some copyObj ∧
      copyObj.zone = spell.zone.toOwnerZone copier ∧
      copyObj.isCopy = true ∧
      copyObj.printed.isToken = false ∧
      copyObj.printed.types = (g.copiableValues spell).types ∧
      isDiscardableCard copyObj = false ∧
      EvalExpr.viewIsCard res.1 (.live copyObj) = false := by
  rcases copySingleStackOrCardCollecting_cardCopy_clean_core_ct g copier spell cause nonlegendary
      bid bCause hbat heff hcntEq hfresh hnoStk hnoBf hnoCmd hnoTok with
    ⟨hcids, copyObj, h1, _, _, h2, _, _, h3, h4, h5, _, h6, h7⟩
  exact ⟨hcids, copyObj, h1, h2, h3, h4, h5, h6, h7⟩

/-- CR 205.2c / 707.12 / 613.1d: End-to-end `Game.copySingleStackOrCardCollecting` for a non-stack,
non-battlefield, non-command non-token card creates a live card copy whose runtime `Game.types`
equals `(g.copiableValues spell).types` and which satisfies
`EvalExpr.evalObjectPred ... (.hasType t) = true` while failing `.isKind .card`! -/
theorem copySingleStackOrCardCollecting_cardCopy_clean_live_types_notCard (g : Game)
    (copier : PlayerId) (spell : GameObject) (cause : EventCause) (nonlegendary : Bool := false)
    (bid : BatchId) (bCause : Option EventCause) (env : EvalEnv)
    (hboard : env.lookBackState? = none)
    (hbat : g.currentBatch = some (bid, bCause))
    (heff : g.activeEffects = #[])
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hfresh : g.findObjectIdx? ⟨g.nextObjectId⟩ = none)
    (hnoStk : spell.zone ≠ .stack)
    (hnoBf : spell.zone ≠ .battlefield)
    (hnoCmd : spell.zone ≠ .command)
    (hnoTok : spell.printed.isToken = false)
    (hspellStat : (g.copiableValues spell).staticAbilities = #[])
    (hbfClean : ∀ x ∈ g.objects, x.zone = .battlefield →
      x.isLkiSnapshot = false ∧ x.status.faceDown = false ∧
      x.printed.isRoomCard = false ∧ x.printed.staticAbilities = #[]) :
    let res := g.copySingleStackOrCardCollecting copier spell 1 cause nonlegendary
    res.2.1 = #[⟨g.nextObjectId⟩] ∧
    ∃ copyObj : GameObject,
      res.1.findObject? ⟨g.nextObjectId⟩ = some copyObj ∧
      copyObj.zone = spell.zone.toOwnerZone copier ∧
      copyObj.isCopy = true ∧
      copyObj.printed.isToken = false ∧
      res.1.types copyObj = (g.copiableValues spell).types ∧
      isDiscardableCard copyObj = false ∧
      EvalExpr.viewIsCard res.1 (.live copyObj) = false ∧
      EvalExpr.evalObjectPred res.1 env (.live copyObj) (.isKind .card) = false ∧
      (∀ t ∈ (g.copiableValues spell).types,
        EvalExpr.evalObjectPred res.1 env (.live copyObj) (.hasType t) = true) := by
  dsimp only
  have hcore := copySingleStackOrCardCollecting_cardCopy_clean_core_ct g copier spell cause nonlegendary
      bid bCause hbat heff hcntEq hfresh hnoStk hnoBf hnoCmd hnoTok
  generalize g.copySingleStackOrCardCollecting copier spell 1 cause nonlegendary = res at hcore ⊢
  rcases hcore with
    ⟨hcids, copyObj, hfind, hobjs, heff', hcz, hclki, hcfd, hccopy, hctok, hctypes, hcstat,
      hcdisc, hcvc⟩
  have hczNeBf : copyObj.zone ≠ .battlefield := by
    rw [hcz]; cases hz : spell.zone <;> first | exact (hnoBf hz).elim | (intro h; cases h)
  have hczNeStk : copyObj.zone ≠ .stack := by
    rw [hcz]; cases hz : spell.zone <;> first | exact (hnoStk hz).elim | (intro h; cases h)
  have hnoCopy : res.1.layerSummary.hasCopy = false := by
    unfold layerSummary; simp [heff']
  have hbc : res.1.baseCard copyObj = copyObj.printed :=
    baseCard_clean_eq_printed_ct res.1 copyObj hnoCopy hclki hcfd (Or.inl hczNeBf)
  have hnb : copyObj.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield; simp [beq_false_of_ne hczNeBf]
  have hnoBest : isBestowAura copyObj = false := by
    unfold isBestowAura; simp [beq_false_of_ne hczNeBf, beq_false_of_ne hczNeStk]
  have hpeer : res.1.nonBfPeerAddedNonCreatureTypes copyObj (res.1.baseCard copyObj).types = #[] := by
    apply nonBfPeerAddedNonCreatureTypes_empty_of_clean_ct
    intro x hx
    rcases battlefield_mem_objects_ct res.1 x hx with ⟨hxm, hxz⟩
    rw [hobjs, Array.mem_push] at hxm
    rcases hxm with hold | hEq
    · rcases hbfClean x hold hxz with ⟨hxlki, hxfd, hxr, hxs⟩
      rw [baseCard_clean_eq_printed_ct res.1 x hnoCopy hxlki hxfd (Or.inr hxr)]
      exact hxs
    · subst hEq; exact (hczNeBf hxz).elim
  have hliveTypes : res.1.types copyObj = (g.copiableValues spell).types :=
    (types_clean_nonBattlefield_eq res.1 copyObj hclki hnb hnoBest
      (by rw [hbc, hcstat, hspellStat]) hpeer).trans (by rw [hbc, hctypes])
  have hbs : EvalExpr.boardState res.1 env = res.1 := by
    unfold EvalExpr.boardState; rw [hboard]; rfl
  refine ⟨hcids, copyObj, hfind, hcz, hccopy, hctok, hliveTypes, hcdisc, hcvc,
    EvalExpr.evalObjectPredWith_live_copy_isCard_false EvalExpr.fullOps res.1 env copyObj hccopy {},
    fun t ht => ?_⟩
  unfold EvalExpr.evalObjectPred
  rw [EvalExpr.evalObjectPredWith_hasType_live EvalExpr.fullOps res.1 env copyObj t {}, hbs]
  exact (hasType_iff res.1 copyObj t).mpr (hliveTypes ▸ ht)

/-- CR 205.2a / 708.2a: A face-down battlefield permanent on a clean board has exact card type
`#[.creature]` (2/2 face-down creature). -/
theorem types_faceDownBattlefield_clean_eq_creature (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hnoBestow : isBestowAura o = false)
    (hnoReconf : g.isReconfiguredAttached o false = false)
    (hnoEff : g.activeEffects = #[])
    (hnoBfStat : ∀ src ∈ g.battlefield,
      (g.fastBaseCard false src).staticAbilities = #[] ∧
      (g.fastBaseCard false src).hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hnoCmd : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (hfd : o.status.faceDown = true)
    (hnoForest : o.status.faceDownForest = false)
    (hnoCyber : o.status.faceDownCyberman = false) :
    g.types o = #[.creature] := by
  have hls : g.layerSummary = {} := by unfold layerSummary; simp [hnoEff]
  have hbc : g.fastBaseCard false o = {
      name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2),
      keywords := if o.status.faceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[] } := by
    unfold fastBaseCard baseCard copiableValues isFaceDownMasked
    have hz : o.zone = .battlefield := by
      unfold GameObject.isOnBattlefield at hbf
      simp only [Bool.and_eq_true, beq_iff_eq] at hbf
      exact hbf.1
    simp [hlki, hfd, hz, hnoForest, hnoCyber]
  have hnoOwnStat : (g.fastBaseCard false o).staticAbilities = #[] := by rw [hbc]
  have hnoOwnLm : (g.fastBaseCard false o).hasSimpleKeyword (.mechanic .livingMetal) = false := by
    rw [hbc]
    cases o.status.faceDownWard <;> (unfold CardDef.hasSimpleKeyword KeywordAbility.hasSimple; rw [Array.contains, ← Array.any_toList]; decide)
  have hnoStat := hasAnyL4StaticMatching_false_of_clean g o
    (fun mod => mod.flatten.any fun
      | .modifyTypes tm => !tm.types.isEmpty || !tm.removeTypes.isEmpty
      | _ => false)
    hnoBfStat ⟨hnoOwnStat, hnoOwnLm⟩ hnoCmd
  unfold types
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hnoBestow, hbf, Bool.not_true, hls,
    hnoReconf, Bool.false_and]
  change (if !g.hasAnyL4StaticMatching o
      (fun mod => mod.flatten.any fun
        | .modifyTypes tm => !tm.types.isEmpty || !tm.removeTypes.isEmpty
        | _ => false)
      false then _ else _) = #[CardType.creature]
  rw [hnoStat]
  simp [hbc, hfd]

/-- CR 205.2a / 406.3a: A face-down exiled non-token, non-copy card has no card types (`#[]`),
yet remains a card (`viewIsCard = true`, unlike tokens and copies in CR 205.2c). -/
theorem types_faceDownExiled_empty_still_card (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hz : o.zone = .exile) (hfd : o.status.faceDown = true)
    (hnoTok : o.printed.isToken = false) (hnoCopy : o.isCopy = false)
    (hnoAb : o.abilityEffect = none) (hnoTrig : o.triggeredAbility = none)
    (hnoRefl : o.isReflexive = false)
    (hnoPeer : g.nonBfPeerAddedNonCreatureTypes o #[] = #[]) :
    g.types o = #[] ∧ EvalExpr.viewIsCard g (.live o) = true := by
  have hnb : o.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield; simp [hz]
  have hnoBestow : isBestowAura o = false := by
    unfold isBestowAura; simp [hz]
  have hfdEx : isFaceDownExiled o = true := by
    unfold isFaceDownExiled; simp [hz, hfd]
  have hbc : g.baseCard o = { name := "" } := by
    unfold baseCard copiableValues isFaceDownMasked isFaceDownExiled
    simp [hlki, hz, hfd]
  have htypes : g.types o = #[] := by
    rw [types_clean_nonBattlefield_eq g o hlki hnb hnoBestow (by rw [hbc]) (by rw [hbc]; exact hnoPeer), hbc]
  refine ⟨htypes, ?_⟩
  unfold EvalExpr.viewIsCard EvalExpr.viewIsStackAbility
  simp [hnoTok, hnoCopy, hnoAb, hnoTrig, hnoRefl, hz, hfdEx]

end Game

/-! ## Section 7: Concrete End-to-End Non-Vacuity Witnesses (CR 205.2a–c) -/

namespace Game

private def ctArtifactCreatureCard : CardDef :=
  { name := "Myr Enforcer Witness"
    manaCost := ManaCost.ofGeneric 7
    types := #[.artifact, .creature]
    power := some (.fixed 4)
    toughness := some (.fixed 4) }

private def ctPlainArtifactCard : CardDef :=
  { name := "Relic Witness"
    manaCost := ManaCost.ofGeneric 2
    types := #[.artifact] }

private def ctPlainCreatureCard : CardDef :=
  { name := "Bear Witness"
    manaCost := ManaCost.ofGenericAndColor 1 .green
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2) }

private def ctInstantCard : CardDef :=
  { name := "Shock Witness"
    manaCost := ManaCost.ofColor .red
    types := #[.instant] }

private def ctSorceryCard : CardDef :=
  { name := "Divination Witness"
    manaCost := ManaCost.ofGenericAndColor 2 .blue
    types := #[.sorcery] }

private def ctPrepareSubFace : SubFace :=
  { kind := .prepare
    name := "Prepared Bolt Witness"
    manaCost := ManaCost.ofColor .red
    types := #[.instant] }

private def ctArtifactCreatureTokenCard : CardDef :=
  { name := "Construct"
    types := #[.artifact, .creature]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    isToken := true }

private def ctMkObj (id : Nat) (card : CardDef) (z : Zone) (ctrl : PlayerId := ⟨0⟩)
    (isCopy : Bool := false) : GameObject :=
  { id := ⟨id⟩, printed := card, owner := ctrl, controller := some ctrl, zone := z,
    isCopy := isCopy }

private def ctMkGame (objs : Array GameObject) (ix : StateIndex)
    (stk : Array StackEntry := #[])
    (effs : Array (EffectId × ContinuousEffect) := #[])
    (batch? : Option (BatchId × Option EventCause) := none) : Game :=
  { players := #[{ id := ⟨0⟩, name := "Alice", life := 20 }, { id := ⟨1⟩, name := "Bob", life := 20 }]
    objects := objs
    stack := stk
    activeEffects := effs
    nextObjectId := objs.size + 1
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .precombatMain
    currentBatch := batch?
    stateIndex := ix }

private theorem ctMkGame_bf_mem_ct (objs : Array GameObject) (ix : StateIndex)
    (stk : Array StackEntry) (effs : Array (EffectId × ContinuousEffect))
    (batch? : Option (BatchId × Option EventCause))
    (hcnt : ix.objCount = objs.size) (x : GameObject)
    (hx : x ∈ (ctMkGame objs ix stk effs batch?).battlefield) :
    x ∈ objs := by
  unfold Game.battlefield Game.zoneObjects at hx
  rw [Array.mem_filter] at hx
  have hx1 := hx.1
  have hcntEq : ((ctMkGame objs ix stk effs batch?).stateIndex.objCount ==
      (ctMkGame objs ix stk effs batch?).objects.size) = true := beq_iff_eq.mpr hcnt
  simp +zetaHave only [hcntEq, ↓reduceIte, StateIndex.zoneIds?, Array.mem_filterMap] at hx1
  rcases hx1 with ⟨id, _, hfind⟩
  cases hfo : (ctMkGame objs ix stk effs batch?).findObject? id with
  | none => rw [hfo] at hfind; cases hfind
  | some o =>
    rw [hfo] at hfind
    cases hz : (o.zone.kind == .battlefield) <;> simp [hz] at hfind
    subst hfind
    unfold Game.findObject? at hfo
    cases hidx : (ctMkGame objs ix stk effs batch?).findObjectIdx? id with
    | none => rw [hidx] at hfo; cases hfo
    | some i =>
      rw [hidx] at hfo
      exact Array.mem_of_getElem? hfo

private theorem ctMkGame_cmd_empty_ct (objs : Array GameObject) (ix : StateIndex)
    (stk : Array StackEntry) (effs : Array (EffectId × ContinuousEffect))
    (batch? : Option (BatchId × Option EventCause))
    (hcnt : ix.objCount = objs.size) (hcmd : ix.commandIds = #[]) :
    (ctMkGame objs ix stk effs batch?).zoneObjects .command = #[] := by
  unfold Game.zoneObjects
  have hcntEq : ((ctMkGame objs ix stk effs batch?).stateIndex.objCount ==
      (ctMkGame objs ix stk effs batch?).objects.size) = true := beq_iff_eq.mpr hcnt
  simp only [hcntEq, ↓reduceIte]
  change ix.commandIds.filterMap _ = #[]
  rw [hcmd]; rfl

private theorem ctMkGame_bf_empty_ct (objs : Array GameObject) (ix : StateIndex)
    (stk : Array StackEntry) (effs : Array (EffectId × ContinuousEffect))
    (batch? : Option (BatchId × Option EventCause))
    (hcnt : ix.objCount = objs.size) (hbf : ix.battlefieldIds = #[]) :
    (ctMkGame objs ix stk effs batch?).battlefield = #[] := by
  unfold Game.battlefield Game.zoneObjects
  have hcntEq : ((ctMkGame objs ix stk effs batch?).stateIndex.objCount ==
      (ctMkGame objs ix stk effs batch?).objects.size) = true := beq_iff_eq.mpr hcnt
  simp only [hcntEq, ↓reduceIte]
  change (ix.battlefieldIds.filterMap _).filter _ = #[]
  rw [hbf]; rfl

private theorem ctMkGame_findObjectIdx?_none_ct (objs : Array GameObject) (ix : StateIndex)
    (stk : Array StackEntry) (effs : Array (EffectId × ContinuousEffect))
    (batch? : Option (BatchId × Option EventCause)) (id : ObjectId)
    (hcnt : ix.objCount = objs.size) (hnone : ix.findObjIdx? id = none) :
    (ctMkGame objs ix stk effs batch?).findObjectIdx? id = none := by
  unfold Game.findObjectIdx?
  dsimp only [ctMkGame]
  simp only [beq_iff_eq.mpr hcnt, ↓reduceIte, hnone]

private theorem ctMkGame_findObject?_some_ct (objs : Array GameObject) (ix : StateIndex)
    (stk : Array StackEntry) (effs : Array (EffectId × ContinuousEffect))
    (batch? : Option (BatchId × Option EventCause)) (id : ObjectId) (i : Nat) (o : GameObject)
    (hcnt : ix.objCount = objs.size) (hidx : ix.findObjIdx? id = some i)
    (hget : objs[i]? = some o) (hid : o.id = id) :
    (ctMkGame objs ix stk effs batch?).findObject? id = some o := by
  have hi : i < objs.size := by
    cases h : decide (i < objs.size) with
    | true => exact of_decide_eq_true h
    | false =>
      have hge : objs.size ≤ i := Nat.le_of_not_lt (of_decide_eq_false h)
      rw [Array.getElem?_eq_none hge] at hget
      cases hget
  have hgetEq : objs[i]'hi = o := Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans hget)
  unfold Game.findObject? Game.findObjectIdx?
  dsimp only [ctMkGame]
  simp only [beq_iff_eq.mpr hcnt, ↓reduceIte, hidx, hi, ↓reduceDIte, hgetEq, hid, beq_self_eq_true, hget]

private theorem staticAbilities_nonBf_clean_empty_ct (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hnonBf : o.isOnBattlefield = false)
    (hcnts : o.status.counters = #[])
    (hmask : isFaceDownMasked o = false)
    (hbcStat : (g.baseCard o).staticAbilities = #[])
    (hbcKw : (g.baseCard o).keywords = #[])
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.staticAbilities o = #[] := by
  have hls : g.layerSummary = {} := by unfold layerSummary; simp [heff]
  have hsc : ∀ (isStackAb : Bool),
      let sc := scanLayer6Board g {} #[] #[] .statics o isStackAb
      sc.hasBoardStaticGrant = false ∧ sc.hasBoardStripOrGrant = false ∧
      sc.hasBoardAnyL6 = false ∧ sc.hasBoardKwL6 = false := by
    intro isStackAb
    unfold scanLayer6Board
    cases isStackAb <;> simp [hnonBf]
  unfold staticAbilities evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
  simp only [hlki, Bool.false_eq_true, ↓reduceIte]
  have hprepPending : (evalLayer6Prepare g .statics (some (fun need m x => evalLayer6Aux g need m 1 x)) o (g.baseCard o)).pending = #[] := by
    unfold evalLayer6Prepare evalLayer6PrepareCore
    have h1 := hsc (isStackAbilityObj o)
    simp only [hbf, hcmd, hnonBf, hls, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hbcStat,
      Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    unfold evalLayer6SelfPending
    simp [hnonBf, hcnts]
  have hprepMasked : (evalLayer6Prepare g .statics (some (fun need m x => evalLayer6Aux g need m 1 x)) o (g.baseCard o)).isMaskedOrStripped = false := by
    unfold evalLayer6Prepare evalLayer6PrepareCore
    simp only [hbf, hcmd, hnonBf, hls, hmask, Bool.false_and, Bool.and_false, Bool.or_false]
  have hprepStat : (evalLayer6Prepare g .statics (some (fun need m x => evalLayer6Aux g need m 1 x)) o (g.baseCard o)).mappedOwnStatics = #[] := by
    unfold evalLayer6Prepare evalLayer6PrepareCore
    simp [hbcStat]
  have hfinStat : ∀ (trackKw : Bool) (oTcs : Array TextChange) (ilm : Array ActivatedAbility)
      (ps? : Option (GameObject → Array StaticAbility)) (st : Layer6State),
      (finalizeLayer6State g .statics trackKw o (g.baseCard o) oTcs ilm ps? st).staticsWithTs = st.staticsWithTs := by
    intro trackKw oTcs ilm ps? st
    unfold finalizeLayer6State
    simp only [hnonBf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split <;> rfl
  unfold runLayer6Entries
  rw [hprepPending]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  rw [hfinStat, hprepMasked]
  unfold mkLayer6InitState
  simp only [hprepStat, hbcKw, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Array.isEmpty_empty, Bool.or_true]
  split <;> exact Array.map_empty

private theorem spellCantBeCopied_nonBf_clean_false_ct (g : Game) (o : GameObject)
    (hnoAb : o.abilityCantBeCopied = false)
    (hlki : o.isLkiSnapshot = false)
    (hnonBf : o.isOnBattlefield = false)
    (hcnts : o.status.counters = #[])
    (hmask : isFaceDownMasked o = false)
    (hbcStat : (g.baseCard o).staticAbilities = #[])
    (hbcKw : (g.baseCard o).keywords = #[])
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.spellCantBeCopied o = false := by
  unfold spellCantBeCopied
  rw [hnoAb, staticAbilities_nonBf_clean_empty_ct g o hlki hnonBf hcnts hmask hbcStat hbcKw hbf hcmd heff,
    ← Array.any_toList]
  rfl

/-- Witness 1 (CR 205.2a): All 15 card types are represented, distinct, parse through
`CardType.ofOracle?` and `Parser.parseTypeLine` (including multi-type `"Artifact Creature"` and
`"Kindred Instant"`), while supertypes and legacy `"Tribal"` are rejected. -/
theorem concrete_cr205_2a_all_fifteen_card_types_witness :
    CardType.all.length = 15 ∧
    (∀ t ∈ CardType.all,
      CardType.ofOracle? t.englishName = some t ∧
      CardType.ofOracle? t.pluralName = some t ∧
      Parser.parseTypeLine t.englishName = .ok (#[], #[t], #[])) ∧
    Parser.parseTypeLine "Artifact Creature" = .ok (#[], #[.artifact, .creature], #[]) ∧
    Parser.parseTypeLine "Kindred Instant" = .ok (#[], #[.kindred, .instant], #[]) ∧
    CardType.ofOracle? "Tribal" = none ∧
    (Parser.parseTypeLine "Legendary").isOk = false := by
  have hTribal : CardType.ofOracle? "Tribal" = none := by
    have h := (CardType.ofOracle?_nonCardType_none).2.2.2.2.2.1
    unfold CardType.ofOracle? at h ⊢
    rw [str_map_toLower_eq_ct "Tribal" "tribal" (by decide)]
    rw [str_map_toLower_eq_ct "tribal" "tribal" (by decide)] at h
    exact h
  refine ⟨CardType.all_length,
    fun t _ => ⟨CardType.ofOracle?_englishName t, CardType.ofOracle?_pluralName t,
      Parser.parseTypeLine_single_cardType t⟩,
    Parser.parseTypeLine_multi_cardTypes .artifact .creature,
    Parser.parseTypeLine_multi_cardTypes .kindred .instant,
    hTribal,
    Parser.parseTypeLine_supertype_only_error .legendary⟩

/-- Witness 2 (CR 205.2b): Concrete game with a printed Artifact Creature, an Artifact animated
into an Artifact Creature via an active Layer-4 `.types` effect, a plain Artifact, a plain
Creature, and a stack Artifact Creature spell — verifying `Game.types`, `isArtifact`, `isCreature`,
`EvalExpr.evalObjectPred` (`.hasType`, `.cardTypeCount .ge 2`), `Game.satisfiesGroupConstraint`
(`.shareCharacteristic .cardType` and `.minCardTypes 2`), `Game.matchesProtectionQuality`,
`Game.restrictionAllowsProposed`, and `Game.evalCastFilter`! -/
theorem concrete_cr205_2b_multi_type_printed_and_layer4_witness :
    let oAc := ctMkObj 1 ctArtifactCreatureCard .battlefield ⟨0⟩
    let oAnim := ctMkObj 2 ctPlainArtifactCard .battlefield ⟨0⟩
    let oArt := ctMkObj 3 ctPlainArtifactCard .battlefield ⟨1⟩
    let oCre := ctMkObj 4 ctPlainCreatureCard .battlefield ⟨1⟩
    let oSpell := ctMkObj 5 ctArtifactCreatureCard .stack ⟨0⟩
    let objs := #[oAc, oAnim, oArt, oCre, oSpell]
    let ix : StateIndex :=
      { objCount := 5
        objSlots := #[0, 1, 2, 3, 4, 5]
        battlefieldIds := #[⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
        stackIds := #[⟨5⟩] }
    let gClean := ctMkGame objs ix
    let gAnim := ctMkGame objs ix #[] #[(⟨1⟩, .layered (.objects #[oAnim.id])
      (.types .add #[.creature] #[] #[] #[] #[] #[] false false) .untilEndOfTurn)]
    let env : EvalEnv := { controller := ⟨0⟩ }
    let prop : ProposedSpell := {
      caster := ⟨0⟩, kind := .spell, spellId := oSpell.id, original := oSpell, cost := ManaCost.ofGeneric 7 }
    -- Printed Artifact Creature has both card types
    gClean.isArtifact oAc = true ∧
    gClean.isCreature oAc = true ∧
    -- Animated Artifact gains Creature in Layer 4 while retaining Artifact
    gAnim.isArtifact oAnim = true ∧
    gAnim.isCreature oAnim = true ∧
    -- EvalExpr predicates: both card types AND cardTypeCount ≥ 2
    EvalExpr.evalObjectPred gClean env (.live oAc) (.hasType .artifact) = true ∧
    EvalExpr.evalObjectPred gClean env (.live oAc) (.hasType .creature) = true ∧
    EvalExpr.evalObjectPred gClean env (.live oAc) (.cardTypeCount .ge 2) = true ∧
    EvalExpr.evalObjectPred gAnim env (.live oAnim) (.hasType .artifact) = true ∧
    EvalExpr.evalObjectPred gAnim env (.live oAnim) (.hasType .creature) = true ∧
    EvalExpr.evalObjectPred gAnim env (.live oAnim) (.cardTypeCount .ge 2) = true ∧
    -- Group constraints: oAc shares a card type with plain artifact AND with plain creature,
    -- whereas plain artifact and plain creature do not share a card type, and oAc alone satisfies minCardTypes 2
    gClean.satisfiesGroupConstraint ⟨0⟩ none (.shareCharacteristic .cardType) #[.permanent oAc.id, .permanent oArt.id] false = true ∧
    gClean.satisfiesGroupConstraint ⟨0⟩ none (.shareCharacteristic .cardType) #[.permanent oAc.id, .permanent oCre.id] false = true ∧
    gClean.satisfiesGroupConstraint ⟨0⟩ none (.shareCharacteristic .cardType) #[.permanent oArt.id, .permanent oCre.id] false = false ∧
    gClean.satisfiesGroupConstraint ⟨0⟩ none (.minCardTypes 2) #[.permanent oAc.id] false = true ∧
    -- Protection: oAc matches BOTH protection from artifacts and protection from creatures
    gClean.matchesProtectionQuality oCre oAc (.cardType .artifact) = true ∧
    gClean.matchesProtectionQuality oCre oAc (.cardType .creature) = true ∧
    -- Mana spending restriction & cast filter: oSpell satisfies BOTH artifact-spell and creature-spell criteria
    gClean.restrictionAllowsProposed (some (.onlyForSpells (.hasType .artifact) #[])) prop = true ∧
    gClean.restrictionAllowsProposed (some (.onlyForSpells (.hasType .creature) #[])) prop = true ∧
    gClean.evalCastFilter env oSpell (.all #[.hasType .artifact, .isKind .spell]) = true ∧
    gClean.evalCastFilter env oSpell (.all #[.hasType .creature, .isKind .spell]) = true := by
  intro oAc oAnim oArt oCre oSpell objs ix gClean gAnim env prop
  have hcmdClean : gClean.zoneObjects .command = #[] := ctMkGame_cmd_empty_ct objs ix #[] #[] none rfl rfl
  have hcmdAnim : gAnim.zoneObjects .command = #[] := ctMkGame_cmd_empty_ct objs ix #[] _ none rfl rfl
  have hbfClean : ∀ src ∈ gClean.battlefield,
      (gClean.fastBaseCard false src).staticAbilities = #[] ∧
      (gClean.fastBaseCard false src).hasSimpleKeyword (.mechanic .livingMetal) = false := by
    intro src hsrc
    have hm := ctMkGame_bf_mem_ct objs ix #[] #[] none rfl src hsrc
    simp only [objs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by unfold fastBaseCard; rfl, by unfold fastBaseCard CardDef.hasSimpleKeyword KeywordAbility.hasSimple; rw [Array.contains, ← Array.any_toList]; rfl⟩
  have hbfAnim : ∀ src ∈ gAnim.battlefield,
      (gAnim.fastBaseCard false src).staticAbilities = #[] ∧
      (gAnim.fastBaseCard false src).hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      (gAnim.fastBaseCard false src).keywords.any (fun | .reconfigure _ => true | _ => false) = false := by
    intro src hsrc
    have hm := ctMkGame_bf_mem_ct objs ix #[] _ none rfl src hsrc
    simp only [objs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by unfold fastBaseCard; rfl,
             by unfold fastBaseCard CardDef.hasSimpleKeyword KeywordAbility.hasSimple; rw [Array.contains, ← Array.any_toList]; rfl,
             by unfold fastBaseCard; rw [← Array.any_toList]; rfl⟩
  have hnoProtCard : ∀ (c : CardDef), c.keywords = #[] → c.staticAbilities = #[] →
      c.hasProtectionFromChosenCardType = false := by
    intro c hk hs
    unfold CardDef.hasProtectionFromChosenCardType
    rw [hk, hs, Array.contains, ← Array.any_toList, ← Array.any_toList]
    rfl
  have hnoSimpleKw : ∀ (c : CardDef) (k : SimpleKeyword), c.keywords = #[] →
      c.hasSimpleKeyword k = false := by
    intro c k hk
    unfold CardDef.hasSimpleKeyword KeywordAbility.hasSimple
    rw [hk, Array.contains, ← Array.any_toList]
    rfl
  have htyAc : gClean.types oAc = #[.artifact, .creature] :=
    types_clean_battlefield_eq gClean oAc rfl rfl rfl
      (by unfold isReconfiguredAttached; rfl) rfl hbfClean (by rw [hcmdClean]; simp)
      rfl rfl (hnoProtCard _ rfl rfl) rfl rfl (hnoSimpleKw _ _ rfl)
  have htyArt : gClean.types oArt = #[.artifact] :=
    types_clean_battlefield_eq gClean oArt rfl rfl rfl
      (by unfold isReconfiguredAttached; rfl) rfl hbfClean (by rw [hcmdClean]; simp)
      rfl rfl (hnoProtCard _ rfl rfl) rfl rfl (hnoSimpleKw _ _ rfl)
  have htyCre : gClean.types oCre = #[.creature] :=
    types_clean_battlefield_eq gClean oCre rfl rfl rfl
      (by unfold isReconfiguredAttached; rfl) rfl hbfClean (by rw [hcmdClean]; simp)
      rfl rfl (hnoProtCard _ rfl rfl) rfl rfl (hnoSimpleKw _ _ rfl)
  have htySpell : gClean.types oSpell = #[.artifact, .creature] := by
    have hbcSp : gClean.baseCard oSpell = ctArtifactCreatureCard := by
      unfold baseCard copiableValues unmaskedCopiableValues isFaceDownMasked isFaceDownExiled
      rfl
    have hnp : gClean.nonBfPeerAddedNonCreatureTypes oSpell ctArtifactCreatureCard.types = #[] :=
      nonBfPeerAddedNonCreatureTypes_empty_of_clean_ct gClean oSpell ctArtifactCreatureCard.types (by
        intro x hx
        have hm := ctMkGame_bf_mem_ct objs ix #[] #[] none rfl x hx
        simp only [objs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;>
          (unfold baseCard copiableValues unmaskedCopiableValues isFaceDownMasked isFaceDownExiled; rfl))
    exact (types_clean_nonBattlefield_eq gClean oSpell rfl rfl rfl (by rw [hbcSp]; rfl) (by rw [hbcSp]; exact hnp)).trans (by rw [hbcSp]; rfl)
  have hAnimBoth : gAnim.isArtifact oAnim = true ∧ gAnim.isCreature oAnim = true :=
    types_activeEffect_add_creature_to_artifact gAnim oAnim ⟨1⟩ .untilEndOfTurn
      rfl rfl rfl (by unfold isReconfiguredAttached; rfl) rfl rfl
      (by unfold effectPhasingAllows; rfl) rfl rfl (hnoProtCard _ rfl rfl) rfl rfl
      (hnoSimpleKw _ _ rfl)
      (by rw [← Array.any_toList]; rfl)
      (hnoSimpleKw _ _ rfl)
      (by unfold isLegendaryRingBearer; rw [← Array.any_toList]; rfl)
      hbfAnim (by rw [hcmdAnim]; simp) (by simp [oAnim, ctMkObj, ctPlainArtifactCard])
  have hfindAc : gClean.findObject? oAc.id = some oAc :=
    ctMkGame_findObject?_some_ct objs ix #[] #[] none oAc.id 0 oAc rfl (by decide) rfl rfl
  have hfindArt : gClean.findObject? oArt.id = some oArt :=
    ctMkGame_findObject?_some_ct objs ix #[] #[] none oArt.id 2 oArt rfl (by decide) rfl rfl
  have hfindCre : gClean.findObject? oCre.id = some oCre :=
    ctMkGame_findObject?_some_ct objs ix #[] #[] none oCre.id 3 oCre rfl (by decide) rfl rfl
  have hfindSp : gClean.findObject? oSpell.id = some oSpell :=
    ctMkGame_findObject?_some_ct objs ix #[] #[] none oSpell.id 4 oSpell rfl (by decide) rfl rfl
  have hAcArt : .artifact ∈ gClean.types oAc := by rw [htyAc]; simp
  have hAcCre : .creature ∈ gClean.types oAc := by rw [htyAc]; simp
  have hAnimArt : .artifact ∈ gAnim.types oAnim := (hasType_iff gAnim oAnim .artifact).mp hAnimBoth.1
  have hAnimCre : .creature ∈ gAnim.types oAnim := (hasType_iff gAnim oAnim .creature).mp hAnimBoth.2
  have hSpArt : .artifact ∈ gClean.types oSpell := by rw [htySpell]; simp
  have hSpCre : .creature ∈ gClean.types oSpell := by rw [htySpell]; simp
  have hSpNl : gClean.isLand oSpell = false := by
    unfold isLand hasType; rw [htySpell, Array.contains, ← Array.any_toList]; decide
  have hEvAc := EvalExpr.evalObjectPredWith_multi_type_satisfies_both EvalExpr.fullOps gClean env oAc .artifact .creature {} hAcArt hAcCre
  have hEvAnim := EvalExpr.evalObjectPredWith_multi_type_satisfies_both EvalExpr.fullOps gAnim env oAnim .artifact .creature {} hAnimArt hAnimCre
  have hRestr := restrictionAllowsProposed_onlyForSpells_multi_type_both gClean prop oSpell .artifact .creature #[] #[] rfl hfindSp hSpArt hSpCre
  have hCast := evalCastFilter_artifactCreature_matches_both_spell_filters gClean env oSpell hSpArt hSpCre hSpNl
  refine ⟨(hasType_iff gClean oAc .artifact).mpr hAcArt,
    (hasType_iff gClean oAc .creature).mpr hAcCre,
    hAnimBoth.1, hAnimBoth.2,
    hEvAc.1, hEvAc.2.1,
    EvalExpr.evalObjectPredWith_cardTypeCount_ge_two_of_distinct EvalExpr.fullOps gClean env oAc .artifact .creature {} (by decide) hAcArt hAcCre,
    hEvAnim.1, hEvAnim.2.1,
    EvalExpr.evalObjectPredWith_cardTypeCount_ge_two_of_distinct EvalExpr.fullOps gAnim env oAnim .artifact .creature {} (by decide) hAnimArt hAnimCre,
    (satisfiesGroupConstraint_shareCardType_pair_iff gClean ⟨0⟩ none oAc.id oArt.id oAc oArt hfindAc hfindArt).mpr ⟨.artifact, hAcArt, by rw [htyArt]; simp⟩,
    (satisfiesGroupConstraint_shareCardType_pair_iff gClean ⟨0⟩ none oAc.id oCre.id oAc oCre hfindAc hfindCre).mpr ⟨.creature, hAcCre, by rw [htyCre]; simp⟩,
    ?_,
    satisfiesGroupConstraint_minCardTypes_single_multi gClean ⟨0⟩ none oAc.id oAc .artifact .creature hfindAc htyAc (by decide),
    by rw [matchesProtectionQuality_cardType]; exact (hasType_iff gClean oAc .artifact).mpr hAcArt,
    by rw [matchesProtectionQuality_cardType]; exact (hasType_iff gClean oAc .creature).mpr hAcCre,
    hRestr.1, hRestr.2, hCast.1, hCast.2⟩
  cases hsh : gClean.satisfiesGroupConstraint ⟨0⟩ none (.shareCharacteristic .cardType) #[.permanent oArt.id, .permanent oCre.id] false with
  | false => rfl
  | true =>
    obtain ⟨t, ht1, ht2⟩ := (satisfiesGroupConstraint_shareCardType_pair_iff gClean ⟨0⟩ none oArt.id oCre.id oArt oCre hfindArt hfindCre).mp hsh
    rw [htyArt] at ht1; rw [htyCre] at ht2
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ht1 ht2
    rw [ht1] at ht2; cases ht2

/-- Witness 3 (CR 205.2c — Tokens): End-to-end `createOneTokenCommit` on a concrete open-batch
game creates both a predefined Treasure artifact token and a multi-type Artifact Creature token;
both are NOT cards (`isToken = true`, `isDiscardableCard = false`, `viewIsCard = false`,
`.isKind .card = false`), yet carry their exact live `Game.types` (`#[.artifact]` and
`#[.artifact, .creature]`) and satisfy `EvalExpr.evalObjectPred ... (.hasType ...) = true`. -/
theorem concrete_cr205_2c_tokens_witness :
    let g0 := ctMkGame #[] {} #[] #[] (some (⟨1⟩, none))
    let treasObj := ctMkObj 1 (predefinedTokenPrinted .treasure) .battlefield ⟨0⟩
    let constrObj := ctMkObj 1 ctArtifactCreatureTokenCard .battlefield ⟨0⟩
    let resT := createOneTokenCommit g0 ⟨0⟩ (predefinedTokenPrinted .treasure) ⟨1⟩ { candidate := treasObj } false
    let resC := createOneTokenCommit g0 ⟨0⟩ ctArtifactCreatureTokenCard ⟨1⟩ { candidate := constrObj } false
    let env : EvalEnv := { controller := ⟨0⟩ }
    (∃ tok : GameObject,
      resT.1.findObject? ⟨1⟩ = some tok ∧ resT.2 = tok ∧
      tok.zone = .battlefield ∧ tok.printed.isToken = true ∧
      resT.1.types tok = #[.artifact] ∧
      EvalExpr.evalObjectPred resT.1 env (.live tok) (.hasType .artifact) = true ∧
      isDiscardableCard tok = false ∧
      EvalExpr.viewIsCard resT.1 (.live tok) = false ∧
      EvalExpr.evalObjectPred resT.1 env (.live tok) (.isKind .card) = false) ∧
    (∃ tok : GameObject,
      resC.1.findObject? ⟨1⟩ = some tok ∧ resC.2 = tok ∧
      tok.zone = .battlefield ∧ tok.printed.isToken = true ∧
      resC.1.types tok = #[.artifact, .creature] ∧
      EvalExpr.evalObjectPred resC.1 env (.live tok) (.hasType .artifact) = true ∧
      EvalExpr.evalObjectPred resC.1 env (.live tok) (.hasType .creature) = true ∧
      isDiscardableCard tok = false ∧
      EvalExpr.viewIsCard resC.1 (.live tok) = false ∧
      EvalExpr.evalObjectPred resC.1 env (.live tok) (.isKind .card) = false) := by
  intro g0 treasObj constrObj resT resC env
  have hcnt : g0.stateIndex.objCount = g0.objects.size := rfl
  have hfr : g0.findObjectIdx? ⟨1⟩ = none :=
    ctMkGame_findObjectIdx?_none_ct #[] {} #[] #[] (some (⟨1⟩, none)) ⟨1⟩ rfl (by decide)
  have hnoProtCard : ∀ (c : CardDef), c.keywords = #[] → c.staticAbilities = #[] →
      c.hasProtectionFromChosenCardType = false := by
    intro c hk hs
    unfold CardDef.hasProtectionFromChosenCardType
    rw [hk, hs, Array.contains, ← Array.any_toList, ← Array.any_toList]; rfl
  have hnoSimpleKw : ∀ (c : CardDef) (k : SimpleKeyword), c.keywords = #[] →
      c.hasSimpleKeyword k = false := by
    intro c k hk
    unfold CardDef.hasSimpleKeyword KeywordAbility.hasSimple
    rw [hk, Array.contains, ← Array.any_toList]; rfl
  have hobjsEmpty : ∀ src ∈ g0.objects,
      src.status.faceDown = false ∧ src.printed.isRoomCard = false ∧
      src.printed.staticAbilities = #[] ∧
      src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false := by
    intro src hsrc; simp [g0, ctMkGame] at hsrc
  constructor
  · rcases createOneTokenCommit_clean_live_types_notCard g0 ⟨0⟩ (predefinedTokenPrinted .treasure)
        ⟨1⟩ treasObj ⟨1⟩ none env rfl rfl rfl hcnt hfr rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hnoProtCard _ rfl rfl) rfl rfl (hnoSimpleKw _ _ rfl) hobjsEmpty with
      ⟨tok, hf, hr, hz, htok, hty, hdisc, hvc, hnotc, hhas⟩
    exact ⟨tok, hf, hr, hz, htok, hty,
      hhas .artifact (by simp [treasObj, ctMkObj, predefinedTokenPrinted, treasureToken]),
      hdisc, hvc, hnotc⟩
  · rcases createOneTokenCommit_clean_live_types_notCard g0 ⟨0⟩ ctArtifactCreatureTokenCard
        ⟨1⟩ constrObj ⟨1⟩ none env rfl rfl rfl hcnt hfr rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hnoProtCard _ rfl rfl) rfl rfl (hnoSimpleKw _ _ rfl) hobjsEmpty with
      ⟨tok, hf, hr, hz, htok, hty, hdisc, hvc, hnotc, hhas⟩
    exact ⟨tok, hf, hr, hz, htok, hty,
      hhas .artifact (by simp [constrObj, ctMkObj, ctArtifactCreatureTokenCard]),
      hhas .creature (by simp [constrObj, ctMkObj, ctArtifactCreatureTokenCard]),
      hdisc, hvc, hnotc⟩

/-- Witness 4 (CR 205.2c — Copies of Spells): End-to-end `Game.copyStackSpellWithId` on a
concrete open-batch game copies both an Instant spell and a multi-type Artifact Creature spell,
producing stack copies that are NOT cards (`isCopy = true`, `isDiscardableCard = false`,
`viewIsCard = false`, `.isKind .card = false`) yet carry every copied card type in live
`Game.types` and satisfy `EvalExpr.evalObjectPred ... (.hasType ...) = true`! -/
theorem concrete_cr205_2c_spell_copy_witness :
    let origInst := ctMkObj 1 ctInstantCard .stack ⟨0⟩
    let origAc := ctMkObj 2 ctArtifactCreatureCard .stack ⟨0⟩
    let ix : StateIndex :=
      { objCount := 2
        objSlots := #[0, 1, 2]
        stackIds := #[⟨1⟩, ⟨2⟩] }
    let g0 := ctMkGame #[origInst, origAc] ix
      #[{ objectId := origInst.id, controller := ⟨0⟩, targets := #[] },
        { objectId := origAc.id, controller := ⟨0⟩, targets := #[] }]
      #[] (some (⟨1⟩, none))
    let resInst := g0.copyStackSpellWithId origInst ⟨0⟩ none false none #[]
    let resAc := g0.copyStackSpellWithId origAc ⟨0⟩ none false none #[]
    let env : EvalEnv := { controller := ⟨0⟩ }
    resInst.2 = some ⟨3⟩ ∧ resAc.2 = some ⟨3⟩ ∧
    (∃ c : GameObject,
      resInst.1.findObject? ⟨3⟩ = some c ∧ c.zone = .stack ∧ c.isCopy = true ∧
      .instant ∈ resInst.1.types c ∧
      EvalExpr.evalObjectPred resInst.1 env (.live c) (.hasType .instant) = true ∧
      isDiscardableCard c = false ∧
      EvalExpr.viewIsCard resInst.1 (.live c) = false ∧
      EvalExpr.evalObjectPred resInst.1 env (.live c) (.isKind .card) = false) ∧
    (∃ c : GameObject,
      resAc.1.findObject? ⟨3⟩ = some c ∧ c.zone = .stack ∧ c.isCopy = true ∧
      .artifact ∈ resAc.1.types c ∧ .creature ∈ resAc.1.types c ∧
      EvalExpr.evalObjectPred resAc.1 env (.live c) (.hasType .artifact) = true ∧
      EvalExpr.evalObjectPred resAc.1 env (.live c) (.hasType .creature) = true ∧
      isDiscardableCard c = false ∧
      EvalExpr.viewIsCard resAc.1 (.live c) = false ∧
      EvalExpr.evalObjectPred resAc.1 env (.live c) (.isKind .card) = false) := by
  intro origInst origAc ix g0 resInst resAc env
  have hcnt : g0.stateIndex.objCount = g0.objects.size := rfl
  have hliv : g0.stillInGame ⟨0⟩ = true := rfl
  have hfr : g0.findObjectIdx? ⟨3⟩ = none :=
    ctMkGame_findObjectIdx?_none_ct #[origInst, origAc] ix _ #[] (some (⟨1⟩, none)) ⟨3⟩ rfl (by decide)
  have hnoBf : g0.battlefield = #[] :=
    ctMkGame_bf_empty_ct #[origInst, origAc] ix _ #[] (some (⟨1⟩, none)) rfl rfl
  have hnoCmd : g0.zoneObjects .command = #[] :=
    ctMkGame_cmd_empty_ct #[origInst, origAc] ix _ #[] (some (⟨1⟩, none)) rfl rfl
  have hcv1 : g0.copiableValues origInst = ctInstantCard := by
    unfold copiableValues unmaskedCopiableValues isFaceDownMasked isFaceDownExiled; rfl
  have hcv2 : g0.copiableValues origAc = ctArtifactCreatureCard := by
    unfold copiableValues unmaskedCopiableValues isFaceDownMasked isFaceDownExiled; rfl
  have hbc1 : g0.baseCard origInst = ctInstantCard := by
    unfold baseCard; rw [hcv1]; rfl
  have hbc2 : g0.baseCard origAc = ctArtifactCreatureCard := by
    unfold baseCard; rw [hcv2]; rfl
  have hcopInst : g0.spellCantBeCopied origInst = false :=
    spellCantBeCopied_nonBf_clean_false_ct g0 origInst rfl rfl rfl rfl rfl
      (by rw [hbc1]; rfl) (by rw [hbc1]; rfl) hnoBf hnoCmd rfl
  have hcopAc : g0.spellCantBeCopied origAc = false :=
    spellCantBeCopied_nonBf_clean_false_ct g0 origAc rfl rfl rfl rfl rfl
      (by rw [hbc2]; rfl) (by rw [hbc2]; rfl) hnoBf hnoCmd rfl
  have hfind1 : g0.findObject? origInst.id = some origInst :=
    ctMkGame_findObject?_some_ct #[origInst, origAc] ix _ #[] (some (⟨1⟩, none)) origInst.id 0 origInst rfl (by decide) rfl rfl
  have hfind2 : g0.findObject? origAc.id = some origAc :=
    ctMkGame_findObject?_some_ct #[origInst, origAc] ix _ #[] (some (⟨1⟩, none)) origAc.id 1 origAc rfl (by decide) rfl rfl
  have hnoFd1 : ((g0.findObject? origInst.id).filter (·.zone == .stack)).any (·.status.faceDown) = false := by
    rw [hfind1]; rfl
  have hnoFd2 : ((g0.findObject? origAc.id).filter (·.zone == .stack)).any (·.status.faceDown) = false := by
    rw [hfind2]; rfl
  have hbfClean : ∀ x ∈ g0.objects, x.zone = .battlefield →
      x.isLkiSnapshot = false ∧ x.status.faceDown = false ∧
      x.printed.isRoomCard = false ∧ x.printed.staticAbilities = #[] := by
    intro x hx hxz
    simp only [g0, ctMkGame, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> cases hxz
  have h1 := copyStackSpellWithId_clean_live_types_notCard g0 origInst ⟨0⟩ none false #[] ⟨1⟩ none env
    rfl rfl rfl hcnt hliv hcopInst rfl hnoFd1 hfr (by rw [hcv1]; rfl) hbfClean
  have h2 := copyStackSpellWithId_clean_live_types_notCard g0 origAc ⟨0⟩ none false #[] ⟨1⟩ none env
    rfl rfl rfl hcnt hliv hcopAc rfl hnoFd2 hfr (by rw [hcv2]; rfl) hbfClean
  rcases h1 with ⟨hc1, c1, hf1, hz1, hcp1, _, hty1, _, hdisc1, hvc1, hnotc1⟩
  rcases h2 with ⟨hc2, c2, hf2, hz2, hcp2, _, hty2, _, hdisc2, hvc2, hnotc2⟩
  have hi1 := hty1 .instant (by rw [hcv1]; simp [ctInstantCard])
  have ha2 := hty2 .artifact (by rw [hcv2]; simp [ctArtifactCreatureCard])
  have hc2' := hty2 .creature (by rw [hcv2]; simp [ctArtifactCreatureCard])
  exact ⟨hc1, hc2,
    ⟨c1, hf1, hz1, hcp1, hi1.1, hi1.2, hdisc1, hvc1, hnotc1⟩,
    ⟨c2, hf2, hz2, hcp2, ha2.1, hc2'.1, ha2.2, hc2'.2, hdisc2, hvc2, hnotc2⟩⟩

/-- Witness 5 (CR 205.2c — Copies of Cards): End-to-end `Game.copySingleStackOrCardCollecting`
(CR 707.12 exiled Sorcery card copy) and `Game.createPreparedCopy` (CR 723 exiled Instant
prepare copy) on a concrete open-batch game create non-card, non-token copies (`isCopy = true`,
`printed.isToken = false`, `isDiscardableCard = false`, `viewIsCard = false`, `.isKind .card = false`)
whose live `Game.types` equal `#[.sorcery]` and `#[.instant]` and which satisfy
`EvalExpr.evalObjectPred ... (.hasType ...) = true`! -/
theorem concrete_cr205_2c_card_copy_witness :
    let origExSorc := ctMkObj 1 ctSorceryCard .exile ⟨0⟩
    let hostPerm := ctMkObj 2 ctPlainCreatureCard .battlefield ⟨0⟩
    let ix : StateIndex :=
      { objCount := 2
        objSlots := #[0, 1, 2]
        battlefieldIds := #[⟨2⟩]
        exileIds := #[⟨1⟩] }
    let g0 := ctMkGame #[origExSorc, hostPerm] ix #[] #[] (some (⟨1⟩, none))
    let resSorc := g0.copySingleStackOrCardCollecting ⟨0⟩ origExSorc 1 (.gameRule .instantOrSorceryFinishedResolving)
    let gPrep := g0.createPreparedCopy hostPerm ctPrepareSubFace
    let env : EvalEnv := { controller := ⟨0⟩ }
    resSorc.2.1 = #[⟨3⟩] ∧
    (∃ c : GameObject,
      resSorc.1.findObject? ⟨3⟩ = some c ∧ c.zone = .exile ∧
      c.isCopy = true ∧ c.printed.isToken = false ∧
      resSorc.1.types c = #[.sorcery] ∧
      EvalExpr.evalObjectPred resSorc.1 env (.live c) (.hasType .sorcery) = true ∧
      isDiscardableCard c = false ∧
      EvalExpr.viewIsCard resSorc.1 (.live c) = false ∧
      EvalExpr.evalObjectPred resSorc.1 env (.live c) (.isKind .card) = false) ∧
    (∃ c : GameObject,
      gPrep.findObject? ⟨3⟩ = some c ∧ c.zone = .exile ∧
      c.isCopy = true ∧ c.printed.isToken = false ∧
      gPrep.types c = #[.instant] ∧
      EvalExpr.evalObjectPred gPrep env (.live c) (.hasType .instant) = true ∧
      isDiscardableCard c = false ∧
      EvalExpr.viewIsCard gPrep (.live c) = false ∧
      EvalExpr.evalObjectPred gPrep env (.live c) (.isKind .card) = false) := by
  intro origExSorc hostPerm ix g0 resSorc gPrep env
  have hcnt : g0.stateIndex.objCount = g0.objects.size := rfl
  have hfr : g0.findObjectIdx? ⟨3⟩ = none :=
    ctMkGame_findObjectIdx?_none_ct #[origExSorc, hostPerm] ix #[] #[] (some (⟨1⟩, none)) ⟨3⟩ rfl (by decide)
  have hcv : g0.copiableValues origExSorc = ctSorceryCard := by
    unfold copiableValues unmaskedCopiableValues isFaceDownMasked isFaceDownExiled; rfl
  have hbfClean : ∀ x ∈ g0.objects, x.zone = .battlefield →
      x.isLkiSnapshot = false ∧ x.status.faceDown = false ∧
      x.printed.isRoomCard = false ∧ x.printed.staticAbilities = #[] := by
    intro x hx hxz
    simp only [g0, ctMkGame, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases hxz
    · exact ⟨rfl, rfl, rfl, rfl⟩
  have h1 := copySingleStackOrCardCollecting_cardCopy_clean_live_types_notCard g0 ⟨0⟩ origExSorc
    (.gameRule .instantOrSorceryFinishedResolving) false ⟨1⟩ none env rfl rfl rfl hcnt hfr
    (by decide) (by decide) (by decide) rfl (by rw [hcv]; rfl) hbfClean
  have h2 := createPreparedCopy_clean_live_types_notCard g0 hostPerm ctPrepareSubFace none
    ⟨1⟩ none env rfl rfl rfl hcnt hfr rfl hbfClean
  rcases h1 with ⟨hcids, c1, hf1, hz1, hcp1, hnt1, hty1, hdisc1, hvc1, hnotc1, hhas1⟩
  rcases h2 with ⟨c2, hf2, hz2, hcp2, hnt2, hty2, hdisc2, hvc2, hnotc2, hhas2⟩
  exact ⟨hcids,
    ⟨c1, hf1, hz1, hcp1, hnt1, hty1.trans (by rw [hcv]; rfl),
      hhas1 .sorcery (by rw [hcv]; simp [ctSorceryCard]), hdisc1, hvc1, hnotc1⟩,
    ⟨c2, hf2, hz2, hcp2, hnt2, hty2,
      hhas2 .instant (by simp [ctPrepareSubFace]), hdisc2, hvc2, hnotc2⟩⟩

end Game

end Mtg.Engine

