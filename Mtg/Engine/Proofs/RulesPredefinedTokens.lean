import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
import Mtg.Engine.Card.PrintOracle
import Mtg.Engine.Proofs.CardAstTextChange
import Mtg.Engine.Proofs.RulesColorIndicator
import Mtg.Engine.Proofs.RulesInstantSorceryNoBf

/-!
# CR 111.10 Predefined Tokens Proofs (`Mtg.Engine.Proofs.RulesPredefinedTokens`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 111.10** and
every predefined-token subrule **CR 111.10a–x** (effective 6 November 2026):
*"Some effects instruct a player to create a predefined token. These effects use
the definition below to determine the characteristics the token is created with.
The effect that creates a predefined token may also modify or add to the
predefined characteristics."*

1. **Enumeration, Distinctness, Oracle Parsing & `ToOracle` Round-Trip Contracts**:
   - `PredefinedToken.cr111_10All_size`,
     `PredefinedToken.cr111_10All_nodup`,
     `PredefinedToken.mem_cr111_10All_iff`,
     `PredefinedToken.isRole_cr111_10_iff`,
     `PredefinedToken.ofOracle?_name`,
     `PredefinedToken.ofOracle?_name_lower`,
     `PredefinedToken.name_injective`,
     `PredefinedToken.ofOracle?_unknown_none`,
     `Parser.parsePredefinedTokenWord?_name`,
     `Parser.parsePredefinedTokenWord?_walker`,
     `Parser.parsePredefinedTokenWord?_unknown_none`,
     `TokenSpec.oracleNoun_predefined`,
     `TokenSpec.pluralNoun_predefined`,
     `TokenSpec.toOracle_predefined`,
     `TokenSpec.printTokenNounCore_predefined`,
     `TokenSpec.printTokenPluralNounCore_predefined`,
     `TokenSpec.printTokenCreatePhraseCore_predefined_plural`,
     `TokenSpec.createPhrase_predefined_plural`,
     `TokenSpec.toOracleStr_predefined_singular`,
     `TokenSpec.toOracleStr_predefined_plural`,
     `TokenSpec.toOracleStr_predefined_walker`,
     `TokenSpec.printTokenNounCore_predefined_modified_treasure`,
     `TokenSpec.toOracleStr_predefined_modified_treasure`,
     `TokenSpec.printTokenNounCore_predefined_modified_walker`,
     `TokenSpec.toOracleStr_predefined_modified_walker`,
     `TokenSpec.toOracleStr_predefined_roundtrip_singular`,
     `TokenSpec.toOracleStr_predefined_roundtrip_plural`.
2. **Universal CR 111.10 Printed-Characteristic & CR 111.5 Invariants**:
   - `Game.predefinedTokenPrinted_isToken`,
     `Game.predefinedTokenPrinted_manaCost_none`,
     `Game.predefinedTokenPrinted_manaValue_zero`,
     `Game.predefinedTokenPrinted_supertypes_empty`,
     `Game.predefinedTokenPrinted_isRole_iff_aura`,
     `Game.predefinedTokenPrinted_otherFace_isToken`,
     `Game.predefinedTokenPrinted_doubleFaced_iff_incubator`,
     `Game.finalizePredefinedTokenPrinted_empty`,
     `Game.finalizePredefinedTokenPrinted_isToken`,
     `Game.finalizePredefinedTokenPrinted_setTypes_instant_none`,
     `Game.finalizePredefinedTokenPrinted_setTypes_sorcery_none`,
     `Game.finalizePredefinedTokenPrinted_addTypes_instant_none`,
     `Game.finalizePredefinedTokenPrinted_addTypes_sorcery_none`,
     `Game.finalizePredefinedTokenPrinted_otherFace_eq`,
     `Game.finalizePredefinedTokenPrinted_otherFace_isToken`,
     `Game.tokenPrinted?_predefined_eq`,
     `Game.resolveTokenPrinted?_predefined_eq`,
     `Game.resolveReplacementTokenCard?_predefined_eq`.
3. **Complete Per-Subrule Characteristic Proofs (CR 111.10a–x)**:
   - `Game.cr111_10a_treasure_spec`,
     `Game.cr111_10b_food_spec`,
     `Game.cr111_10c_gold_spec`,
     `Game.cr111_10d_walker_spec`,
     `Game.cr111_10d_walker_eq_custom_spec`,
     `Game.cr111_10e_shard_spec`,
     `Game.cr111_10f_clue_spec`,
     `Game.cr111_10g_blood_spec`,
     `Game.cr111_10h_powerstone_spec`,
     `Game.cr111_10i_incubator_spec`,
     `Game.cr111_10j_cursedRole_spec`,
     `Game.cr111_10k_monsterRole_spec`,
     `Game.cr111_10m_royalRole_spec`,
     `Game.cr111_10n_sorcererRole_spec`,
     `Game.cr111_10p_virtuousRole_spec`,
     `Game.cr111_10q_wickedRole_spec`,
     `Game.cr111_10r_youngHeroRole_spec`,
     `Game.cr111_10s_map_spec`,
     `Game.cr111_10t_junk_spec`,
     `Game.cr111_10u_lander_spec`,
     `Game.cr111_10v_mutagen_spec`,
     `Game.cr111_10w_vibranium_spec`,
     `Game.cr111_10x_heartwood_spec`.
4. **CR 111.10 Characteristic Modifications & Additions (Sentence 3)**:
   - `Game.finalizePredefinedTokenPrinted_setName`,
     `Game.finalizePredefinedTokenPrinted_addSupertypes`,
     `Game.finalizePredefinedTokenPrinted_setColors`,
     `Game.finalizePredefinedTokenPrinted_walker_colorless`,
     `Game.finalizePredefinedTokenPrinted_walker_addColors`,
     `Game.finalizePredefinedTokenPrinted_walker_setBasePT_addKeywords`,
     `Game.finalizePredefinedTokenPrinted_treasure_addCreature_preserves_ability`,
     `Game.finalizePredefinedTokenPrinted_food_addAbilities_preserves_food_ability`,
     `Game.finalizePredefinedTokenPrinted_walker_setTypes_artifact_clears_pt_and_zombie`,
     `Game.finalizePredefinedTokenPrinted_incubator_preserves_backFace`,
     `Game.finalizePredefinedTokenPrinted_addSubtypes`,
     `Game.finalizePredefinedTokenPrinted_setSubtypes`,
     `Game.finalizePredefinedTokenPrinted_addTriggered_and_addStatic`.
5. **CR 612 Layer-3 `HasTextChange`, `AstFold`, & `AstTransform` Contracts**:
   - `TokenSpec.applyTextChanges_predefined_empty`,
     `AstTransform.mapTokenSpec_predefined`,
     `AstTransform.mapTokenSpec_predefined_empty`,
     `AstFold.foldTokenSpec_predefined_empty`,
     `ColorSet.applyTextChanges_replaceColorWord_red_blue`,
     `TextChange.applySubtype_replaceCreatureType_goblin_elf`.
6. **End-to-End Runtime `createKindTokens` Creation Proofs, Guards & Concrete Battlefield Witnesses**:
   - `Game.createKindTokens_predefined_prohibited_objects_size`,
     `Game.createKindTokens_predefined_zero_objects_size`,
     `Game.createKindTokens_predefined_departed_objects_size`,
     `Game.tokenProhibited_predefined_false`,
     `Game.tokenProhibited_predefined_unmodified_false`,
     `Game.createKindTokens_predefined_live`,
     `Game.createToken_predefined_replacement_pause`,
     `Game.createToken_predefined_replacement_applied`,
     `Game.expandTokenBatches_singleton_predef`,
     `Game.expandTokenBatches_singleton_one_predef`,
     `Game.applyZoneCreatedEvent_predefined`,
     `Game.replaceTokenBatchesChoice_empty_board`,
     `Game.closeBatch_preserves_objects_clean`,
     `Game.applyEtbReplacements_emptyBoard_clean`,
     `Game.createKindTokens_predefined_emptyBoard_creates`,
     `Game.concrete_cr111_10_all_nonRole_createKindTokens_witness`,
     `Game.concrete_cr111_10d_walker_createKindTokens_witness`,
     `Game.concrete_cr111_10x_heartwood_createKindTokens_witness`,
     `Game.concrete_cr111_10_modified_treasure_createKindTokens_witness`,
     `Game.concrete_cr111_10_modified_walker_createKindTokens_witness`,
     `Game.concrete_cr111_10_prohibited_instant_mod_witness`.
-/

namespace Mtg.Engine

/-! ### Private String, Subtype, Color & Mana-Ability Helpers -/

private theorem str_map_toLower_eq (s t : String)
    (h : s.toList.map Char.toLower = t.toList) : s.map Char.toLower = t :=
  String.toList_inj.mp (by rw [String.toList_map]; exact h)

private theorem lowerAscii_eq (s t : String)
    (h : s.toList.map Char.toLower = t.toList) : OracleNorm.lowerAscii s = t :=
  str_map_toLower_eq s t h

private theorem trimAscii_copy_eq_self_of_edges (s : String)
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

private theorem normalizeTypography_eq_self (s : String)
    (hno : s.toList.any (fun c => c == '\u2019' || c == '\u2018' || c == '\u201C' || c == '\u201D' || c == '\u2212') = false) :
    Parser.normalizeTypography s = s := by
  unfold Parser.normalizeTypography
  rw [String.any, String.contains_bool_eq, hno]
  rfl

private theorem cardSubtype_ne_of_englishName {a b : CardSubtype} {na nb : String}
    (ha : a.englishName = na) (hb : b.englishName = nb) (hne : na ≠ nb) : a ≠ b := by
  intro h
  have he := congrArg CardSubtype.englishName h
  rw [ha, hb] at he
  exact hne he

private theorem aura_englishName : CardSubtype.aura.englishName = "Aura" := by
  unfold CardSubtype.aura; exact CardSubtype.ofName_englishName "Aura" _

private theorem aura_ne_of_englishName {b : CardSubtype} {nb : String}
    (hb : b.englishName = nb) (hne : "Aura" ≠ nb) : CardSubtype.aura ≠ b :=
  cardSubtype_ne_of_englishName aura_englishName hb hne

private theorem zombie_kind : CardSubtype.zombie.kind = .creature := by
  have hv : CardSubtype.zombie.Valid := by
    unfold CardSubtype.zombie; exact CardSubtype.ofName_valid "Zombie" _
  have hename : (CardSubtype.zombie.entry hv).name = "Zombie" := by
    have h : CardSubtype.zombie.englishName = "Zombie" := by
      unfold CardSubtype.zombie; exact CardSubtype.ofName_englishName "Zombie" _
    simpa [CardSubtype.englishName, hv] using h
  have hmem : CardSubtype.zombie.entry hv ∈ subtypeEntries := Array.getElem_mem hv
  rcases mem_subtypeEntries_kind hmem with ⟨names, hgrp, hnm⟩
  rw [hename] at hnm
  unfold CardSubtype.kind
  simp only [hv, ↓reduceDIte]
  simp only [subtypeGroups, List.mem_cons, List.not_mem_nil, or_false] at hgrp
  rcases hgrp with h | h | h | h | h | h | h | h | h | h
  · rw [Prod.mk.injEq] at h; rw [h.2] at hnm; exact absurd hnm (by decide)
  · rw [Prod.mk.injEq] at h; rw [h.2] at hnm; exact absurd hnm (by decide)
  · rw [Prod.mk.injEq] at h; rw [h.2] at hnm; exact absurd hnm (by decide)
  · rw [Prod.mk.injEq] at h; rw [h.2] at hnm; exact absurd hnm (by decide)
  · rw [Prod.mk.injEq] at h; rw [h.2] at hnm; exact absurd hnm (by decide)
  · rw [Prod.mk.injEq] at h; exact h.1
  · rw [Prod.mk.injEq] at h; rw [h.2] at hnm; exact absurd hnm (by decide)
  · rw [Prod.mk.injEq] at h; rw [h.2] at hnm; exact absurd hnm (by decide)
  · rw [Prod.mk.injEq] at h; rw [h.2] at hnm; exact absurd hnm (by decide)
  · rw [Prod.mk.injEq] at h; rw [h.2] at hnm; exact absurd hnm (by decide)

private theorem hasDevoid_empty : KeywordAbility.hasDevoid #[] = false := by
  simp [KeywordAbility.hasDevoid, KeywordAbility.hasSimple]

private theorem hasDevoid_indestructible :
    KeywordAbility.hasDevoid #[Keyword.indestructible] = false := by
  simp [KeywordAbility.hasDevoid, KeywordAbility.hasSimple, Keyword.indestructible]
  rfl

private theorem hasDevoid_menace :
    KeywordAbility.hasDevoid #[Keyword.menace] = false := by
  simp [KeywordAbility.hasDevoid, KeywordAbility.hasSimple, Keyword.menace]
  rfl

private theorem colors_colorless_token (c : CardDef)
    (hlki : c.lkiColors? = none) (hcopy : c.copyColors? = none)
    (hsub : c.subFaces = #[]) (hnd : KeywordAbility.hasDevoid c.keywords = false)
    (hmc : c.manaCost = ManaCost.empty) (hci : c.colorIndicator = none) :
    c.colors = ColorSet.empty := by
  have hsplit : c.splitFace = none := by simp [CardDef.splitFace, hsub]
  rw [CardDef.colors_of_colorIndicator_none c hlki hcopy hsplit hnd hci, hmc, ManaCost.colors_empty]

private theorem colors_indicator_token (c : CardDef) (ci : ColorSet)
    (hlki : c.lkiColors? = none) (hcopy : c.copyColors? = none)
    (hsub : c.subFaces = #[]) (hnd : KeywordAbility.hasDevoid c.keywords = false)
    (hmc : c.manaCost = ManaCost.empty) (hci : c.colorIndicator = some ci) :
    c.colors = ci := by
  have hsplit : c.splitFace = none := by simp [CardDef.splitFace, hsub]
  exact CardDef.colors_noManaCost_colorIndicator c ci hlki hcopy hsplit hnd hmc hci

private theorem isManaAbility_addMana_you (cost : CostSpec) (prod : ManaProductionSpec)
    (hnonLoy : cost.isLoyalty = false)
    (hnoLibCost : cost.movesToOrFromLibrary = false)
    (hnoLibProd : Instruction.movesToOrFromLibraryFold.foldManaProductionSpec false prod = false) :
    ActivatedAbility.isManaAbility {
      cost := cost
      effect := { body := .player (.addMana .you prod) }
    } = true := by
  have hadd : Instruction.couldAddMana (.player (.addMana .you prod)) = true := by
    unfold Instruction.couldAddMana
    simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
      Instruction.couldAddManaFold, Bool.false_or]
    change (if true = true then true else _) = true
    rfl
  have hnolib : Instruction.movesToOrFromLibrary (.player (.addMana .you prod)) = false := by
    unfold Instruction.movesToOrFromLibrary
    simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
      Instruction.movesToOrFromLibraryFold, Bool.false_or]
    change (if false = true then false else
      Instruction.movesToOrFromLibraryFold.foldPlayerOp false (.addMana .you prod)) = false
    simp only [Bool.false_eq_true, ↓reduceIte, AstFold.foldPlayerOp,
      Instruction.movesToOrFromLibraryFold, ExprFold.foldPlayerExpr]
    exact hnoLibProd
  simp only [ActivatedAbility.isManaAbility, ActivatedAbility.isLoyaltyAbility,
    ActivatedAbility.allModes, ActivatedAbility.modalSpec?, Effect.modalSpec?,
    Instruction.modalSpec?, ActivatedAbility.couldAddMana,
    ← Array.any_toList, List.any_cons, List.any_nil,
    Effect.couldAddMana, Effect.movesToOrFromLibrary, Effect.targetSpec,
    TargetSpec.isEmpty, hnonLoy, hnoLibCost, hadd, hnolib]
  rfl

private theorem foldValueExpr_const_nolib (n : Int) :
    Instruction.movesToOrFromLibraryFold.expr.foldValueExpr false (.const n) = false := by
  simp [ExprFold.foldValueExpr, ExprFold.valueExprSingleObj?, ExprFold.foldValueExprLeaf,
    Instruction.movesToOrFromLibraryFold]

private theorem foldManaSpec_oneOf_anyColor_nolib :
    Instruction.movesToOrFromLibraryFold.foldManaProductionSpec false
      { spec := .oneOf .anyColor (.const 1) } = false := by
  simp only [AstFold.foldManaProductionSpec, AstFold.foldManaSpec,
    AstFold.foldManaPoolPalette, Instruction.movesToOrFromLibraryFold]
  change (if false = true then false else
    Instruction.movesToOrFromLibraryFold.expr.foldValueExpr false (.const 1)) = false
  exact foldValueExpr_const_nolib 1

private theorem foldManaSpec_oneOf_explicit_nolib (ts : Array ManaType) :
    Instruction.movesToOrFromLibraryFold.foldManaProductionSpec false
      { spec := .oneOf (.explicit ts) (.const 1) } = false := by
  simp only [AstFold.foldManaProductionSpec, AstFold.foldManaSpec,
    AstFold.foldManaPoolPalette, Instruction.movesToOrFromLibraryFold]
  change (if false = true then false else
    Instruction.movesToOrFromLibraryFold.expr.foldValueExpr false (.const 1)) = false
  exact foldValueExpr_const_nolib 1

private theorem foldManaSpec_fixedOne_nolib (mt : ManaType) (r? : Option ManaSpendRestriction) :
    Instruction.movesToOrFromLibraryFold.foldManaProductionSpec false
      { spec := .fixedOne mt, restriction := r? } = false := by
  unfold AstFold.foldManaProductionSpec ManaSpec.fixedOne
  dsimp only
  unfold AstFold.foldManaSpec AstFold.foldArray ExprFold.foldArray
  have hrel := ExprFold.foldArrayAttach_rel Instruction.movesToOrFromLibraryFold.expr
    (fun a b => a = false → b = false)
    (fun _ h => h)
    (fun _ _ _ h1 h2 h0 => h2 (h1 h0))
    #[(mt, ValueExpr.const 1)] false
    (fun a x _ => Instruction.movesToOrFromLibraryFold.expr.foldValueExpr a x.2)
    (fun a x hx ha => by
      subst ha
      have hx' : x = (mt, ValueExpr.const 1) := by simpa using hx
      subst hx'
      exact foldValueExpr_const_nolib 1)
  exact hrel rfl

/-! ### 1. Enumeration, Distinctness & Oracle Parsing / Naming Contracts -/

namespace PredefinedToken

/-- CR 111.10a–x defines exactly 22 predefined tokens (`a`–`k`, `m`–`n`, `p`–`x`). -/
theorem cr111_10All_size : cr111_10All.size = 22 := rfl

/-- All 22 CR 111.10a–x predefined tokens in `cr111_10All` are pairwise distinct. -/
theorem cr111_10All_nodup : cr111_10All.toList.Nodup := by decide

/-- `cr111_10All` contains every `PredefinedToken` constructor except the non-CR
Mystery Booster 2 playtest token `questingRole`. -/
theorem mem_cr111_10All_iff (p : PredefinedToken) :
    p ∈ cr111_10All ↔ p ≠ .questingRole := by
  rw [← Array.mem_toList_iff]
  cases p <;> simp [cr111_10All]

/-- Within `cr111_10All`, `isRole` holds for the exact CR 111.10j–r Role tokens
(Cursed, Monster, Royal, Sorcerer, Virtuous, Wicked, Young Hero). -/
theorem isRole_cr111_10_iff (p : PredefinedToken) (h : p ∈ cr111_10All) :
    p.isRole = true ↔
      p = .cursedRole ∨ p = .monsterRole ∨ p = .royalRole ∨ p = .sorcererRole ∨
      p = .virtuousRole ∨ p = .wickedRole ∨ p = .youngHeroRole := by
  have hne : p ≠ .questingRole := (mem_cr111_10All_iff p).mp h
  cases p <;> simp_all [PredefinedToken.isRole]

private def matchOfOracleLow : String → Option PredefinedToken
  | "treasure" => some .treasure
  | "gold" => some .gold
  | "walker" => some .walker
  | "food" => some .food
  | "clue" => some .clue
  | "blood" => some .blood
  | "powerstone" => some .powerstone
  | "incubator" => some .incubator
  | "map" => some .map
  | "junk" => some .junk
  | "lander" => some .lander
  | "mutagen" => some .mutagen
  | "vibranium" => some .vibranium
  | "heartwood" => some .heartwood
  | "cursed role" => some .cursedRole
  | "monster role" => some .monsterRole
  | "royal role" => some .royalRole
  | "sorcerer role" => some .sorcererRole
  | "virtuous role" => some .virtuousRole
  | "wicked role" => some .wickedRole
  | "young hero role" => some .youngHeroRole
  | "questing role" => some .questingRole
  | "shard" => some .shard
  | _ => none

private theorem ofOracle?_of_low (s low : String)
    (hstart : s.toList.head?.all (fun c => !c.isWhitespace) = true)
    (hend : s.toList.getLast?.all (fun c => !c.isWhitespace) = true)
    (hlow : s.toList.map Char.toLower = low.toList) :
    ofOracle? s = matchOfOracleLow low := by
  unfold ofOracle?
  rw [trimAscii_copy_eq_self_of_edges s hstart hend, str_map_toLower_eq s low hlow]
  rfl

/-- `ofOracle?` round-trips every `PredefinedToken.name` (CR 111.10a–x). -/
theorem ofOracle?_name (p : PredefinedToken) :
    ofOracle? p.name = some p := by
  cases p <;> dsimp only [PredefinedToken.name]
  · exact ofOracle?_of_low _ "treasure" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "gold" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "walker" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "food" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "clue" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "blood" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "powerstone" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "incubator" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "map" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "junk" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "lander" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "mutagen" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "vibranium" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "heartwood" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "cursed role" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "monster role" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "royal role" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "sorcerer role" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "virtuous role" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "wicked role" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "young hero role" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "questing role" (by decide) (by decide) (by decide)
  · exact ofOracle?_of_low _ "shard" (by decide) (by decide) (by decide)

/-- `ofOracle?` round-trips lowercased `PredefinedToken.name` for every token. -/
theorem ofOracle?_name_lower (p : PredefinedToken) :
    ofOracle? (p.name.map Char.toLower) = some p := by
  cases p <;> dsimp only [PredefinedToken.name]
  · rw [str_map_toLower_eq "Treasure" "treasure" (by decide)]; exact ofOracle?_of_low _ "treasure" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Gold" "gold" (by decide)]; exact ofOracle?_of_low _ "gold" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Walker" "walker" (by decide)]; exact ofOracle?_of_low _ "walker" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Food" "food" (by decide)]; exact ofOracle?_of_low _ "food" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Clue" "clue" (by decide)]; exact ofOracle?_of_low _ "clue" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Blood" "blood" (by decide)]; exact ofOracle?_of_low _ "blood" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Powerstone" "powerstone" (by decide)]; exact ofOracle?_of_low _ "powerstone" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Incubator" "incubator" (by decide)]; exact ofOracle?_of_low _ "incubator" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Map" "map" (by decide)]; exact ofOracle?_of_low _ "map" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Junk" "junk" (by decide)]; exact ofOracle?_of_low _ "junk" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Lander" "lander" (by decide)]; exact ofOracle?_of_low _ "lander" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Mutagen" "mutagen" (by decide)]; exact ofOracle?_of_low _ "mutagen" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Vibranium" "vibranium" (by decide)]; exact ofOracle?_of_low _ "vibranium" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Heartwood" "heartwood" (by decide)]; exact ofOracle?_of_low _ "heartwood" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Cursed Role" "cursed role" (by decide)]; exact ofOracle?_of_low _ "cursed role" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Monster Role" "monster role" (by decide)]; exact ofOracle?_of_low _ "monster role" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Royal Role" "royal role" (by decide)]; exact ofOracle?_of_low _ "royal role" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Sorcerer Role" "sorcerer role" (by decide)]; exact ofOracle?_of_low _ "sorcerer role" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Virtuous Role" "virtuous role" (by decide)]; exact ofOracle?_of_low _ "virtuous role" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Wicked Role" "wicked role" (by decide)]; exact ofOracle?_of_low _ "wicked role" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Young Hero Role" "young hero role" (by decide)]; exact ofOracle?_of_low _ "young hero role" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Questing Role" "questing role" (by decide)]; exact ofOracle?_of_low _ "questing role" (by decide) (by decide) (by decide)
  · rw [str_map_toLower_eq "Shard" "shard" (by decide)]; exact ofOracle?_of_low _ "shard" (by decide) (by decide) (by decide)

/-- Distinct predefined tokens have distinct canonical Oracle names. -/
theorem name_injective {p q : PredefinedToken} (h : p.name = q.name) : p = q := by
  have hp := ofOracle?_name p
  have hq := ofOracle?_name q
  rw [h] at hp
  rw [hp] at hq
  exact Option.some.inj hq

/-- Unrecognized token words are rejected by `PredefinedToken.ofOracle?`. -/
theorem ofOracle?_unknown_none :
    ofOracle? "planeswalker" = none ∧
    ofOracle? "zombie" = none ∧
    ofOracle? "" = none :=
  ⟨ofOracle?_of_low _ "planeswalker" (by decide) (by decide) (by decide),
   ofOracle?_of_low _ "zombie" (by decide) (by decide) (by decide),
   ofOracle?_of_low _ "" (by decide) (by decide) (by decide)⟩

end PredefinedToken

namespace Parser

private def matchPredefinedWordLow : String → Option PredefinedToken
  | "treasure" => some .treasure
  | "gold" => some .gold
  | "walker" => some .walker
  | "food" => some .food
  | "clue" => some .clue
  | "blood" => some .blood
  | "incubator" => some .incubator
  | "map" => some .map
  | "junk" => some .junk
  | "lander" => some .lander
  | "mutagen" => some .mutagen
  | "vibranium" => some .vibranium
  | "heartwood" => some .heartwood
  | "powerstone" => some .powerstone
  | "shard" => some .shard
  | "cursed role" => some .cursedRole
  | "monster role" => some .monsterRole
  | "royal role" => some .royalRole
  | "sorcerer role" => some .sorcererRole
  | "wicked role" => some .wickedRole
  | "young hero role" => some .youngHeroRole
  | "virtuous role" => some .virtuousRole
  | "questing role" => some .questingRole
  | _ => none

private theorem trimAsciiLeft_zero_eq_zero (s : String)
    (h : (s.toByteArray.data.toList.head?.all (fun b =>
      !(b == 32 || b == 9 || b == 10 || b == 13))) = true) :
    trimAsciiLeft s s.utf8ByteSize 0 = 0 := by
  unfold trimAsciiLeft
  by_cases hpos : 0 < s.utf8ByteSize
  · have hlt : 0 < min s.utf8ByteSize s.utf8ByteSize := by omega
    simp only [hlt, ↓reduceDIte]
    have hszEq : s.toByteArray.data.size = s.utf8ByteSize := s.size_toByteArray
    have hsz : 0 < s.toByteArray.data.size := by omega
    have hget : s.getUTF8Byte ⟨0⟩ (by simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact hpos) =
        s.toByteArray.data[0]'hsz := rfl
    have hhead : s.toByteArray.data.toList.head? = some (s.toByteArray.data[0]'hsz) := by
      rw [List.head?_eq_getElem?]
      have hlt' : 0 < s.toByteArray.data.toList.length := by rw [Array.length_toList]; exact hsz
      rw [List.getElem?_eq_getElem hlt', Array.getElem_toList]
    rw [hhead] at h
    simp only [Option.all_some, Bool.not_eq_true'] at h
    change (if (s.getUTF8Byte ⟨0⟩ _ == 32 || s.getUTF8Byte ⟨0⟩ _ == 9 ||
        s.getUTF8Byte ⟨0⟩ _ == 10 || s.getUTF8Byte ⟨0⟩ _ == 13) = true
      then trimAsciiLeft s s.utf8ByteSize 1 else 0) = 0
    rw [hget]
    simp [h]
  · simp [hpos]

private theorem trimCleanRight_end_eq_end (s : String)
    (h : (s.toByteArray.data.toList.getLast?.all (fun b =>
      !((b == 32 || b == 9 || b == 10 || b == 13) || b == 46 || b == 44 || b == 59))) = true) :
    trimCleanRight s 0 s.utf8ByteSize = s.utf8ByteSize := by
  unfold trimCleanRight
  by_cases hpos : 0 < s.utf8ByteSize
  · have hcond : 0 < s.utf8ByteSize ∧ s.utf8ByteSize ≤ s.utf8ByteSize := ⟨hpos, Nat.le_refl _⟩
    simp only [hcond]
    have hszEq : s.toByteArray.data.size = s.utf8ByteSize := s.size_toByteArray
    have hidx : s.utf8ByteSize - 1 < s.toByteArray.data.size := by omega
    have hget : s.getUTF8Byte ⟨s.utf8ByteSize - 1⟩
        (by simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega) =
        s.toByteArray.data[s.utf8ByteSize - 1]'hidx := rfl
    have hlast : s.toByteArray.data.toList.getLast? =
        some (s.toByteArray.data[s.utf8ByteSize - 1]'hidx) := by
      rw [List.getLast?_eq_getElem?]
      have hlen : s.toByteArray.data.toList.length = s.utf8ByteSize := by
        rw [Array.length_toList]; exact hszEq
      rw [hlen]
      have hlt' : s.utf8ByteSize - 1 < s.toByteArray.data.toList.length := by omega
      rw [List.getElem?_eq_getElem hlt', Array.getElem_toList]
    rw [hlast] at h
    simp only [Option.all_some, Bool.not_eq_true'] at h
    change (if ((s.getUTF8Byte ⟨s.utf8ByteSize - 1⟩ _ == 32 ||
        s.getUTF8Byte ⟨s.utf8ByteSize - 1⟩ _ == 9 ||
        s.getUTF8Byte ⟨s.utf8ByteSize - 1⟩ _ == 10 ||
        s.getUTF8Byte ⟨s.utf8ByteSize - 1⟩ _ == 13) ||
        s.getUTF8Byte ⟨s.utf8ByteSize - 1⟩ _ == 46 ||
        s.getUTF8Byte ⟨s.utf8ByteSize - 1⟩ _ == 44 ||
        s.getUTF8Byte ⟨s.utf8ByteSize - 1⟩ _ == 59) = true
      then trimCleanRight s 0 (s.utf8ByteSize - 1) else s.utf8ByteSize) = s.utf8ByteSize
    rw [hget]
    simp [h]
  · simp [hpos]

private theorem cleanClause_eq_self (raw : String)
    (hnoTypo : raw.toList.any (fun c => c == '\u2019' || c == '\u2018' || c == '\u201C' || c == '\u201D' || c == '\u2212') = false)
    (hcol : OracleNorm.collapseWs raw = raw)
    (hleft : trimAsciiLeft raw raw.utf8ByteSize 0 = 0)
    (hright : trimCleanRight raw 0 raw.utf8ByteSize = raw.utf8ByteSize) :
    cleanClause raw = raw := by
  have hnorm : normalizeTypography raw = raw := normalizeTypography_eq_self raw hnoTypo
  unfold cleanClause
  dsimp only
  have hs1 : ∀ b : Bool,
      (if b = true then OracleNorm.collapseWs (normalizeTypography raw) else normalizeTypography raw) = raw := by
    intro b
    cases b
    · simpa using hnorm
    · simp only [↓reduceIte, hnorm, hcol]
  rw [hs1]
  simp only [hleft, hright, beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem parsePredefinedTokenWord?_of_clean (raw low : String)
    (hnoTypo : raw.toList.any (fun c => c == '\u2019' || c == '\u2018' || c == '\u201C' || c == '\u201D' || c == '\u2212') = false)
    (hcol : OracleNorm.collapseWs raw = raw)
    (hfirst : (raw.toByteArray.data.toList.head?.all (fun b =>
      !(b == 32 || b == 9 || b == 10 || b == 13))) = true)
    (hlast : (raw.toByteArray.data.toList.getLast?.all (fun b =>
      !((b == 32 || b == 9 || b == 10 || b == 13) || b == 46 || b == 44 || b == 59))) = true)
    (hlow : raw.toList.map Char.toLower = low.toList) :
    parsePredefinedTokenWord? raw = matchPredefinedWordLow low := by
  have hc := cleanClause_eq_self raw hnoTypo hcol
    (trimAsciiLeft_zero_eq_zero raw hfirst) (trimCleanRight_end_eq_end raw hlast)
  unfold parsePredefinedTokenWord?
  rw [hc]
  change matchPredefinedWordLow (OracleNorm.lowerAscii raw) = matchPredefinedWordLow low
  rw [lowerAscii_eq raw low hlow]

/-- `parsePredefinedTokenWord?` round-trips every `PredefinedToken.name`. -/
theorem parsePredefinedTokenWord?_name (p : PredefinedToken) :
    parsePredefinedTokenWord? p.name = some p := by
  cases p <;> dsimp only [PredefinedToken.name]
  · exact parsePredefinedTokenWord?_of_clean _ "treasure" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "gold" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "walker" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "food" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "clue" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "blood" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "powerstone" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "incubator" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "map" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "junk" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "lander" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "mutagen" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "vibranium" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "heartwood" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "cursed role" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "monster role" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "royal role" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "sorcerer role" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "virtuous role" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "wicked role" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "young hero role" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "questing role" (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact parsePredefinedTokenWord?_of_clean _ "shard" (by decide) (by decide) (by decide) (by decide) (by decide)

/-- CR 111.10d: `parsePredefinedTokenWord?` parses `"Walker"` case-insensitively. -/
theorem parsePredefinedTokenWord?_walker :
    parsePredefinedTokenWord? "Walker" = some .walker ∧
    parsePredefinedTokenWord? "walker" = some .walker ∧
    parsePredefinedTokenWord? "WALKER" = some .walker :=
  ⟨parsePredefinedTokenWord?_of_clean _ "walker" (by decide) (by decide) (by decide) (by decide) (by decide),
   parsePredefinedTokenWord?_of_clean _ "walker" (by decide) (by decide) (by decide) (by decide) (by decide),
   parsePredefinedTokenWord?_of_clean _ "walker" (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- `parsePredefinedTokenWord?` rejects non-predefined token words such as
`"planeswalker"` or `"Zombie"`. -/
theorem parsePredefinedTokenWord?_unknown_none :
    parsePredefinedTokenWord? "planeswalker" = none ∧
    parsePredefinedTokenWord? "Zombie" = none ∧
    parsePredefinedTokenWord? "" = none :=
  ⟨parsePredefinedTokenWord?_of_clean _ "planeswalker" (by decide) (by decide) (by decide) (by decide) (by decide),
   parsePredefinedTokenWord?_of_clean _ "zombie" (by decide) (by decide) (by decide) (by decide) (by decide),
   parsePredefinedTokenWord?_of_clean _ "" (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Parser

/-! ### 1b. Canonical `ToOracle` Printing & `Parser.parsePredefinedTokenWord?` / `PredefinedToken.ofOracle?` Round-Trips (CR 111.10) -/

namespace TokenSpec

/-- Unmodified predefined token singular noun equals `PredefinedToken.oracleNoun`. -/
theorem oracleNoun_predefined (p : PredefinedToken) :
    (TokenSpec.predefined p #[]).oracleNoun = p.oracleNoun := rfl

/-- Unmodified predefined token plural noun equals `"{p.name} tokens"`. -/
theorem pluralNoun_predefined (p : PredefinedToken) :
    (TokenSpec.predefined p #[]).pluralNoun = s!"{p.name} tokens" := rfl

/-- Exact `ToOracle.toOracle` characterization on unmodified predefined tokens. -/
theorem toOracle_predefined (ctx : PrintCtx) (p : PredefinedToken) :
    ToOracle.toOracle ctx (TokenSpec.predefined p #[]) =
      let s := if ctx.plural then s!"{p.name} tokens" else p.oracleNoun
      if ctx.capitalize then capitalizeAscii s else s := rfl

/-- Canonical singular `printTokenNounCore` on unmodified predefined tokens (for any `h`). -/
theorem printTokenNounCore_predefined (h : PrintOracle.PrintOracleHooks) (p : PredefinedToken) :
    PrintOracle.printTokenNounCore h (.predefined p #[]) = p.oracleNoun := rfl

/-- Canonical plural `printTokenPluralNounCore` on unmodified predefined tokens (for any `h`). -/
theorem printTokenPluralNounCore_predefined (h : PrintOracle.PrintOracleHooks) (p : PredefinedToken) :
    PrintOracle.printTokenPluralNounCore h (.predefined p #[]) = s!"{p.name} tokens" := rfl

/-- Canonical plural `printTokenCreatePhraseCore` on unmodified predefined tokens (`n ≠ 1`). -/
theorem printTokenCreatePhraseCore_predefined_plural (h : PrintOracle.PrintOracleHooks)
    (p : PredefinedToken) (n : Nat) (hn : n ≠ 1) :
    PrintOracle.printTokenCreatePhraseCore h (.predefined p #[]) n =
      s!"create {englishNumber n} {p.name} tokens" := by
  unfold PrintOracle.printTokenCreatePhraseCore
  have hne : (n == 1) = false := beq_false_of_ne hn
  have hts : ∀ s : String, toString s = s := fun _ => rfl
  simp [hne, PrintOracle.printTokenPluralNounCore, hts, String.append_assoc]

/-- Plural `createPhrase` for any unmodified predefined token (`n ≠ 1`). -/
theorem createPhrase_predefined_plural (p : PredefinedToken) (n : Nat) (hn : n ≠ 1) :
    (TokenSpec.predefined p #[]).createPhrase n =
      s!"create {englishNumber n} {p.name} tokens" :=
  printTokenCreatePhraseCore_predefined_plural _ p n hn

/-- Lowercase-context singular `toOracleStr` equals `p.oracleNoun`. -/
theorem toOracleStr_predefined_singular (p : PredefinedToken) :
    toOracleStr (TokenSpec.predefined p #[]) { capitalize := false } = p.oracleNoun := rfl

/-- Lowercase-context plural `toOracleStr` equals `"{p.name} tokens"`. -/
theorem toOracleStr_predefined_plural (p : PredefinedToken) :
    toOracleStr (TokenSpec.predefined p #[]) { capitalize := false, plural := true } =
      s!"{p.name} tokens" := rfl

/-- CR 111.10d: Canonical singular and plural `ToOracle` rendering of a Walker token. -/
theorem toOracleStr_predefined_walker :
    toOracleStr (TokenSpec.predefined .walker #[]) { capitalize := false } = "Walker token" ∧
    toOracleStr (TokenSpec.predefined .walker #[]) { capitalize := false, plural := true } = "Walker tokens" :=
  ⟨rfl, rfl⟩

/-- Canonical `printTokenNounCore` rendering of a CR 111.10 sentence-3 modified
Treasure token (1/1 red creature in addition to its other types), for any `h`. -/
theorem printTokenNounCore_predefined_modified_treasure (h : PrintOracle.PrintOracleHooks) :
    PrintOracle.printTokenNounCore h
      (.predefined .treasure
        #[.setBasePT 1 1, .setColors (ColorSet.singleton .red), .addTypes #[.creature]]) =
      "1/1 red Treasure token that's a creature in addition to its other types" := by
  have h1 : toString (1 : Int) = "1" := by decide
  have hcol : (ColorSet.singleton .red).toList = [.red] := by decide
  have hcl : (ColorSet.singleton .red).isColorless = false := by decide
  have hcrea : CardType.creature.oracleWord = "creature" :=
    str_map_toLower_eq "Creature" "creature" (by decide)
  have hne : (#[CardType.creature]).isEmpty = false := rfl
  have hneMods :
      (#[CopyModification.setBasePT 1 1, .setColors (ColorSet.singleton .red),
          .addTypes #[.creature]]).isEmpty = false := rfl
  have hcoll :
      PrintOracle.collectPredefinedInline h 0 {}
        (#[CopyModification.setBasePT 1 1, .setColors (ColorSet.singleton .red),
          .addTypes #[.creature]]).toList =
        some { pt := ["1/1"], cols := ["red"], addTys := [.creature] } := by
    change PrintOracle.collectPredefinedInline h 0 {}
      [.setBasePT 1 1, .setColors (ColorSet.singleton .red), .addTypes #[.creature]] = _
    simp only [PrintOracle.collectPredefinedInline, h1, hcol, hcl, hne,
      Bool.false_eq_true, ↓reduceIte, List.map, Color.englishName,
      String.intercalate]
    rfl
  unfold PrintOracle.printTokenNounCore PrintOracle.printPredefinedInlineCore?
  dsimp only
  rw [hneMods, hcoll]
  simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty, List.map, hcrea,
    String.intercalate, PredefinedToken.oracleNoun, PredefinedToken.name]
  clear h hcoll
  decide

/-- Canonical `ToOracle` rendering of a CR 111.10 sentence-3 modified Treasure token
(1/1 red creature in addition to its other types). -/
theorem toOracleStr_predefined_modified_treasure :
    toOracleStr
      (TokenSpec.predefined .treasure
        #[.setBasePT 1 1, .setColors (ColorSet.singleton .red), .addTypes #[.creature]])
      { capitalize := false } =
      "1/1 red Treasure token that's a creature in addition to its other types" :=
  printTokenNounCore_predefined_modified_treasure default

/-- Canonical `printTokenNounCore` & `printTokenPluralNounCore` rendering of a
CR 111.10 sentence-3 modified Walker token (legendary 3/3 colorless named Rick
with menace), using inline Oracle syntax, for any `h`. -/
theorem printTokenNounCore_predefined_modified_walker (h : PrintOracle.PrintOracleHooks) :
    let mods : Array CopyModification :=
      #[.addSupertypes #[.legendary], .setBasePT 3 3, .setColors ColorSet.empty,
        .setName "Rick", .addKeywords #[Keyword.menace]]
    PrintOracle.printTokenNounCore h (.predefined .walker mods) =
      "legendary 3/3 colorless Walker token named Rick with menace" ∧
    PrintOracle.printTokenPluralNounCore h (.predefined .walker mods) =
      "legendary 3/3 colorless Walker tokens named Rick with menace" := by
  intro mods
  have h3 : toString (3 : Int) = "3" := by decide
  have hleg : Supertype.legendary.oracleWord = "legendary" :=
    str_map_toLower_eq "Legendary" "legendary" (by decide)
  have hkw : Keyword.menace.toOracleStr { capitalize := false } = "menace" := rfl
  have hneMods : mods.isEmpty = false := rfl
  have hneSup : (#[Supertype.legendary]).isEmpty = false := rfl
  have hneKw : (#[Keyword.menace]).isEmpty = false := rfl
  have hcl : ColorSet.empty.isColorless = true := rfl
  have hcoll :
      PrintOracle.collectPredefinedInline h 0 {} mods.toList =
        some { sups := ["legendary"], pt := ["3/3"], cols := ["colorless"],
               nm := ["named Rick"], kws := ["menace"] } := by
    change PrintOracle.collectPredefinedInline h 0 {}
      [.addSupertypes #[.legendary], .setBasePT 3 3, .setColors ColorSet.empty,
        .setName "Rick", .addKeywords #[Keyword.menace]] = _
    simp only [PrintOracle.collectPredefinedInline, hneSup, hneKw, hcl,
      h3, hleg, hkw, ↓reduceIte, List.map]
    rfl
  constructor
  · unfold PrintOracle.printTokenNounCore PrintOracle.printPredefinedInlineCore?
    dsimp only
    rw [hneMods, hcoll]
    simp only [Bool.false_eq_true, ↓reduceIte]
    clear h hcoll
    decide
  · unfold PrintOracle.printTokenPluralNounCore PrintOracle.printPredefinedInlineCore?
    dsimp only
    rw [hneMods, hcoll]
    simp only [Bool.false_eq_true, ↓reduceIte]
    clear h hcoll
    decide

/-- Canonical `ToOracle` rendering of a CR 111.10 sentence-3 modified Walker token
(legendary 3/3 colorless named Rick with menace), both singular and plural. -/
theorem toOracleStr_predefined_modified_walker :
    let mods : Array CopyModification :=
      #[.addSupertypes #[.legendary], .setBasePT 3 3, .setColors ColorSet.empty,
        .setName "Rick", .addKeywords #[Keyword.menace]]
    toOracleStr (TokenSpec.predefined .walker mods) { capitalize := false } =
      "legendary 3/3 colorless Walker token named Rick with menace" ∧
    toOracleStr (TokenSpec.predefined .walker mods) { capitalize := false, plural := true } =
      "legendary 3/3 colorless Walker tokens named Rick with menace" :=
  printTokenNounCore_predefined_modified_walker default

/-- Strip a trailing `" token"` / `" tokens"` suffix from a canonical predefined
token noun phrase, returning the token name when present. -/
private def stripTokenNounSuffix (s : String) : Option String :=
  match s.toList.reverse with
  | 's' :: 'n' :: 'e' :: 'k' :: 'o' :: 't' :: ' ' :: rest => some (String.ofList rest.reverse)
  | 'n' :: 'e' :: 'k' :: 'o' :: 't' :: ' ' :: rest => some (String.ofList rest.reverse)
  | _ => none

private theorem stripTokenNounSuffix_predefined_singular (p : PredefinedToken) :
    stripTokenNounSuffix (toOracleStr (TokenSpec.predefined p #[]) { capitalize := false }) =
      some p.name := by
  rw [toOracleStr_predefined_singular]
  cases p <;> decide

private theorem stripTokenNounSuffix_predefined_plural (p : PredefinedToken) :
    stripTokenNounSuffix (toOracleStr (TokenSpec.predefined p #[]) { capitalize := false, plural := true }) =
      some p.name := by
  rw [toOracleStr_predefined_plural]
  cases p <;> decide

/-- CR 111.10a–x: Every predefined token's singular `ToOracle` rendering round-trips
through `Parser.parsePredefinedTokenWord?` and `PredefinedToken.ofOracle?` back
to `some p`. -/
theorem toOracleStr_predefined_roundtrip_singular (p : PredefinedToken) :
    (stripTokenNounSuffix (toOracleStr (TokenSpec.predefined p #[]) { capitalize := false })).bind
      Parser.parsePredefinedTokenWord? = some p ∧
    (stripTokenNounSuffix (toOracleStr (TokenSpec.predefined p #[]) { capitalize := false })).bind
      PredefinedToken.ofOracle? = some p := by
  rw [stripTokenNounSuffix_predefined_singular p]
  exact ⟨Parser.parsePredefinedTokenWord?_name p, PredefinedToken.ofOracle?_name p⟩

/-- CR 111.10a–x: Every predefined token's plural `ToOracle` rendering round-trips
through `Parser.parsePredefinedTokenWord?` and `PredefinedToken.ofOracle?` back
to `some p`. -/
theorem toOracleStr_predefined_roundtrip_plural (p : PredefinedToken) :
    (stripTokenNounSuffix (toOracleStr (TokenSpec.predefined p #[]) { capitalize := false, plural := true })).bind
      Parser.parsePredefinedTokenWord? = some p ∧
    (stripTokenNounSuffix (toOracleStr (TokenSpec.predefined p #[]) { capitalize := false, plural := true })).bind
      PredefinedToken.ofOracle? = some p := by
  rw [stripTokenNounSuffix_predefined_plural p]
  exact ⟨Parser.parsePredefinedTokenWord?_name p, PredefinedToken.ofOracle?_name p⟩

end TokenSpec

/-! ### 2. Universal CR 111.10 Printed-Characteristic & CR 111.5 Invariants -/

namespace Game

/-- Every CR 111.10 predefined token has `isToken = true` (CR 111.1 / 111.6). -/
theorem predefinedTokenPrinted_isToken (p : PredefinedToken) :
    (predefinedTokenPrinted p).isToken = true := by
  cases p <;> rfl

/-- Every CR 111.10 predefined token has no mana cost (CR 111.3 / 202.1b). -/
theorem predefinedTokenPrinted_manaCost_none (p : PredefinedToken) :
    (predefinedTokenPrinted p).manaCost = ManaCost.empty := by
  cases p <;> rfl

/-- Every CR 111.10 predefined token has printed mana value 0 (CR 202.3a). -/
theorem predefinedTokenPrinted_manaValue_zero (p : PredefinedToken) :
    (predefinedTokenPrinted p).manaCost.manaValue = 0 := by
  cases p <;> rfl

/-- Every CR 111.10 predefined token has no printed supertypes unless modified by
the creating effect (CR 111.10). -/
theorem predefinedTokenPrinted_supertypes_empty (p : PredefinedToken) :
    (predefinedTokenPrinted p).supertypes = #[] := by
  cases p <;> rfl

/-- Exactly the Role predefined tokens carry the `Aura` subtype (CR 111.10j–r). -/
theorem predefinedTokenPrinted_isRole_iff_aura (p : PredefinedToken) :
    p.isRole = true ↔ CardSubtype.aura ∈ (predefinedTokenPrinted p).subtypes := by
  rw [← Array.mem_toList_iff]
  cases p <;>
    simp only [PredefinedToken.isRole, predefinedTokenPrinted, treasureToken, goldToken,
      walkerToken, creatureToken, foodToken, clueToken, bloodToken, powerstoneToken,
      vibraniumToken, heartwoodToken, shardToken, List.toList_toArray, List.mem_cons,
      List.not_mem_nil, or_false, Bool.false_eq_true, false_iff, true_or]
  · exact aura_ne_of_englishName (by unfold CardSubtype.treasure; exact CardSubtype.ofName_englishName "Treasure" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.gold; exact CardSubtype.ofName_englishName "Gold" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.zombie; exact CardSubtype.ofName_englishName "Zombie" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.food; exact CardSubtype.ofName_englishName "Food" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.clue; exact CardSubtype.ofName_englishName "Clue" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.blood; exact CardSubtype.ofName_englishName "Blood" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.powerstone; exact CardSubtype.ofName_englishName "Powerstone" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.incubator; exact CardSubtype.ofName_englishName "Incubator" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.map; exact CardSubtype.ofName_englishName "Map" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.junk; exact CardSubtype.ofName_englishName "Junk" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.lander; exact CardSubtype.ofName_englishName "Lander" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.mutagen; exact CardSubtype.ofName_englishName "Mutagen" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.vibranium; exact CardSubtype.ofName_englishName "Vibranium" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.heartwood; exact CardSubtype.ofName_englishName "Heartwood" _) (by decide)
  · exact aura_ne_of_englishName (by unfold CardSubtype.shard; exact CardSubtype.ofName_englishName "Shard" _) (by decide)

/-- Any back face of a double-faced predefined token (Incubator, CR 111.10i) also
has `isToken = true`. -/
theorem predefinedTokenPrinted_otherFace_isToken (p : PredefinedToken) (bf : CardDef)
    (hbf : (predefinedTokenPrinted p).otherFace = some bf) :
    bf.isToken = true := by
  cases p <;> simp [predefinedTokenPrinted, treasureToken, goldToken, walkerToken,
    creatureToken, foodToken, clueToken, bloodToken, powerstoneToken, vibraniumToken,
    heartwoodToken, shardToken] at hbf
  rw [← hbf]

/-- Among all predefined tokens, only Incubator (CR 111.10i) is double-faced. -/
theorem predefinedTokenPrinted_doubleFaced_iff_incubator (p : PredefinedToken) :
    (predefinedTokenPrinted p).otherFace.isSome = true ↔ p = .incubator := by
  cases p <;> simp [predefinedTokenPrinted, treasureToken, goldToken, walkerToken,
    creatureToken, foodToken, clueToken, bloodToken, powerstoneToken, vibraniumToken,
    heartwoodToken, shardToken]

/-- Unmodified `finalizePredefinedTokenPrinted` returns `some (predefinedTokenPrinted p)`. -/
theorem finalizePredefinedTokenPrinted_empty (p : PredefinedToken) :
    finalizePredefinedTokenPrinted p #[] = some (predefinedTokenPrinted p) := by
  simp [finalizePredefinedTokenPrinted]

/-- Every card returned by `finalizePredefinedTokenPrinted` has `isToken = true`. -/
theorem finalizePredefinedTokenPrinted_isToken (p : PredefinedToken)
    (mods : Array CopyModification) (c : CardDef)
    (h : finalizePredefinedTokenPrinted p mods = some c) :
    c.isToken = true := by
  unfold finalizePredefinedTokenPrinted at h
  cases hemp : mods.isEmpty with
  | true =>
    simp only [hemp, ↓reduceIte, Option.some.injEq] at h
    rw [← h]
    exact predefinedTokenPrinted_isToken p
  | false =>
    simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> split at h
    · cases h
    · simp only [Option.some.injEq] at h; rw [← h]
    · cases h
    · simp only [Option.some.injEq] at h; rw [← h]

/-- CR 111.5 / 111.10 / 304.4: Setting a predefined token's card type to `instant`
prohibits creating the token (`none`). -/
theorem finalizePredefinedTokenPrinted_setTypes_instant_none (p : PredefinedToken) :
    finalizePredefinedTokenPrinted p #[.setTypes #[.instant]] = none := by
  unfold finalizePredefinedTokenPrinted
  have hne : (#[CopyModification.setTypes #[.instant]]).isEmpty = false := rfl
  have hnc : (#[CardType.instant]).contains .creature = false := by simp [Array.contains]; rfl
  have his : (#[CardType.instant]).any CardType.isInstantOrSorcery = true := by
    simp [CardType.isInstantOrSorcery]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, applyCopyModification, hnc,
    cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery, his, Bool.true_or]

/-- CR 111.5 / 111.10 / 307.4: Setting a predefined token's card type to `sorcery`
prohibits creating the token (`none`). -/
theorem finalizePredefinedTokenPrinted_setTypes_sorcery_none (p : PredefinedToken) :
    finalizePredefinedTokenPrinted p #[.setTypes #[.sorcery]] = none := by
  unfold finalizePredefinedTokenPrinted
  have hne : (#[CopyModification.setTypes #[.sorcery]]).isEmpty = false := rfl
  have hnc : (#[CardType.sorcery]).contains .creature = false := by simp [Array.contains]; rfl
  have his : (#[CardType.sorcery]).any CardType.isInstantOrSorcery = true := by
    simp [CardType.isInstantOrSorcery]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, applyCopyModification, hnc,
    cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery, his, Bool.true_or]

/-- CR 111.5 / 111.10 / 304.4: Adding the `instant` card type to any predefined
token prohibits creating the token (`none`). -/
theorem finalizePredefinedTokenPrinted_addTypes_instant_none (p : PredefinedToken) :
    finalizePredefinedTokenPrinted p #[.addTypes #[.instant]] = none := by
  unfold finalizePredefinedTokenPrinted
  have hne : (#[CopyModification.addTypes #[.instant]]).isEmpty = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, applyCopyModification, cardFaceIsInstantOrSorcery,
    CardDef.isInstantOrSorcery]
  cases hc : (predefinedTokenPrinted p).types.contains .instant with
  | true =>
    have ht : (predefinedTokenPrinted p).types.any CardType.isInstantOrSorcery = true := by
      simp only [Array.contains, ← Array.any_toList, List.any_eq_true] at hc ⊢
      rcases hc with ⟨t, hmem, hbeq⟩
      cases t <;> first | exact ⟨.instant, hmem, rfl⟩ | cases hbeq
    simp only [↓reduceIte, ht, Bool.true_or]
  | false =>
    have ht : ((predefinedTokenPrinted p).types.push .instant).any CardType.isInstantOrSorcery = true := by
      rw [← Array.any_toList, List.any_eq_true]
      exact ⟨.instant, Array.mem_toList_iff.mpr Array.mem_push_self, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte, ht, Bool.true_or]

/-- CR 111.5 / 111.10 / 307.4: Adding the `sorcery` card type to any predefined
token prohibits creating the token (`none`). -/
theorem finalizePredefinedTokenPrinted_addTypes_sorcery_none (p : PredefinedToken) :
    finalizePredefinedTokenPrinted p #[.addTypes #[.sorcery]] = none := by
  unfold finalizePredefinedTokenPrinted
  have hne : (#[CopyModification.addTypes #[.sorcery]]).isEmpty = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, applyCopyModification, cardFaceIsInstantOrSorcery,
    CardDef.isInstantOrSorcery]
  cases hc : (predefinedTokenPrinted p).types.contains .sorcery with
  | true =>
    have ht : (predefinedTokenPrinted p).types.any CardType.isInstantOrSorcery = true := by
      simp only [Array.contains, ← Array.any_toList, List.any_eq_true] at hc ⊢
      rcases hc with ⟨t, hmem, hbeq⟩
      cases t <;> first | exact ⟨.sorcery, hmem, rfl⟩ | cases hbeq
    simp only [↓reduceIte, ht, Bool.true_or]
  | false =>
    have ht : ((predefinedTokenPrinted p).types.push .sorcery).any CardType.isInstantOrSorcery = true := by
      rw [← Array.any_toList, List.any_eq_true]
      exact ⟨.sorcery, Array.mem_toList_iff.mpr Array.mem_push_self, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte, ht, Bool.true_or]

private theorem applyGrantedAbility_otherFace (c : CardDef) (ga : GrantedAbility) :
    (applyGrantedAbility c ga).otherFace = c.otherFace := by
  cases ga <;> rfl

private theorem foldl_applyGrantedAbility_otherFace (xs : Array GrantedAbility) (acc : CardDef) :
    (xs.foldl applyGrantedAbility acc).otherFace = acc.otherFace := by
  rw [← Array.foldl_toList]
  suffices ∀ (l : List GrantedAbility) (a : CardDef),
      (l.foldl applyGrantedAbility a).otherFace = a.otherFace from this _ _
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons]
    rw [ih, applyGrantedAbility_otherFace]

private theorem applyCopyModification_otherFace (c : CardDef) (m : CopyModification)
    (selfAb? : Option GrantedAbility) (origPT? : Option (Int × Int)) :
    (applyCopyModification c m selfAb? origPT?).otherFace = c.otherFace := by
  cases m <;> unfold applyCopyModification <;> dsimp only
  all_goals first
    | rfl
    | exact foldl_applyGrantedAbility_otherFace _ _
    | (split <;> first | rfl | exact applyGrantedAbility_otherFace _ _ | (split <;> rfl))

/-- Every back face preserved by `finalizePredefinedTokenPrinted` carries `isToken = true`
and is identical to the predefined token's original `otherFace`. -/
theorem finalizePredefinedTokenPrinted_otherFace_eq (p : PredefinedToken)
    (mods : Array CopyModification) (c : CardDef)
    (h : finalizePredefinedTokenPrinted p mods = some c) :
    c.otherFace = (predefinedTokenPrinted p).otherFace := by
  unfold finalizePredefinedTokenPrinted at h
  split at h
  · cases h; rfl
  · dsimp only at h
    generalize hfold :
      Array.foldl (fun x m => applyCopyModification x m none
        (match (predefinedTokenPrinted p).powerValue, (predefinedTokenPrinted p).toughnessValue with
          | some p, some t => some (p, t)
          | _, _ => none)) (predefinedTokenPrinted p) mods = m at h
    cases hchk : cardFaceIsInstantOrSorcery { m with isToken := true } with
    | true => simp [hchk] at h
    | false =>
      simp only [hchk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      change m.otherFace = (predefinedTokenPrinted p).otherFace
      rw [← hfold, ← Array.foldl_toList]
      suffices ∀ (ms : List CopyModification) (acc : CardDef) (pt? : Option (Int × Int)),
          (ms.foldl (fun x m => applyCopyModification x m none pt?) acc).otherFace = acc.otherFace from
        this _ _ _
      intro ms
      induction ms with
      | nil => intro acc _; rfl
      | cons m ms ih =>
        intro acc pt?
        simp only [List.foldl_cons]
        rw [ih, applyCopyModification_otherFace]

/-- Every back face preserved by `finalizePredefinedTokenPrinted` carries `isToken = true`. -/
theorem finalizePredefinedTokenPrinted_otherFace_isToken (p : PredefinedToken)
    (mods : Array CopyModification) (c bf : CardDef)
    (h : finalizePredefinedTokenPrinted p mods = some c)
    (hbf : c.otherFace = some bf) :
    bf.isToken = true := by
  rw [finalizePredefinedTokenPrinted_otherFace_eq p mods c h] at hbf
  exact predefinedTokenPrinted_otherFace_isToken p bf hbf

/-- `tokenPrinted?`, `resolveTokenPrinted?`, and `resolveReplacementTokenCard?`
all agree on `TokenSpec.predefined p mods`. -/
theorem tokenPrinted?_predefined_eq (p : PredefinedToken)
    (mods : Array CopyModification) (x : Nat) :
    tokenPrinted? (.predefined p mods) x = finalizePredefinedTokenPrinted p mods := rfl

theorem resolveTokenPrinted?_predefined_eq (g : Game) (p : PredefinedToken)
    (mods : Array CopyModification) (x : Nat)
    (copyEnv : StoredEvalEnv) (controller : PlayerId) :
    g.resolveTokenPrinted? (.predefined p mods) x copyEnv controller =
      finalizePredefinedTokenPrinted p mods := rfl

theorem resolveReplacementTokenCard?_predefined_eq (g : Game) (env : EvalEnv)
    (p : PredefinedToken) (mods : Array CopyModification) :
    g.resolveReplacementTokenCard? env (.predefined p mods) =
      finalizePredefinedTokenPrinted p mods := rfl

/-! ### 3. Complete Per-Subrule Characteristic Proofs (CR 111.10a–x) -/

/-- CR 111.10a: A Treasure token is a colorless Treasure artifact token with
`"{T}, Sacrifice this token: Add one mana of any color."` (a mana ability). -/
theorem cr111_10a_treasure_spec :
    let c := predefinedTokenPrinted .treasure
    c.name = "Treasure" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.treasure] ∧
    c.activatedAbilities = #[ActivatedAbility.manaTapSacrificeAnyColor] ∧
    (c.activatedAbilities.all ActivatedAbility.isManaAbility) = true := by
  refine ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl,
    rfl, rfl, rfl, ?_⟩
  rw [← Array.all_toList]
  simp only [predefinedTokenPrinted, treasureToken, ActivatedAbility.manaTapSacrificeAnyColor,
    List.toList_toArray, List.all_cons, List.all_nil, Bool.and_true]
  exact isManaAbility_addMana_you _ _
    (by simp [CostSpec.isLoyalty, CostSpec.ofItems])
    (by simp [CostSpec.movesToOrFromLibrary, CostSpec.ofItems, CostItem.movesToOrFromLibrary])
    foldManaSpec_oneOf_anyColor_nolib

/-- CR 111.10b: A Food token is a colorless Food artifact token with
`"{2}, {T}, Sacrifice this token: You gain 3 life."`. -/
theorem cr111_10b_food_spec :
    let c := predefinedTokenPrinted .food
    c.name = "Food" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.food] ∧
    c.activatedAbilities = #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapSelf, .sacrifice (.exact 1) .self]
      effect := Effect.gainLife 3
    }] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10c: A Gold token is a colorless Gold artifact token with
`"Sacrifice this token: Add one mana of any color."` (tap-free mana ability). -/
theorem cr111_10c_gold_spec :
    let c := predefinedTokenPrinted .gold
    c.name = "Gold" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.gold] ∧
    c.activatedAbilities = #[{
      cost := CostSpec.ofItem (.sacrifice (.exact 1) .self)
      effect := { body := .player (.addMana .you { spec := .oneOf .anyColor (.const 1) }) }
    }] ∧
    (c.activatedAbilities.all (fun ab => ab.isManaAbility && !ab.cost.tap)) = true := by
  refine ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl,
    rfl, rfl, rfl, ?_⟩
  rw [← Array.all_toList]
  simp only [predefinedTokenPrinted, goldToken, List.toList_toArray, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨isManaAbility_addMana_you _ _
    (by simp [CostSpec.isLoyalty, CostSpec.ofItem])
    (by simp [CostSpec.movesToOrFromLibrary, CostSpec.ofItem, CostItem.movesToOrFromLibrary])
    foldManaSpec_oneOf_anyColor_nolib,
    by simp [CostSpec.tap, CostSpec.ofItem]⟩

/-- CR 111.10d: A Walker token is a 2/2 black Zombie creature token named Walker. -/
theorem cr111_10d_walker_spec :
    let c := predefinedTokenPrinted .walker
    c.name = "Walker" ∧
    c.isToken = true ∧
    c.colors = ColorSet.singleton .black ∧
    c.supertypes = #[] ∧
    c.types = #[.creature] ∧
    c.subtypes = #[.zombie] ∧
    c.power = some (.fixed 2) ∧
    c.toughness = some (.fixed 2) ∧
    c.keywords = #[] ∧
    c.activatedAbilities = #[] ∧
    c.triggeredAbilities = #[] ∧
    c.staticAbilities = #[] ∧
    c.otherFace = none :=
  ⟨rfl, rfl, colors_indicator_token _ (ColorSet.singleton .black) rfl rfl rfl hasDevoid_empty rfl rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 111.10d: The predefined Walker token matches the explicit custom
`"2/2 black Zombie creature token named Walker"` specification identically. -/
theorem cr111_10d_walker_eq_custom_spec :
    customTokenPrinted? {
      name? := some "Walker"
      types := #[.creature]
      subtypes := #[.zombie]
      colors := ColorSet.singleton .black
      power? := some (.const 2)
      toughness? := some (.const 2)
    } = some (predefinedTokenPrinted .walker) := rfl

/-- CR 111.10e: A Shard token is a colorless Shard enchantment token with
`"{2}, Sacrifice this token: Scry 1, then draw a card."`. -/
theorem cr111_10e_shard_spec :
    let c := predefinedTokenPrinted .shard
    c.name = "Shard" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.enchantment] ∧
    c.subtypes = #[.shard] ∧
    c.activatedAbilities = #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .sacrifice (.exact 1) .self]
      effect := { body := .seq #[.player (.scry .you (.const 1)), Instruction.drawFixed 1 .you] }
    }] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10f: A Clue token is a colorless Clue artifact token with
`"{2}, Sacrifice this token: Draw a card."`. -/
theorem cr111_10f_clue_spec :
    let c := predefinedTokenPrinted .clue
    c.name = "Clue" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.clue] ∧
    c.activatedAbilities = #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .sacrifice (.exact 1) .self]
      effect := Effect.abilityDraw 1
    }] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10g: A Blood token is a colorless Blood artifact token with
`"{1}, {T}, Discard a card, Sacrifice this token: Draw a card."`. -/
theorem cr111_10g_blood_spec :
    let c := predefinedTokenPrinted .blood
    c.name = "Blood" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.blood] ∧
    c.activatedAbilities = #[{
      cost := CostSpec.ofItems #[
        .mana (ManaCost.ofGeneric 1), .tapSelf,
        .discard (.exact 1) .hand, .sacrifice (.exact 1) .self
      ]
      effect := Effect.abilityDraw 1
    }] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10h: A Powerstone token is a colorless Powerstone artifact token with
`"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell."`. -/
theorem cr111_10h_powerstone_spec :
    let c := predefinedTokenPrinted .powerstone
    c.name = "Powerstone" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.powerstone] ∧
    c.activatedAbilities = #[ActivatedAbility.manaSimple .colorless (some .cantNonartifact)] ∧
    (c.activatedAbilities.all ActivatedAbility.isManaAbility) = true := by
  refine ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl,
    rfl, rfl, rfl, ?_⟩
  rw [← Array.all_toList]
  simp only [predefinedTokenPrinted, powerstoneToken, ActivatedAbility.manaSimple,
    ActivatedAbility.manaAbility, List.toList_toArray, List.all_cons, List.all_nil, Bool.and_true]
  exact isManaAbility_addMana_you _ _
    (by simp [CostSpec.isLoyalty, CostSpec.tapOnly, CostSpec.ofItem])
    (by simp [CostSpec.movesToOrFromLibrary, CostSpec.tapOnly, CostSpec.ofItem, CostItem.movesToOrFromLibrary])
    (foldManaSpec_fixedOne_nolib .colorless (some .cantNonartifact))

/-- CR 111.10i: An Incubator token is a double-faced token whose front face is a
colorless Incubator artifact with `"{2}: Transform this token."` and whose back
face is a 0/0 colorless Phyrexian artifact creature named `Phyrexian Token`. -/
theorem cr111_10i_incubator_spec :
    let c := predefinedTokenPrinted .incubator
    c.name = "Incubator" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.incubator] ∧
    c.activatedAbilities = #[{
      effect := { body := .permanent (.transform .this) }
      cost := CostSpec.ofGeneric 2
    }] ∧
    ∃ bf, c.otherFace = some bf ∧
      bf.name = "Phyrexian Token" ∧
      bf.isToken = true ∧
      bf.colors = ColorSet.empty ∧
      bf.types = #[.artifact, .creature] ∧
      bf.subtypes = #[.phyrexian] ∧
      bf.power = some (.fixed 0) ∧
      bf.toughness = some (.fixed 0) :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl,
   _, rfl, rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl, rfl⟩

/-- CR 111.10j: A Cursed Role token is a colorless Aura Role enchantment token
named `Cursed` with enchant creature and `"Enchanted creature has base power and
toughness 1/1."`. -/
theorem cr111_10j_cursedRole_spec :
    let c := predefinedTokenPrinted .cursedRole
    c.name = "Cursed" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.enchantment] ∧
    c.subtypes = #[.aura, .role] ∧
    c.staticAbilities = #[
      .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
      .continuous none .enchantedCreature (.setBasePT (some (.const 1)) (some (.const 1)))
    ] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10k: A Monster Role token is a colorless Aura Role enchantment token
named `Monster` with enchant creature and `"Enchanted creature gets +1/+1 and has
trample."`. -/
theorem cr111_10k_monsterRole_spec :
    let c := predefinedTokenPrinted .monsterRole
    c.name = "Monster" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.enchantment] ∧
    c.subtypes = #[.aura, .role] ∧
    c.staticAbilities = #[
      .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
      .continuous none .enchantedCreature (.all #[
        .modifyPT (.const 1) (.const 1),
        .grantKeywords #[.simple .trample]
      ])
    ] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10m: A Royal Role token is a colorless Aura Role enchantment token
named `Royal` with enchant creature and `"Enchanted creature gets +1/+1 and has
ward {1}."`. -/
theorem cr111_10m_royalRole_spec :
    let c := predefinedTokenPrinted .royalRole
    c.name = "Royal" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.enchantment] ∧
    c.subtypes = #[.aura, .role] ∧
    c.staticAbilities = #[
      .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
      .continuous none .enchantedCreature (.all #[
        .modifyPT (.const 1) (.const 1),
        .grantKeywords #[.ward (CostSpec.ofItem (.mana (ManaCost.ofGeneric 1)))]
      ])
    ] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10n: A Sorcerer Role token is a colorless Aura Role enchantment token
named `Sorcerer` with enchant creature and `"Enchanted creature gets +1/+1 and
has 'Whenever this creature attacks, scry 1.'"`. -/
theorem cr111_10n_sorcererRole_spec :
    let c := predefinedTokenPrinted .sorcererRole
    c.name = "Sorcerer" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.enchantment] ∧
    c.subtypes = #[.aura, .role] ∧
    c.staticAbilities = #[
      .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
      .continuous none .enchantedCreature (.all #[
        .modifyPT (.const 1) (.const 1),
        .grantTriggered #[{
          word := .whenever
          pattern := .thisAttacks
          effect := { body := .player (.scry .you (.const 1)) }
        }]
      ])
    ] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10p: A Virtuous Role token is a colorless Aura Role enchantment token
named `Virtuous` with enchant creature and `"Enchanted creature gets +1/+1 for
each enchantment you control."`. -/
theorem cr111_10p_virtuousRole_spec :
    let c := predefinedTokenPrinted .virtuousRole
    c.name = "Virtuous" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.enchantment] ∧
    c.subtypes = #[.aura, .role] ∧
    c.staticAbilities = #[
      .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
      .continuous none .enchantedCreature (.modifyPT
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .enchantment, .controlledBy .you])))
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .enchantment, .controlledBy .you]))))
    ] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10q: A Wicked Role token is a colorless Aura Role enchantment token
named `Wicked` with enchant creature, `"Enchanted creature gets +1/+1,"` and
`"When this token is put into a graveyard from the battlefield, each opponent
loses 1 life."`. -/
theorem cr111_10q_wickedRole_spec :
    let c := predefinedTokenPrinted .wickedRole
    c.name = "Wicked" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.enchantment] ∧
    c.subtypes = #[.aura, .role] ∧
    c.staticAbilities = #[
      .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
      .continuous none .enchantedCreature (.modifyPT (.const 1) (.const 1))
    ] ∧
    c.triggeredAbilities = #[{
      word := .when
      pattern := .thisDies
      effect := { body := .life (.lose .opponents (.const 1)) }
    }] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl, rfl⟩

/-- CR 111.10r: A Young Hero Role token is a colorless Aura Role enchantment
token named `Young Hero` with enchant creature and `"Enchanted creature has
'Whenever this creature attacks, if its toughness is 3 or less, put a +1/+1
counter on it.'"`. -/
theorem cr111_10r_youngHeroRole_spec :
    let c := predefinedTokenPrinted .youngHeroRole
    c.name = "Young Hero" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.enchantment] ∧
    c.subtypes = #[.aura, .role] ∧
    c.staticAbilities = #[
      .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
      .continuous none .enchantedCreature (.grantTriggered #[{
        word := .whenever
        pattern := .thisAttacks
        interveningIf? := some (.forAll .this (.stat .toughness .le (.const 3) false))
        effect := { body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this) }
      }])
    ] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10s: A Map token is a colorless Map artifact token with `"{1}, {T},
Sacrifice this token: Target creature you control explores. Activate only as a
sorcery."`. -/
theorem cr111_10s_map_spec :
    let c := predefinedTokenPrinted .map
    c.name = "Map" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.map] ∧
    c.activatedAbilities = #[{
      effect := { targets := .creatureYouControl, body := .player (.explore (.target 0)) }
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf, .sacrifice (.exact 1) .self]
      timing := .sorcery
    }] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10t: A Junk token is a colorless Junk artifact token with `"{T},
Sacrifice this token: Exile the top card of your library. You may play that card
this turn. Activate only as a sorcery."`. -/
theorem cr111_10t_junk_spec :
    let c := predefinedTokenPrinted .junk
    c.name = "Junk" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.junk] ∧
    c.activatedAbilities = #[{
      effect := {
        body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile {
          grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true }
        }
      }
      cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
      timing := .sorcery
    }] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10u: A Lander token is a colorless Lander artifact token with `"{2},
{T}, Sacrifice this token: Search your library for a basic land card, put it onto
the battlefield tapped, then shuffle."`. -/
theorem cr111_10u_lander_spec :
    let c := predefinedTokenPrinted .lander
    c.name = "Lander" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.lander] ∧
    c.activatedAbilities = #[{
      effect := Effect.searchBasicLandTapped
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapSelf, .sacrifice (.exact 1) .self]
    }] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10v: A Mutagen token is a colorless Mutagen artifact token with `"{1},
{T}, Sacrifice this token: Put a +1/+1 counter on target creature. Activate only
as a sorcery."`. -/
theorem cr111_10v_mutagen_spec :
    let c := predefinedTokenPrinted .mutagen
    c.name = "Mutagen" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.mutagen] ∧
    c.activatedAbilities = #[{
      effect := { targets := .creature, body := Instruction.putCounters (.target 0) .plusOnePlusOne (.const 1) }
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf, .sacrifice (.exact 1) .self]
      timing := .sorcery
    }] :=
  ⟨rfl, rfl, colors_colorless_token _ rfl rfl rfl hasDevoid_empty rfl rfl, rfl, rfl, rfl⟩

/-- CR 111.10w: A Vibranium token is a colorless Vibranium artifact token with
indestructible and `"{T}: Add {C}. This mana can't be spent to cast a nonartifact
spell."`. -/
theorem cr111_10w_vibranium_spec :
    let c := predefinedTokenPrinted .vibranium
    c.name = "Vibranium" ∧
    c.isToken = true ∧
    c.colors = ColorSet.empty ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.vibranium] ∧
    c.keywords = #[Keyword.indestructible] ∧
    c.activatedAbilities = #[ActivatedAbility.manaSimple .colorless (some .cantNonartifact)] ∧
    (c.activatedAbilities.all ActivatedAbility.isManaAbility) = true := by
  refine ⟨rfl, rfl,
    colors_colorless_token _ rfl rfl rfl hasDevoid_indestructible rfl rfl,
    rfl, rfl, rfl, rfl, ?_⟩
  rw [← Array.all_toList]
  simp only [predefinedTokenPrinted, vibraniumToken, ActivatedAbility.manaSimple,
    ActivatedAbility.manaAbility, List.toList_toArray, List.all_cons, List.all_nil, Bool.and_true]
  exact isManaAbility_addMana_you _ _
    (by simp [CostSpec.isLoyalty, CostSpec.tapOnly, CostSpec.ofItem])
    (by simp [CostSpec.movesToOrFromLibrary, CostSpec.tapOnly, CostSpec.ofItem, CostItem.movesToOrFromLibrary])
    (foldManaSpec_fixedOne_nolib .colorless (some .cantNonartifact))

/-- CR 111.10x: A Heartwood token is a red and green Heartwood artifact token
with `"{T}: Add {R} or {G}."`. -/
theorem cr111_10x_heartwood_spec :
    let c := predefinedTokenPrinted .heartwood
    c.name = "Heartwood" ∧
    c.isToken = true ∧
    c.colors = (ColorSet.singleton .red).insert .green ∧
    c.types = #[.artifact] ∧
    c.subtypes = #[.heartwood] ∧
    c.activatedAbilities = #[ActivatedAbility.manaAbility
      (.oneOf (.explicit #[.colored .red, .colored .green]) (.const 1))] ∧
    (c.activatedAbilities.all ActivatedAbility.isManaAbility) = true := by
  refine ⟨rfl, rfl,
    colors_indicator_token _ ((ColorSet.singleton .red).insert .green) rfl rfl rfl hasDevoid_empty rfl rfl,
    rfl, rfl, rfl, ?_⟩
  rw [← Array.all_toList]
  simp only [predefinedTokenPrinted, heartwoodToken, ActivatedAbility.manaAbility,
    List.toList_toArray, List.all_cons, List.all_nil, Bool.and_true]
  exact isManaAbility_addMana_you _ _
    (by simp [CostSpec.isLoyalty, CostSpec.tapOnly, CostSpec.ofItem])
    (by simp [CostSpec.movesToOrFromLibrary, CostSpec.tapOnly, CostSpec.ofItem, CostItem.movesToOrFromLibrary])
    (foldManaSpec_oneOf_explicit_nolib #[.colored .red, .colored .green])

/-! ### 4. CR 111.10 Characteristic Modifications & Additions (Sentence 3) -/

/-- CR 111.10: Overriding a predefined token's name preserves all of its other
predefined characteristics (`types`, `subtypes`, `colors`, `isToken`, abilities). -/
theorem finalizePredefinedTokenPrinted_setName (p : PredefinedToken) (nm : String) :
    ∃ c, finalizePredefinedTokenPrinted p #[.setName nm] = some c ∧
      c.name = nm ∧
      c.isToken = true ∧
      c.types = (predefinedTokenPrinted p).types ∧
      c.subtypes = (predefinedTokenPrinted p).subtypes ∧
      c.colors = (predefinedTokenPrinted p).colors ∧
      c.activatedAbilities = (predefinedTokenPrinted p).activatedAbilities := by
  have hnot : cardFaceIsInstantOrSorcery { predefinedTokenPrinted p with name := nm, isToken := true } = false := by
    have h0 := predefinedTokenPrinted_not_instantOrSorcery p
    unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces at h0 ⊢
    exact h0
  refine ⟨{ predefinedTokenPrinted p with name := nm, isToken := true }, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold finalizePredefinedTokenPrinted
  have hne : (#[CopyModification.setName nm]).isEmpty = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, applyCopyModification, hnot]

/-- CR 111.10: Adding the `legendary` supertype to any predefined token succeeds
and retains all other predefined characteristics. -/
theorem finalizePredefinedTokenPrinted_addSupertypes (p : PredefinedToken) :
    ∃ c, finalizePredefinedTokenPrinted p #[.addSupertypes #[.legendary]] = some c ∧
      c.supertypes = #[.legendary] ∧
      c.isToken = true ∧
      c.name = (predefinedTokenPrinted p).name ∧
      c.types = (predefinedTokenPrinted p).types ∧
      c.subtypes = (predefinedTokenPrinted p).subtypes ∧
      c.colors = (predefinedTokenPrinted p).colors := by
  have hsup : (predefinedTokenPrinted p).supertypes = #[] :=
    predefinedTokenPrinted_supertypes_empty p
  have hnot : cardFaceIsInstantOrSorcery
      { predefinedTokenPrinted p with supertypes := #[.legendary], isToken := true } = false := by
    have h0 := predefinedTokenPrinted_not_instantOrSorcery p
    unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces at h0 ⊢
    exact h0
  have hadd : (#[Supertype.legendary]).foldl
      (fun acc s => if acc.contains s then acc else acc.push s) #[] = #[.legendary] := by
    rw [← Array.foldl_toList]; simp
  refine ⟨{ predefinedTokenPrinted p with supertypes := #[.legendary], isToken := true },
    ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold finalizePredefinedTokenPrinted
  have hne : (#[CopyModification.addSupertypes #[.legendary]]).isEmpty = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, applyCopyModification, hsup]
  simp only [Array.contains, Array.any_empty, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i ht; exact absurd ht (by simp [hnot])
  · rfl

/-- CR 111.10: Overriding a predefined token's colors updates `CardDef.colors`
to `cols` while preserving its types, subtypes, and `isToken = true`. -/
theorem finalizePredefinedTokenPrinted_setColors (p : PredefinedToken) (cols : ColorSet) :
    ∃ c, finalizePredefinedTokenPrinted p #[.setColors cols] = some c ∧
      c.colors = cols ∧
      c.isToken = true ∧
      c.types = (predefinedTokenPrinted p).types ∧
      c.subtypes = (predefinedTokenPrinted p).subtypes := by
  let pt? : Option (Int × Int) :=
    match (predefinedTokenPrinted p).powerValue, (predefinedTokenPrinted p).toughnessValue with
    | some pw, some tg => some (pw, tg)
    | _, _ => none
  let c1 := applyCopyModification (predefinedTokenPrinted p) (.setColors cols) none pt?
  let c := { c1 with isToken := true }
  have hcols : c.colors = cols := by
    have heq : c.colors = c1.colors := rfl
    rw [heq]
    exact applyCopyModification_setColors_colors (predefinedTokenPrinted p) cols none pt? none
  have hnot : cardFaceIsInstantOrSorcery c = false := by
    have h0 := predefinedTokenPrinted_not_instantOrSorcery p
    unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces at h0 ⊢
    exact h0
  refine ⟨c, ?_, hcols, rfl, rfl, rfl⟩
  unfold finalizePredefinedTokenPrinted
  have hne : (#[CopyModification.setColors cols]).isEmpty = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil]
  change (if cardFaceIsInstantOrSorcery c = true then none else some c) = some c
  simp [hnot]

/-- CR 111.10 & CR 111.10d: A colorless Walker token becomes colorless while
remaining a 2/2 Zombie creature token named Walker. -/
theorem finalizePredefinedTokenPrinted_walker_colorless :
    ∃ c, finalizePredefinedTokenPrinted .walker #[.setColors ColorSet.empty] = some c ∧
      c.name = "Walker" ∧
      c.colors = ColorSet.empty ∧
      c.types = #[.creature] ∧
      c.subtypes = #[.zombie] ∧
      c.power = some (.fixed 2) ∧
      c.toughness = some (.fixed 2) ∧
      c.isToken = true := by
  rcases finalizePredefinedTokenPrinted_setColors .walker ColorSet.empty with
    ⟨c, hc, hcols, htok, hty, hsub⟩
  let expected :=
    { applyCopyModification walkerToken (.setColors ColorSet.empty) none (some (2, 2)) with
      isToken := true }
  have hdef : finalizePredefinedTokenPrinted .walker #[.setColors ColorSet.empty] = some expected := by
    unfold finalizePredefinedTokenPrinted
    have hne : (#[CopyModification.setColors ColorSet.empty]).isEmpty = false := rfl
    have hnot : cardFaceIsInstantOrSorcery expected = false := by
      unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
      simp [expected, walkerToken, creatureToken, applyCopyModification, CardType.isInstantOrSorcery]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, predefinedTokenPrinted, walkerToken, creatureToken,
      CardDef.powerValue, CardDef.toughnessValue]
    change (if cardFaceIsInstantOrSorcery expected = true then none else some expected) = some expected
    simp [hnot]
  have hceq : c = expected := Option.some.inj (hc.symm.trans hdef)
  subst hceq
  exact ⟨expected, hdef, rfl, hcols, hty, hsub, rfl, rfl, htok⟩

/-- CR 111.10 & CR 111.10d: Adding white to a Walker token makes it black and
white while preserving its 2/2 Zombie creature characteristics. -/
theorem finalizePredefinedTokenPrinted_walker_addColors :
    ∃ c, finalizePredefinedTokenPrinted .walker #[.addColors (ColorSet.singleton .white)] = some c ∧
      c.colors = (ColorSet.singleton .black).insert .white ∧
      c.types = #[.creature] ∧
      c.subtypes = #[.zombie] ∧
      c.power = some (.fixed 2) ∧
      c.toughness = some (.fixed 2) := by
  let c : CardDef := {
    walkerToken with
    colorIndicator := some ((ColorSet.singleton .black).insert .white)
    isToken := true
  }
  have hc : finalizePredefinedTokenPrinted .walker #[.addColors (ColorSet.singleton .white)] = some c := by
    unfold finalizePredefinedTokenPrinted
    have hne : (#[CopyModification.addColors (ColorSet.singleton .white)]).isEmpty = false := rfl
    have h1 : (ColorSet.singleton .white).isColorless = false := rfl
    have hwcol : walkerToken.colors = ColorSet.singleton .black := cr111_10d_walker_spec.2.2.1
    have h2 : (ColorSet.singleton .black).union (ColorSet.singleton .white) =
        (ColorSet.singleton .black).insert .white := rfl
    have hnot : cardFaceIsInstantOrSorcery c = false := by
      unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
      simp [c, walkerToken, creatureToken, CardType.isInstantOrSorcery]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, predefinedTokenPrinted, applyCopyModification, h1]
    rw [hwcol]
    simp only [walkerToken, creatureToken, h2]
    change (if cardFaceIsInstantOrSorcery c = true then none else some c) = some c
    simp [hnot]
  exact ⟨c, hc,
    colors_indicator_token c ((ColorSet.singleton .black).insert .white) rfl rfl rfl hasDevoid_empty rfl rfl,
    rfl, rfl, rfl, rfl⟩

/-- CR 111.10 & CR 111.10d: Modifying a Walker token's P/T and adding keywords
(e.g. a 3/3 Walker token with menace) keeps its black color, Zombie subtype,
and name `"Walker"`. -/
theorem finalizePredefinedTokenPrinted_walker_setBasePT_addKeywords :
    ∃ c, finalizePredefinedTokenPrinted .walker
        #[.setBasePT 3 3, .addKeywords #[Keyword.menace]] = some c ∧
      c.name = "Walker" ∧
      c.colors = ColorSet.singleton .black ∧
      c.types = #[.creature] ∧
      c.subtypes = #[.zombie] ∧
      c.power = some (.fixed 3) ∧
      c.toughness = some (.fixed 3) ∧
      c.keywords = #[Keyword.menace] ∧
      c.isToken = true := by
  let c : CardDef := {
    walkerToken with
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    keywords := #[Keyword.menace]
    isToken := true
  }
  have hc : finalizePredefinedTokenPrinted .walker
      #[.setBasePT 3 3, .addKeywords #[Keyword.menace]] = some c := by
    unfold finalizePredefinedTokenPrinted
    have hne : (#[CopyModification.setBasePT 3 3, .addKeywords #[Keyword.menace]]).isEmpty = false := rfl
    have hkw : KeywordAbility.merge #[] #[Keyword.menace] = #[Keyword.menace] := by
      simp [KeywordAbility.merge, KeywordAbility.add]
    have hnot : cardFaceIsInstantOrSorcery c = false := by
      unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
      simp [c, walkerToken, creatureToken, CardType.isInstantOrSorcery]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, predefinedTokenPrinted, walkerToken, creatureToken,
      CardDef.powerValue, CardDef.toughnessValue, applyCopyModification, hkw]
    change (if cardFaceIsInstantOrSorcery c = true then none else some c) = some c
    simp [hnot]
  exact ⟨c, hc, rfl,
    colors_indicator_token c (ColorSet.singleton .black) rfl rfl rfl hasDevoid_menace rfl rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 111.10 & CR 111.10a: Making a Treasure token a 1/1 red creature in
addition to its other types retains its Artifact type, Treasure subtype, and
`"{T}, Sacrifice this token: Add one mana of any color."` mana ability. -/
theorem finalizePredefinedTokenPrinted_treasure_addCreature_preserves_ability :
    ∃ c, finalizePredefinedTokenPrinted .treasure
        #[.setBasePT 1 1, .setColors (ColorSet.singleton .red), .addTypes #[.creature]] = some c ∧
      c.name = "Treasure" ∧
      c.colors = ColorSet.singleton .red ∧
      c.types = #[.artifact, .creature] ∧
      c.subtypes = #[.treasure] ∧
      c.power = some (.fixed 1) ∧
      c.toughness = some (.fixed 1) ∧
      c.activatedAbilities = #[ActivatedAbility.manaTapSacrificeAnyColor] ∧
      c.isToken = true := by
  let c : CardDef := {
    treasureToken with
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    colorIndicator := none
    copyColors? := some (ColorSet.singleton .red)
    types := #[.artifact, .creature]
    isToken := true
  }
  have hc : finalizePredefinedTokenPrinted .treasure
      #[.setBasePT 1 1, .setColors (ColorSet.singleton .red), .addTypes #[.creature]] = some c := by
    unfold finalizePredefinedTokenPrinted
    have hne : (#[CopyModification.setBasePT 1 1, .setColors (ColorSet.singleton .red),
      .addTypes #[.creature]]).isEmpty = false := rfl
    have hnc : (#[CardType.artifact]).contains .creature = false := by simp [Array.contains]; rfl
    have hkw : (#[] : Array KeywordAbility).filter (fun k => k != Keyword.devoid) = #[] := rfl
    have hnot : cardFaceIsInstantOrSorcery c = false := by
      unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
      simp [c, treasureToken, CardType.isInstantOrSorcery]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, predefinedTokenPrinted, treasureToken,
      CardDef.powerValue, CardDef.toughnessValue, applyCopyModification, hkw, hnc]
    change (if cardFaceIsInstantOrSorcery c = true then none else some c) = some c
    simp [hnot]
  have hcol : c.colors = ColorSet.singleton .red := by
    unfold CardDef.colors
    simp [c, treasureToken, hasDevoid_empty]
  exact ⟨c, hc, rfl, hcol, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 111.10 & CR 111.10b: Adding an extra activated ability to a Food token
preserves its predefined Food life-gain ability alongside the added ability. -/
theorem finalizePredefinedTokenPrinted_food_addAbilities_preserves_food_ability :
    let drawAb : ActivatedAbility := {
      cost := CostSpec.tapOnly
      effect := Effect.abilityDraw 1
    }
    ∃ c, finalizePredefinedTokenPrinted .food #[.addAbilities #[.activated drawAb]] = some c ∧
      c.types = #[.artifact] ∧
      c.subtypes = #[.food] ∧
      c.activatedAbilities = foodToken.activatedAbilities.push drawAb ∧
      c.isToken = true := by
  intro drawAb
  let c : CardDef := { foodToken with
    activatedAbilities := foodToken.activatedAbilities.push drawAb
    isToken := true }
  have hc : finalizePredefinedTokenPrinted .food #[.addAbilities #[.activated drawAb]] = some c := by
    unfold finalizePredefinedTokenPrinted
    have hne : (#[CopyModification.addAbilities #[.activated drawAb]]).isEmpty = false := rfl
    have hnot : cardFaceIsInstantOrSorcery c = false := by
      unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
      simp [c, foodToken, CardType.isInstantOrSorcery]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, predefinedTokenPrinted, foodToken,
      CardDef.powerValue, CardDef.toughnessValue, applyCopyModification, applyGrantedAbility]
    change (if cardFaceIsInstantOrSorcery c = true then none else some c) = some c
    simp [hnot]
  exact ⟨c, hc, rfl, rfl, rfl, rfl⟩

/-- CR 111.10 & CR 205.3d / 208.3: Replacing a Walker token's card types with
`#[.artifact]` removes its creature subtype (`Zombie`) and P/T box. -/
theorem finalizePredefinedTokenPrinted_walker_setTypes_artifact_clears_pt_and_zombie :
    ∃ c, finalizePredefinedTokenPrinted .walker #[.setTypes #[.artifact]] = some c ∧
      c.types = #[.artifact] ∧
      c.subtypes = #[] ∧
      c.power = none ∧
      c.toughness = none ∧
      c.isToken = true := by
  let c : CardDef := {
    walkerToken with
    types := #[.artifact]
    subtypes := #[]
    power := none
    toughness := none
    isToken := true
  }
  have hnc : (#[CardType.artifact]).contains .creature = false := by simp [Array.contains]; rfl
  have hnk : (#[CardType.artifact]).contains .kindred = false := by simp [Array.contains]; rfl
  have hnpw : (#[CardType.artifact]).contains .planeswalker = false := by simp [Array.contains]; rfl
  have hnot : cardFaceIsInstantOrSorcery c = false := by
    unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
    simp [c, walkerToken, creatureToken, CardType.isInstantOrSorcery]
  have hc : finalizePredefinedTokenPrinted .walker #[.setTypes #[.artifact]] = some c := by
    unfold finalizePredefinedTokenPrinted
    have hne : (#[CopyModification.setTypes #[.artifact]]).isEmpty = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, predefinedTokenPrinted, walkerToken, creatureToken,
      CardDef.powerValue, CardDef.toughnessValue, applyCopyModification, hnc, hnpw]
    rw [show (#[CardSubtype.zombie]).filter _ = #[] from by
      apply Array.toList_inj.mp
      rw [Array.toList_filter]
      simp only [List.filter_cons, List.filter_nil, zombie_kind, hnk,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]]
    change (if cardFaceIsInstantOrSorcery c = true then none else some c) = some c
    simp [hnot]
  exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 111.10 & CR 111.10i: Modifying an Incubator token's front face preserves
its double-faced `Phyrexian Token` back face with `isToken = true`. -/
theorem finalizePredefinedTokenPrinted_incubator_preserves_backFace :
    ∃ c bf, finalizePredefinedTokenPrinted .incubator #[.addSupertypes #[.legendary]] = some c ∧
      c.supertypes = #[.legendary] ∧
      c.otherFace = some bf ∧
      bf.name = "Phyrexian Token" ∧
      bf.isToken = true := by
  have hnot : cardFaceIsInstantOrSorcery
      { predefinedTokenPrinted .incubator with supertypes := #[.legendary], isToken := true } = false := by
    have h0 := predefinedTokenPrinted_not_instantOrSorcery .incubator
    unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces at h0 ⊢
    exact h0
  have hc : finalizePredefinedTokenPrinted .incubator #[.addSupertypes #[.legendary]] =
      some { predefinedTokenPrinted .incubator with supertypes := #[.legendary], isToken := true } := by
    unfold finalizePredefinedTokenPrinted
    have hne : (#[CopyModification.addSupertypes #[.legendary]]).isEmpty = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, applyCopyModification,
      predefinedTokenPrinted_supertypes_empty, Array.contains, Array.any_empty]
    split
    · rename_i ht; exact absurd ht (by simp [hnot])
    · rfl
  exact ⟨_, _, hc, rfl, rfl, rfl, rfl⟩

/-- CR 111.10 sentence 3: Adding a subtype to a predefined token retains its
existing predefined subtypes (`Treasure` + `Vehicle`). -/
theorem finalizePredefinedTokenPrinted_addSubtypes :
    ∃ c, finalizePredefinedTokenPrinted .treasure #[.addSubtypes #[.vehicle]] = some c ∧
      c.subtypes = #[.treasure, .vehicle] ∧
      c.types = #[.artifact] ∧
      c.isToken = true := by
  have hneSub : (#[CardSubtype.treasure]).contains .vehicle = false := by
    have hne : CardSubtype.vehicle ≠ .treasure :=
      cardSubtype_ne_of_englishName (by unfold CardSubtype.vehicle; exact CardSubtype.ofName_englishName "Vehicle" _)
        (by unfold CardSubtype.treasure; exact CardSubtype.ofName_englishName "Treasure" _) (by decide)
    have hbeq : (CardSubtype.vehicle == CardSubtype.treasure) = false := by
      cases hv : CardSubtype.vehicle with
      | mk iv =>
        cases ht : CardSubtype.treasure with
        | mk it =>
          have hneid : iv ≠ it := fun heq => hne (by rw [hv, ht, heq])
          change (iv == it) = false
          exact beq_false_of_ne hneid
    simp [Array.contains, hbeq]
  let c : CardDef := { treasureToken with subtypes := #[.treasure, .vehicle], isToken := true }
  have hnot : cardFaceIsInstantOrSorcery c = false := by
    unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
    simp [c, treasureToken, CardType.isInstantOrSorcery]
  have hvehKind : CardSubtype.vehicle.kind = .artifact := by
    have hname : CardSubtype.vehicle.englishName = "Vehicle" := by
      unfold CardSubtype.vehicle; exact CardSubtype.ofName_englishName "Vehicle" _
    have hval : CardSubtype.vehicle.Valid := by
      unfold CardSubtype.englishName at hname
      split at hname
      · assumption
      · exact absurd hname (by decide)
    have hmem : CardSubtype.vehicle.entry hval ∈ subtypeEntries := Array.getElem_mem hval
    have hen : (CardSubtype.vehicle.entry hval).name = "Vehicle" := by
      unfold CardSubtype.englishName at hname
      simp only [hval, ↓reduceDIte] at hname
      exact hname
    rcases mem_subtypeEntries_kind hmem with ⟨names, hgrp, hin⟩
    rw [hen] at hin
    unfold CardSubtype.kind
    simp only [hval, ↓reduceDIte]
    simp only [subtypeGroups, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hgrp
    rcases hgrp with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ |
      ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · exact hk
    all_goals exact absurd hin (by decide)
  have hHasArt : (#[CardType.artifact]).contains CardType.artifact = true := by
    simp [Array.contains]; rfl
  have hc : finalizePredefinedTokenPrinted .treasure #[.addSubtypes #[.vehicle]] = some c := by
    unfold finalizePredefinedTokenPrinted
    have hne : (#[CopyModification.addSubtypes #[.vehicle]]).isEmpty = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, predefinedTokenPrinted, treasureToken,
      CardDef.powerValue, CardDef.toughnessValue, applyCopyModification, hneSub, hvehKind,
      hHasArt, Bool.not_true, Bool.false_or]
    change (if cardFaceIsInstantOrSorcery c = true then none else some c) = some c
    simp [hnot]
  exact ⟨c, hc, rfl, rfl, rfl⟩

/-- CR 111.10 sentence 3: Replacing subtypes via `.setSubtypes` sets the exact
subtypes while preserving `isToken = true` and predefined abilities (demonstrated
on Treasure, which retains its mana ability). -/
theorem finalizePredefinedTokenPrinted_setSubtypes :
    ∃ c, finalizePredefinedTokenPrinted .treasure #[.setSubtypes #[.clue]] = some c ∧
      c.subtypes = #[.clue] ∧
      c.types = #[.artifact] ∧
      c.activatedAbilities = #[ActivatedAbility.manaTapSacrificeAnyColor] ∧
      c.isToken = true := by
  let c : CardDef := { treasureToken with subtypes := #[.clue], isToken := true }
  have hnot : cardFaceIsInstantOrSorcery c = false := by
    unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
    simp [c, treasureToken, CardType.isInstantOrSorcery]
  have hc : finalizePredefinedTokenPrinted .treasure #[.setSubtypes #[.clue]] = some c := by
    unfold finalizePredefinedTokenPrinted
    have hne : (#[CopyModification.setSubtypes #[.clue]]).isEmpty = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, predefinedTokenPrinted, treasureToken,
      CardDef.powerValue, CardDef.toughnessValue, applyCopyModification]
    change (if cardFaceIsInstantOrSorcery c = true then none else some c) = some c
    simp [hnot]
  exact ⟨c, hc, rfl, rfl, rfl, rfl⟩

/-- CR 111.10 sentence 3: Adding a triggered or static ability to a predefined
token appends it while preserving all predefined characteristics. -/
theorem finalizePredefinedTokenPrinted_addTriggered_and_addStatic
    (trAb : TriggeredAbility) (stAb : StaticAbility) :
    ∃ c, finalizePredefinedTokenPrinted .walker
        #[.addAbilities #[.triggered trAb, .static stAb]] = some c ∧
      c.name = "Walker" ∧
      c.types = #[.creature] ∧
      c.subtypes = #[.zombie] ∧
      c.triggeredAbilities = #[trAb] ∧
      c.staticAbilities = #[stAb] ∧
      c.isToken = true := by
  let c : CardDef := {
    walkerToken with
    triggeredAbilities := #[trAb]
    staticAbilities := #[stAb]
    isToken := true
  }
  have hnot : cardFaceIsInstantOrSorcery c = false := by
    unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
    simp [c, walkerToken, creatureToken, CardType.isInstantOrSorcery]
  have hc : finalizePredefinedTokenPrinted .walker
      #[.addAbilities #[.triggered trAb, .static stAb]] = some c := by
    unfold finalizePredefinedTokenPrinted
    have hne : (#[CopyModification.addAbilities #[.triggered trAb, .static stAb]]).isEmpty = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, predefinedTokenPrinted, walkerToken, creatureToken,
      CardDef.powerValue, CardDef.toughnessValue, applyCopyModification, applyGrantedAbility]
    change (if cardFaceIsInstantOrSorcery c = true then none else some c) = some c
    simp [hnot]
  exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Game

/-! ### 5. CR 612 Layer-3 `HasTextChange`, `AstFold`, & `AstTransform` Contracts -/

namespace TokenSpec

/-- Empty Layer-3 text change is the identity on any predefined token spec. -/
theorem applyTextChanges_predefined_empty (p : PredefinedToken)
    (mods : Array CopyModification) :
    HasTextChange.applyTextChanges #[] (TokenSpec.predefined p mods) =
      TokenSpec.predefined p mods := rfl

end TokenSpec

/-- `AstTransform.mapTokenSpec` preserves the `PredefinedToken` tag while
mapping every characteristic modification in `mods`. -/
theorem AstTransform.mapTokenSpec_predefined (tr : AstTransform)
    (p : PredefinedToken) (mods : Array CopyModification) :
    tr.mapTokenSpec (.predefined p mods) =
      .predefined p (mods.attach.map fun ⟨m, _⟩ => tr.mapCopyModification m) := by
  unfold AstTransform.mapTokenSpec
  rfl

theorem AstTransform.mapTokenSpec_predefined_empty (tr : AstTransform)
    (p : PredefinedToken) :
    tr.mapTokenSpec (.predefined p #[]) = .predefined p #[] := by
  simp [AstTransform.mapTokenSpec]

theorem AstFold.foldTokenSpec_predefined_empty {α : Type} (f : AstFold α)
    (acc : α) (p : PredefinedToken) :
    f.foldTokenSpec acc (.predefined p #[]) = acc := by
  unfold AstFold.foldTokenSpec
  exact (ExprFold.foldArrayAttach_rel f.expr Eq (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2)
    #[] acc (fun a m _ => f.foldCopyModification a m) (fun _ _ hx => nomatch hx)).symm

/-- CR 612.2 / CR 111.10: Color-word text changes rewrite color sets used inside
predefined-token color modifications (`red` → `blue`). -/
theorem ColorSet.applyTextChanges_replaceColorWord_red_blue :
    HasTextChange.applyTextChanges #[.replaceColorWord .red .blue] (ColorSet.singleton .red) =
      ColorSet.singleton .blue := by
  decide

/-- CR 612.2 / CR 111.10: Creature-type text changes rewrite creature subtypes
used inside predefined-token subtype modifications (`Goblin` → `Elf`). -/
theorem TextChange.applySubtype_replaceCreatureType_goblin_elf :
    TextChange.applySubtype #[.replaceCreatureType .goblin .elf] .goblin = .elf :=
  TextChange.applySubtype_replaceCreatureType_hit .goblin .elf

/-! ### 6. Runtime `createKindTokens` Creation Proofs, Guards & Concrete Battlefield Witnesses -/

namespace Game

private theorem zoneKind_eq_of_beq {a b : ZoneKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem zoneObjects_empty (g : Game) (zk : ZoneKind) (hobj : g.objects = #[]) :
    g.zoneObjects zk = #[] := by
  unfold zoneObjects
  dsimp only
  split
  · cases g.stateIndex.zoneIds? zk with
    | none => simp [hobj]
    | some ids =>
      have hfind : ∀ id, g.findObject? id = none := fun id => by
        unfold findObject? findObjectIdx?
        simp only [hobj, Array.size_empty, Array.findIdx?_empty, Array.getElem?_empty]
        split
        · cases g.stateIndex.findObjIdx? id <;> rfl
        · rfl
      apply Array.ext'
      rw [Array.toList_filterMap]
      simp [hfind]
  · simp [hobj]

private theorem battlefield_empty (g : Game) (hobj : g.objects = #[]) :
    g.battlefield = #[] := by
  unfold battlefield
  rw [zoneObjects_empty g .battlefield hobj]
  rfl

private theorem zoneObjects_mem_objects (g : Game) (zk : ZoneKind) (o : GameObject)
    (h : o ∈ g.zoneObjects zk) :
    o ∈ g.objects ∧ o.zone.kind = zk := by
  unfold zoneObjects at h
  dsimp only at h
  split at h
  · cases hids : g.stateIndex.zoneIds? zk with
    | none =>
      rw [hids] at h
      have ⟨hm, hk⟩ := Array.mem_filter.mp h
      exact ⟨hm, zoneKind_eq_of_beq hk⟩
    | some ids =>
      rw [hids] at h
      rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap] at h
      rcases h with ⟨id, _, hres⟩
      cases hf : g.findObject? id with
      | none => rw [hf] at hres; cases hres
      | some o' =>
        rw [hf] at hres
        dsimp only at hres
        split at hres
        · rename_i hk
          injection hres with heq
          subst heq
          have hmemObj : o' ∈ g.objects := by
            unfold findObject? at hf
            cases hfi : g.findObjectIdx? id with
            | none => rw [hfi] at hf; cases hf
            | some idx =>
              rw [hfi] at hf
              have ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hf
              rw [← hget]
              exact Array.getElem_mem hlt
          exact ⟨hmemObj, zoneKind_eq_of_beq hk⟩
        · cases hres
  · have ⟨hm, hk⟩ := Array.mem_filter.mp h
    exact ⟨hm, zoneKind_eq_of_beq hk⟩

private theorem battlefield_mem_objects (g : Game) (o : GameObject) (h : o ∈ g.battlefield) :
    o ∈ g.objects ∧ o.zone = .battlefield ∧ o.status.phasedOut = false := by
  unfold battlefield at h
  have ⟨hz, hnp⟩ := Array.mem_filter.mp h
  have ⟨hm, hk⟩ := zoneObjects_mem_objects g .battlefield o hz
  have hzone : o.zone = .battlefield := by
    cases hzeq : o.zone <;> simp [Zone.kind, hzeq] at hk
    rfl
  have hph : o.status.phasedOut = false := by
    cases hpeq : o.status.phasedOut <;> simp [hpeq] at hnp
    rfl
  exact ⟨hm, hzone, hph⟩

private theorem battlefield_singleton (g : Game) (tok : GameObject)
    (hobj : g.objects = #[tok]) (hzone : tok.zone = .battlefield)
    (hph : tok.status.phasedOut = false)
    (hids : g.stateIndex.battlefieldIds = #[tok.id])
    (hidx : g.stateIndex.findObjIdx? tok.id = some 0) :
    g.battlefield = #[tok] := by
  have hbfEq : (ZoneKind.battlefield == ZoneKind.battlefield) = true := rfl
  have hidEq : (tok.id == tok.id) = true := by cases tok.id; exact Nat.beq_refl _
  have hfindIdx : g.findObjectIdx? tok.id = some 0 := by
    unfold findObjectIdx?
    simp only [hobj, hidx]
    split <;> simp [hidEq]
  have hfind : g.findObject? tok.id = some tok := by
    unfold findObject?
    rw [hfindIdx, hobj]
    rfl
  unfold battlefield zoneObjects
  dsimp only [StateIndex.zoneIds?]
  split
  · rw [hids]
    apply Array.ext'
    simp [hfind, hzone, hph, Zone.kind, hbfEq]
  · rw [hobj]
    apply Array.ext'
    simp [hzone, hph, Zone.kind, hbfEq]

private theorem change_recentTokenIds_objects_size (g : Game) (ids : Array ObjectId) :
    (g.change (.recentTokenIds ids)).objects.size = g.objects.size := by
  unfold Game.change Game.applyEngineEvent
  change ((g.pushEvent (GameEvent.engine g.turnNumber (.recentTokenIds ids))).applyChange
    (.engine (.recentTokenIds ids)) (some g.events.size)).objects.size = g.objects.size
  rw [(Game.applyChange_objects_renowned_step
    (g.pushEvent (GameEvent.engine g.turnNumber (.recentTokenIds ids)))
    (.engine (.recentTokenIds ids)) (some g.events.size)).1]
  unfold EngineChange.recentTokenIds Game.applyEngineChange Game.applyTaskOrBatchChange
    Game.applyBatchOrContChange Game.modifyTopFrame Game.pushEvent
  dsimp only
  split <;> rfl

private theorem logMsg_objects_size (g : Game) (msg : String) :
    (g.logMsg msg).objects.size = g.objects.size := by
  unfold Game.logMsg Game.change Game.applyEngineEvent
  change ((g.pushEvent (GameEvent.engine g.turnNumber (.logMsg msg))).applyChange
    (.engine (.logMsg msg)) (some g.events.size)).objects.size = g.objects.size
  exact (Game.applyChange_objects_renowned_step
    (g.pushEvent (GameEvent.engine g.turnNumber (.logMsg msg)))
    (.engine (.logMsg msg)) (some g.events.size)).1

/-- CR 111.5 / 111.10: When `finalizePredefinedTokenPrinted p mods = none` (for
example, modifying a predefined token to have type `instant` or `sorcery`),
`Game.createKindTokens` creates zero objects when not SBA-paused. -/
theorem createKindTokens_predefined_prohibited_objects_size (g : Game) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification) (n : Nat)
    (hpaused : g.sbaPaused = false) (hliv : g.stillInGame ctrl = true)
    (hn : n ≠ 0) (hnone : finalizePredefinedTokenPrinted p mods = none) :
    (g.createKindTokens ctrl (.predefined p mods) n).objects.size = g.objects.size := by
  unfold createKindTokens
  simp only [hpaused, hliv, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    beq_iff_eq, hn, resolveTokenPrinted?, hnone]
  rw [logMsg_objects_size, change_recentTokenIds_objects_size]

/-- Creating `0` predefined tokens creates zero objects when not SBA-paused. -/
theorem createKindTokens_predefined_zero_objects_size (g : Game) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification)
    (hpaused : g.sbaPaused = false) :
    (g.createKindTokens ctrl (.predefined p mods) 0).objects.size = g.objects.size := by
  unfold createKindTokens
  simp only [hpaused, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  split
  · exact change_recentTokenIds_objects_size g #[]
  · exact change_recentTokenIds_objects_size g #[]

/-- CR 800.4b / 111.10: A player who has left the game creates zero predefined
tokens (`objects.size` unchanged). -/
theorem createKindTokens_predefined_departed_objects_size (g : Game) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification) (n : Nat)
    (hpaused : g.sbaPaused = false) (hdep : g.stillInGame ctrl = false) :
    (g.createKindTokens ctrl (.predefined p mods) n).objects.size = g.objects.size := by
  unfold createKindTokens
  simp only [hpaused, hdep, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  split
  · exact change_recentTokenIds_objects_size g #[]
  · rw [logMsg_objects_size, change_recentTokenIds_objects_size]

/-- CR 111.5 / 111.10: Every card definition returned by `finalizePredefinedTokenPrinted`
(including Incubator's `Phyrexian Token` back face and every non-instant/sorcery
modification) is never prohibited by `Game.tokenProhibited`. -/
theorem tokenProhibited_predefined_false (g : Game) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification) (printed : CardDef)
    (hfin : finalizePredefinedTokenPrinted p mods = some printed) :
    g.tokenProhibited ctrl printed = false := by
  unfold tokenProhibited effectiveEnteringFace
  cases hbf : g.enteringBackFaceUpTarget? printed ctrl with
  | none =>
    simp [finalizePredefinedTokenPrinted_not_instantOrSorcery p mods printed hfin]
  | some bf =>
    have hof := enteringBackFaceUpTarget?_eq_some_imp_otherFace g printed bf ctrl none hbf
    rw [finalizePredefinedTokenPrinted_otherFace_eq p mods printed hfin] at hof
    have hbfNot : cardFaceIsInstantOrSorcery bf = false := by
      cases p
      all_goals first
        | (cases hof; done)
        | (cases hof;
           simp [cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery, CardDef.splitFaces,
             CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace, CardType.isInstantOrSorcery])
    simp [hbfNot]

/-- CR 111.5 / 111.10a–x: Every unmodified predefined token is unconditionally
permitted by `Game.tokenProhibited`. -/
theorem tokenProhibited_predefined_unmodified_false (g : Game) (ctrl : PlayerId)
    (p : PredefinedToken) :
    g.tokenProhibited ctrl (predefinedTokenPrinted p) = false :=
  tokenProhibited_predefined_false g ctrl p #[] (predefinedTokenPrinted p)
    (finalizePredefinedTokenPrinted_empty p)

/-- CR 111.10 / CR 111.5: For any living controller, `n > 0`, `sbaPaused = false`,
and `finalizePredefinedTokenPrinted p mods = some printed`, `Game.createKindTokens`
unconditionally resolves `printed` and delegates directly to `Game.createToken`
with `printed` and `count := n`. -/
theorem createKindTokens_predefined_live (g : Game) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification) (printed : CardDef)
    (n x : Nat) (tapped attacking : Bool) (attackingTarget : Option AttackTarget)
    (resetRecent : Bool) (cause : Option EventCause) (copyEnv : StoredEvalEnv)
    (extraCounters : CounterBag) (attachToPlayer : Option PlayerId)
    (attachToHost : Option ObjectId) (isEmbalmed : Bool)
    (hpaused : g.sbaPaused = false) (hliv : g.stillInGame ctrl = true)
    (hpos : 0 < n) (hfin : finalizePredefinedTokenPrinted p mods = some printed) :
    g.createKindTokens ctrl (.predefined p mods) n tapped attacking attackingTarget
        resetRecent cause copyEnv x extraCounters attachToPlayer attachToHost isEmbalmed =
      let g0 := if resetRecent then g.change (.recentTokenIds #[]) else g
      let resolvedTarget := g0.resolveEnteringAttackTarget? ctrl attacking attackingTarget
      (g0.createToken ctrl printed (tapped := tapped)
        (attacking := resolvedTarget.isSome) (attackingTarget := resolvedTarget)
        (extraCounters := extraCounters) (recordRecent := true) (cause := cause)
        (count := n) (attachToPlayer := attachToPlayer) (attachToHost := attachToHost)
        (isEmbalmed := isEmbalmed)).1 := by
  unfold createKindTokens
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp only [hpaused, hliv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne,
    resolveTokenPrinted?, hfin]

/-- Initial `ProposedTokenBatch` constructed by `Game.createToken` for a predefined
token resolved to `printed`. -/
def predefinedProposedBatch (ctrl : PlayerId) (printed : CardDef) (n : Nat)
    (tapped : Bool := false) (attacking : Bool := false)
    (attackingTarget : Option AttackTarget := none)
    (extraCounters : CounterBag := #[]) (attachToPlayer : Option PlayerId := none)
    (attachToHost : Option ObjectId := none) (cause : Option EventCause := none)
    (isEmbalmed : Bool := false) : ProposedTokenBatch :=
  { controller := ctrl
    printed := printed
    count := n
    tapped := tapped
    attacking := attacking
    attackingTarget := attackingTarget
    extraCounters := extraCounters
    attachToPlayer := attachToPlayer
    attachToHost := attachToHost
    cause := cause
    isEmbalmed := isEmbalmed }

/-- CR 616.1 / 111.10: When non-commuting token-creation replacements require a
player choice, `Game.createToken` on a predefined token pauses via
`promptChooseReplacement` without prematurely creating tokens. -/
theorem createToken_predefined_replacement_pause (g : Game) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification) (printed : CardDef)
    (n : Nat) (cause : Option EventCause)
    (batches : Array ProposedTokenBatch) (applied : Array ReplacementId)
    (chooser : PlayerId) (choices : Array ReplacementId)
    (hpos : 0 < n) (hpaused : g.sbaPaused = false) (hliv : g.stillInGame ctrl = true)
    (hfin : finalizePredefinedTokenPrinted p mods = some printed)
    (hrep : g.replaceTokenBatchesChoice #[predefinedProposedBatch ctrl printed n (cause := cause)]
      (applyFoodBonus := true) = (batches, applied, some (chooser, choices))) :
    (g.createToken ctrl printed (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := n) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)).1 =
      g.promptChooseReplacement chooser choices
        (.createToken ctrl printed false false none true #[] true cause n none none false) := by
  unfold createToken
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hproh := tokenProhibited_predefined_false g ctrl p mods printed hfin
  simp only [hne, hpaused, hliv, hproh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold predefinedProposedBatch at hrep
  simp only [hrep]

/-- CR 614.1a / 616.1 / 111.10: When `replaceTokenBatchesChoice` resolves without
pausing, `Game.createToken` consumes `applied`, records replacement uses, and
delegates to `createTokenBatches (expandTokenBatches batches)`. -/
theorem createToken_predefined_replacement_applied (g : Game) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification) (printed : CardDef)
    (n : Nat) (cause : Option EventCause)
    (batches : Array ProposedTokenBatch) (applied : Array ReplacementId)
    (hpos : 0 < n) (hpaused : g.sbaPaused = false) (hliv : g.stillInGame ctrl = true)
    (hfin : finalizePredefinedTokenPrinted p mods = some printed)
    (hrep : g.replaceTokenBatchesChoice #[predefinedProposedBatch ctrl printed n (cause := cause)]
      (applyFoodBonus := true) = (batches, applied, none)) :
    (g.createToken ctrl printed (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := n) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)) =
      ((g.consumeReplacementOrder applied).recordTokenReplacementUses ctrl applied cause).createTokenBatches
        (expandTokenBatches batches) (attacking := false) (attackingTarget := none)
        (extraCounters := #[]) (recordRecent := true) (cause := cause) := by
  unfold createToken
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hproh := tokenProhibited_predefined_false g ctrl p mods printed hfin
  simp only [hne, hpaused, hliv, hproh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold predefinedProposedBatch at hrep
  simp only [hrep]

private theorem forIn_list_foldl_id_predef {α β : Type} (xs : List α) (init : β)
    (step : β → α → β) :
    (forIn (m := Id) xs init (fun a acc => pure (ForInStep.yield (step acc a)))) =
      xs.foldl step init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.foldl_cons, pure, bind]
    exact ih (step init x)

/-- Expanding a singleton `ProposedTokenBatch` yields `b.count` unit batches. -/
theorem expandTokenBatches_singleton_predef (b : ProposedTokenBatch) :
    expandTokenBatches #[b] = Array.replicate b.count { b with count := 1 } := by
  unfold expandTokenBatches
  dsimp only [Id.run]
  rw [← Array.forIn_toList]
  have htoList : (#[b] : Array ProposedTokenBatch).toList = [b] := rfl
  rw [htoList]
  simp only [List.forIn_cons, List.forIn_nil, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure, bind]
  have hfold := forIn_list_foldl_id_predef (List.range' 0 b.count 1) (#[] : Array ProposedTokenBatch)
    (fun out _ => out.push { b with count := 1 })
  dsimp only [pure] at hfold
  rw [hfold]
  suffices ∀ (k s : Nat) (acc : Array ProposedTokenBatch),
      (List.range' s k 1).foldl (fun out _ => out.push { b with count := 1 }) acc =
        acc ++ Array.replicate k { b with count := 1 } by
    simpa using this b.count 0 #[]
  intro k
  induction k with
  | zero => intro s acc; simp [List.range']
  | succ k ih =>
    intro s acc
    simp only [List.range', List.foldl_cons]
    rw [ih (s + 1) (acc.push { b with count := 1 })]
    apply Array.ext'
    simp [List.replicate_succ]

theorem expandTokenBatches_singleton_one_predef (b : ProposedTokenBatch) (h1 : b.count = 1) :
    expandTokenBatches #[b] = #[b] := by
  rw [expandTokenBatches_singleton_predef, h1]
  cases b
  simp only at h1
  subst h1
  rfl

/-- CR 111.1–111.3 / 111.10: Applying `Game.applyZoneCreatedEvent` for any
predefined token snapshot (`finalizePredefinedTokenPrinted p mods = some printed`)
materializes a battlefield `GameObject` owned and controlled by `ctrl` with exact
`printed` characteristics (`isToken = true`), untapped and summoning sick. -/
theorem applyZoneCreatedEvent_predefined (g : Game) (eo : EventObject) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification) (printed : CardDef)
    (evIdx? : Option Nat)
    (hfin : finalizePredefinedTokenPrinted p mods = some printed)
    (hprinted : eo.printed = some printed)
    (hzone : eo.zone = .battlefield)
    (howner : eo.owner = ctrl)
    (hctrl : eo.controller = some ctrl)
    (hdefCtrl : eo.defaultController = some ctrl)
    (htok : eo.token = true)
    (htapped : eo.tapped = false)
    (hphased : eo.phasedOut = false)
    (hfd : eo.faceDown = false)
    (hatk : eo.attackingTarget = none)
    (hcnts : eo.counters = #[]) :
    let g' := g.applyZoneCreatedEvent eo ctrl evIdx?
    ∃ obj ∈ g'.objects,
      obj.id = eo.id.getD ⟨g.nextObjectId⟩ ∧
      obj.zone = .battlefield ∧
      obj.owner = ctrl ∧
      obj.controller = some ctrl ∧
      obj.defaultController = some ctrl ∧
      obj.printed = printed ∧
      obj.printed.isToken = true ∧
      obj.attachedTo = eo.attachedTo ∧
      obj.status.tapped = false ∧
      obj.status.summoningSick = true ∧
      obj.status.phasedOut = false ∧
      obj.status.faceDown = false ∧
      obj.status.attackingTarget = none := by
  intro g'
  dsimp only [g']
  unfold applyZoneCreatedEvent
  have histok : printed.isToken = true := finalizePredefinedTokenPrinted_isToken p mods printed hfin
  have hof : printed.otherFace.map (fun f => { f with isToken := true }) = printed.otherFace := by
    cases hbf : printed.otherFace with
    | none => rfl
    | some bf =>
      have hbfTok := finalizePredefinedTokenPrinted_otherFace_isToken p mods printed bf hfin hbf
      cases bf
      simp only at hbfTok
      subst hbfTok
      rfl
  have hcard : adjustTokenCardDef true eo.toCardDef = printed := by
    simp only [EventObject.toCardDef, hprinted, adjustTokenCardDef, hof]
    cases printed
    simp only at histok
    subst histok
    rfl
  have hownZone : Zone.battlefield.toOwnerZone ctrl = .battlefield := rfl
  have hbfEq : (Zone.battlefield == Zone.battlefield) = true := rfl
  have hbfSt : (Zone.battlefield == Zone.stack) = false := rfl
  have hins : ∀ (g1 : Game) (id : ObjectId), g1.insertIntoZoneList id .battlefield none = g1 :=
    fun _ _ => rfl
  simp only [hzone, howner, hownZone, htok, hcard, hctrl, hdefCtrl, htapped, hphased,
    hfd, hatk, hcnts, hbfEq, hbfSt, Bool.not_false, Bool.true_and,
    Bool.or_false, ↓reduceIte, Array.isEmpty_empty,
    Option.orElse_some, hins]
  have hputMem : ∀ (g1 : Game) (o : GameObject), o ∈ (g1.putObject o).objects := fun g1 o => by
    unfold Game.putObject
    dsimp only
    by_cases hsync : (g1.stateIndex.objCount == g1.objects.size) = true <;>
      (simp only [hsync, Bool.false_eq_true, ↓reduceIte];
       split
       · rename_i i hidx
         have hlt : i < g1.objects.size := by
           have h := Game.findObjectIdx?_lt _ o.id i hidx
           simpa [hsync] using h
         exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp [Array.getElem_set_self]⟩
       · simp)
  exact ⟨_, hputMem g _,
    rfl, rfl, rfl, rfl, rfl, rfl, histok, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem runReplacementLoop_empty_predef {α β : Type} (g : Game) (init : α)
    (collect : α → Array ReplacementId → Array ReplacementId → α × Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α × Array ReplacementId × Bool)
    (applied order : Array ReplacementId) (steps : Nat) (hsteps : 0 < steps)
    (hemp : collect init applied order = (init, #[])) :
    g.runReplacementLoop init collect applyChosen applied order steps =
      { state := init, applied := applied, choice? := none, remainingOrder := order } := by
  cases steps with
  | zero => omega
  | succ k =>
    unfold Game.runReplacementLoop Game.runReplacementLoopGo
    simp [hemp, Game.selectNextReplacementStep]

/-- On an empty battlefield with no active effects, `replaceTokenBatchesChoice`
produces no replacements and returns the singleton batch unchanged. -/
theorem replaceTokenBatchesChoice_empty_board (g : Game) (b : ProposedTokenBatch)
    (hobj : g.objects = #[]) (heff : g.activeEffects = #[]) (hcnt : 0 < b.count) :
    g.replaceTokenBatchesChoice #[b] (applyFoodBonus := true) = (#[b], #[], none) := by
  unfold replaceTokenBatchesChoice
  have hfilt : (#[b] : Array ProposedTokenBatch).filter (fun x => decide (x.count > 0)) = #[b] := by
    apply Array.ext'
    rw [Array.toList_filter]
    simp [hcnt]
  have hbf : g.battlefield = #[] := Game.battlefield_empty g hobj
  have hbfF : ∀ p, g.battlefield.filter p = #[] := fun p => by simp [hbf]
  have hcmd : g.zoneObjects .command = #[] := Game.zoneObjects_empty g .command hobj
  have hcmdF : ∀ p, (g.zoneObjects .command).filter p = #[] := fun p => by simp [hcmd]
  have h0 : (#[b] : Array ProposedTokenBatch)[0]? = some b := rfl
  simp only [Id.run, pure, bind, hfilt, h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hbfF, hcmdF, Array.empty_append, heff]
  rw [runReplacementLoop_empty_predef g #[b] _ _ #[] g.replacementOrder 32 (by decide)]
  · split
    · rfl
    · simp only [← Array.forIn_toList, List.forIn_nil, pure, Array.map_empty]

private theorem recordEvent_preserves_bf_and_find (ix : StateIndex) (e : GameEvent) (evIdx : Nat) :
    (ix.recordEvent e evIdx).battlefieldIds = ix.battlefieldIds ∧
    (∀ id, (ix.recordEvent e evIdx).findObjIdx? id = ix.findObjIdx? id) := by
  have hobj := StateIndex.recordEvent_objFields ix e evIdx
  constructor
  · unfold StateIndex.recordEvent
    have hfl : (ix.recordEventFlags e).battlefieldIds = ix.battlefieldIds := by
      unfold StateIndex.recordEventFlags
      cases e.change with
      | rules r =>
        cases r with
        | cast c =>
          cases c with
          | proposed _ _ _ way =>
            cases way with
            | alternative s =>
              dsimp only
              split
              · rfl
              · split
                · rfl
                · split <;> rfl
            | _ => rfl
          | announced _ _ _ _ => rfl
          | _ => rfl
        | player p => cases p <;> rfl
        | continuousEffect ce =>
          cases ce with
          | created _ sp =>
            cases sp with
            | permission _ perm _ => cases perm <;> rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl
      | engine _ => rfl
    have hstep1 : ∀ (ix1 : StateIndex), ix1.battlefieldIds = ix.battlefieldIds →
        (match e.change with
         | .rules (.continuousEffect (.created eid _)) =>
           let raw := eid.raw
           if raw < stateIndexSlotCap then
             { ix1 with effectCreatedSlots := StateIndex.setSlot ix1.effectCreatedSlots raw (evIdx + 1) }
           else
             { ix1 with effectCreatedOverflow := ix1.effectCreatedOverflow.insert eid evIdx }
         | _ => ix1).battlefieldIds = ix.battlefieldIds := by
      intro ix1 h1
      cases e.change with
      | rules r =>
        cases r with
        | continuousEffect ce =>
          cases ce with
          | created _ _ => dsimp only; split <;> exact h1
          | _ => exact h1
        | _ => exact h1
      | engine _ => exact h1
    dsimp only
    split
    · exact hstep1 _ hfl
    · split
      · split <;> exact hstep1 _ hfl
      · exact hstep1 _ hfl
  · intro id
    unfold StateIndex.findObjIdx?
    rw [hobj.2.1, hobj.2.2]

private theorem recordEvent_engine_flags (ix : StateIndex) (turn : Nat) (ec : EngineChange)
    (evIdx : Nat) :
    (ix.recordEvent (GameEvent.engine turn ec) evIdx).indexedEventsSize = evIdx + 1 ∧
    (ix.recordEvent (GameEvent.engine turn ec) evIdx).hasBlitzCast = ix.hasBlitzCast ∧
    (ix.recordEvent (GameEvent.engine turn ec) evIdx).hasDashCast = ix.hasDashCast := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (unfold StateIndex.recordEvent; dsimp only;
     split
     · rename_i hz
       have h0 : evIdx = 0 := beq_iff_eq.mp hz
       subst h0
       rfl
     · split
       · split <;> rfl
       · rfl)

private theorem rebuildEventsLoop_battlefieldIds (cur : StateIndex) (evs : Array GameEvent) (i : Nat) :
    (StateIndex.rebuildEventsLoop cur evs i).battlefieldIds = cur.battlefieldIds := by
  unfold StateIndex.rebuildEventsLoop
  split
  · rename_i hi
    have ih := rebuildEventsLoop_battlefieldIds (cur.recordEvent evs[i] i) evs (i + 1)
    exact ih.trans (recordEvent_preserves_bf_and_find cur evs[i] i).1
  · rfl
termination_by evs.size - i

private theorem pushEvent_preserves_bf_and_find (g : Game) (e : GameEvent) :
    (g.pushEvent e).stateIndex.battlefieldIds = g.stateIndex.battlefieldIds ∧
    (∀ id, (g.pushEvent e).stateIndex.findObjIdx? id = g.stateIndex.findObjIdx? id) := by
  unfold Game.pushEvent
  dsimp only
  split
  · exact recordEvent_preserves_bf_and_find g.stateIndex e g.events.size
  · have hobj := StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e)
    constructor
    · unfold StateIndex.rebuildEvents
      exact rebuildEventsLoop_battlefieldIds g.stateIndex.clearEventCaches (g.events.push e) 0
    · intro id
      unfold StateIndex.findObjIdx?
      rw [hobj.2.1, hobj.2.2]

private theorem pushInBatch_preserves_clean (batchId : BatchId) (g : Game) (ev : GameEvent)
    (hchg : ∀ (g1 : Game) (idx : Option Nat),
      (g1.applyChange ev.change idx).objects = g1.objects ∧
      (g1.applyChange ev.change idx).activeEffects = g1.activeEffects ∧
      (g1.applyChange ev.change idx).pendingPfeCheck = g1.pendingPfeCheck ∧
      (g1.applyChange ev.change idx).queuedLinkedExile = g1.queuedLinkedExile ∧
      (g1.applyChange ev.change idx).currentBatch = g1.currentBatch ∧
      (g1.applyChange ev.change idx).stateIndex.battlefieldIds = g1.stateIndex.battlefieldIds ∧
      (∀ id, (g1.applyChange ev.change idx).stateIndex.findObjIdx? id = g1.stateIndex.findObjIdx? id) ∧
      ((∀ pl ∈ (g1.applyChange ev.change idx).players, pl.ringBearerId = none) ↔
        (∀ pl ∈ g1.players, pl.ringBearerId = none))) :
    (pushInBatch batchId g ev).objects = g.objects ∧
    (pushInBatch batchId g ev).activeEffects = g.activeEffects ∧
    (pushInBatch batchId g ev).pendingPfeCheck = g.pendingPfeCheck ∧
    (pushInBatch batchId g ev).queuedLinkedExile = g.queuedLinkedExile ∧
    (pushInBatch batchId g ev).currentBatch = g.currentBatch ∧
    (pushInBatch batchId g ev).stateIndex.battlefieldIds = g.stateIndex.battlefieldIds ∧
    (∀ id, (pushInBatch batchId g ev).stateIndex.findObjIdx? id = g.stateIndex.findObjIdx? id) ∧
    ((∀ pl ∈ (pushInBatch batchId g ev).players, pl.ringBearerId = none) ↔
      (∀ pl ∈ g.players, pl.ringBearerId = none)) := by
  unfold pushInBatch
  cases ev with
  | rules turn re cause b =>
    dsimp only [GameEvent.withBatch, GameEvent.change]
    let ev' := GameEvent.rules turn re cause (some batchId)
    let g1 : Game := { g.pushEvent ev' with nextBatchId := max g.nextBatchId (batchId.raw + 1) }
    have hc := hchg g1 (some g.events.size)
    have hpe := pushEvent_preserves_bf_and_find g ev'
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
      hc.2.2.2.2.2.1.trans hpe.1, fun id => (hc.2.2.2.2.2.2.1 id).trans (hpe.2 id),
      hc.2.2.2.2.2.2.2⟩
  | engine turn ec b =>
    dsimp only [GameEvent.change]
    let ev' := GameEvent.engine turn ec b
    let g1 : Game := { g.pushEvent ev' with nextBatchId := g.nextBatchId }
    have hc := hchg g1 (some g.events.size)
    have hpe := pushEvent_preserves_bf_and_find g ev'
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
      hc.2.2.2.2.2.1.trans hpe.1, fun id => (hc.2.2.2.2.2.2.1 id).trans (hpe.2 id),
      hc.2.2.2.2.2.2.2⟩

private theorem applyChange_logMsg_eq (g : Game) (msg : String) (idx : Option Nat) :
    g.applyChange (.engine (.logMsg msg)) idx = { g with log := g.log.push msg } := rfl

private theorem applyChange_logMsg_clean (g : Game) (msg : String) (idx : Option Nat) :
    (g.applyChange (.engine (.logMsg msg)) idx).objects = g.objects ∧
    (g.applyChange (.engine (.logMsg msg)) idx).activeEffects = g.activeEffects ∧
    (g.applyChange (.engine (.logMsg msg)) idx).pendingPfeCheck = g.pendingPfeCheck ∧
    (g.applyChange (.engine (.logMsg msg)) idx).queuedLinkedExile = g.queuedLinkedExile ∧
    (g.applyChange (.engine (.logMsg msg)) idx).players = g.players ∧
    (g.applyChange (.engine (.logMsg msg)) idx).sbaPaused = g.sbaPaused ∧
    (g.applyChange (.engine (.logMsg msg)) idx).currentBatch = g.currentBatch ∧
    (g.applyChange (.engine (.logMsg msg)) idx).continuations = g.continuations ∧
    (g.applyChange (.engine (.logMsg msg)) idx).pending = g.pending ∧
    (g.applyChange (.engine (.logMsg msg)) idx).over = g.over ∧
    (g.applyChange (.engine (.logMsg msg)) idx).stateIndex = g.stateIndex := by
  rw [applyChange_logMsg_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem applyChange_setPausedBatchCause_eq (g : Game) (c : Option EventCause) (idx : Option Nat) :
    g.applyChange (.engine (.setPausedBatchCause c)) idx =
      match g.currentBatch with
      | some (bid, _) => { g with currentBatch := some (bid, c) }
      | none => g := rfl

private theorem logMsg_clean (g : Game) (msg : String) :
    (g.logMsg msg).objects = g.objects ∧
    (g.logMsg msg).activeEffects = g.activeEffects ∧
    (g.logMsg msg).pendingPfeCheck = g.pendingPfeCheck ∧
    (g.logMsg msg).queuedLinkedExile = g.queuedLinkedExile ∧
    (g.logMsg msg).players = g.players ∧
    (g.logMsg msg).sbaPaused = g.sbaPaused ∧
    (g.logMsg msg).currentBatch = g.currentBatch ∧
    (g.logMsg msg).continuations = g.continuations ∧
    (g.logMsg msg).pending = g.pending ∧
    (g.logMsg msg).over = g.over ∧
    (g.logMsg msg).stateIndex.battlefieldIds = g.stateIndex.battlefieldIds ∧
    (∀ id, (g.logMsg msg).stateIndex.findObjIdx? id = g.stateIndex.findObjIdx? id) := by
  unfold Game.logMsg Game.change Game.applyEngineEvent
  dsimp only
  let ev := GameEvent.engine g.turnNumber (.logMsg msg)
  have hc := applyChange_logMsg_clean (g.pushEvent ev) msg (some g.events.size)
  have hpe := pushEvent_preserves_bf_and_find g ev
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · change ((g.pushEvent ev).applyChange (.engine (.logMsg msg)) (some g.events.size)).stateIndex.battlefieldIds = _
    rw [hc.2.2.2.2.2.2.2.2.2.2]; exact hpe.1
  · intro id
    change ((g.pushEvent ev).applyChange (.engine (.logMsg msg)) (some g.events.size)).stateIndex.findObjIdx? id = _
    rw [hc.2.2.2.2.2.2.2.2.2.2]; exact hpe.2 id

private theorem applyChange_gainedDesignation_clean (g : Game) (p : PlayerId)
    (d : PlayerDesignation) (idx : Option Nat) :
    (g.applyChange (.rules (.player (.gainedDesignation p d))) idx).objects = g.objects ∧
    (g.applyChange (.rules (.player (.gainedDesignation p d))) idx).activeEffects = g.activeEffects ∧
    (g.applyChange (.rules (.player (.gainedDesignation p d))) idx).pendingPfeCheck = g.pendingPfeCheck ∧
    (g.applyChange (.rules (.player (.gainedDesignation p d))) idx).queuedLinkedExile = g.queuedLinkedExile ∧
    (g.applyChange (.rules (.player (.gainedDesignation p d))) idx).currentBatch = g.currentBatch ∧
    (g.applyChange (.rules (.player (.gainedDesignation p d))) idx).stateIndex.battlefieldIds = g.stateIndex.battlefieldIds ∧
    (∀ id, (g.applyChange (.rules (.player (.gainedDesignation p d))) idx).stateIndex.findObjIdx? id = g.stateIndex.findObjIdx? id) ∧
    ((∀ pl ∈ (g.applyChange (.rules (.player (.gainedDesignation p d))) idx).players, pl.ringBearerId = none) ↔
      (∀ pl ∈ g.players, pl.ringBearerId = none)) := by
  have hEq : g.applyChange (.rules (.player (.gainedDesignation p d))) idx =
      g.applyRulesEvent (.player (.gainedDesignation p d)) idx := rfl
  rw [hEq]
  unfold Game.applyRulesEvent Game.applyPlayerEvent Game.applyPlayerStatusEvent
    Game.applyPlayerRingMonarchDesignationEvent
  dsimp only
  split
  · rename_i hlt
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
    have hrbF : ∀ pl : Player, (match d with
        | .citysBlessing => { pl with citysBlessing := true }
        | .enduringStory => { pl with enduringStory := true }
        | .initiative => { pl with hasInitiative := true }).ringBearerId = pl.ringBearerId := by
      intro pl; cases d <;> rfl
    let pl' : Player :=
      match d with
      | .citysBlessing => { g.players[p.idx]'hlt with citysBlessing := true }
      | .enduringStory => { g.players[p.idx]'hlt with enduringStory := true }
      | .initiative => { g.players[p.idx]'hlt with hasInitiative := true }
    constructor
    · intro h pl hmem
      rw [Array.mem_iff_getElem] at hmem
      rcases hmem with ⟨i, hi, rfl⟩
      by_cases hik : i = p.idx
      · subst hik
        have hmem' : pl' ∈ g.players.set p.idx pl' hlt :=
          Array.mem_iff_getElem.mpr ⟨p.idx, by simpa using hlt, Array.getElem_set_self (xs := g.players) (i := p.idx) (v := pl') hlt⟩
        rw [← hrbF (g.players[p.idx]'hlt)]
        exact h pl' hmem'
      · have hmem' : g.players[i]'hi ∈ g.players.set p.idx pl' hlt := by
          rw [Array.mem_iff_getElem]
          refine ⟨i, by simpa using hi, ?_⟩
          exact Array.getElem_set_ne hlt hi (Ne.symm hik)
        exact h _ hmem'
    · intro h pl hmem
      rw [Array.mem_iff_getElem] at hmem
      rcases hmem with ⟨i, hi, rfl⟩
      by_cases hik : i = p.idx
      · subst hik
        simp only [Array.getElem_set_self]
        cases d <;> exact h (g.players[p.idx]'hlt) (Array.getElem_mem hlt)
      · have hi' : i < g.players.size := by simpa using hi
        rw [Array.getElem_set_ne hlt hi' (Ne.symm hik)]
        exact h _ (Array.getElem_mem hi')
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, Iff.rfl⟩

private theorem applyChange_delayedTriggerConsumed_clean (g : Game) (dt : DelayedTrigger)
    (idx : Option Nat) :
    (g.applyChange (.rules (.delayedTrigger (.consumed dt))) idx).objects = g.objects ∧
    (g.applyChange (.rules (.delayedTrigger (.consumed dt))) idx).activeEffects = g.activeEffects ∧
    (g.applyChange (.rules (.delayedTrigger (.consumed dt))) idx).pendingPfeCheck = g.pendingPfeCheck ∧
    (g.applyChange (.rules (.delayedTrigger (.consumed dt))) idx).queuedLinkedExile = g.queuedLinkedExile ∧
    (g.applyChange (.rules (.delayedTrigger (.consumed dt))) idx).currentBatch = g.currentBatch ∧
    (g.applyChange (.rules (.delayedTrigger (.consumed dt))) idx).stateIndex = g.stateIndex ∧
    (g.applyChange (.rules (.delayedTrigger (.consumed dt))) idx).players = g.players := by
  have h1 : (g.applyRulesEvent (.delayedTrigger (.consumed dt)) idx).objects = g.objects ∧
      (g.applyRulesEvent (.delayedTrigger (.consumed dt)) idx).activeEffects = g.activeEffects ∧
      (g.applyRulesEvent (.delayedTrigger (.consumed dt)) idx).pendingPfeCheck = g.pendingPfeCheck ∧
      (g.applyRulesEvent (.delayedTrigger (.consumed dt)) idx).queuedLinkedExile = g.queuedLinkedExile ∧
      (g.applyRulesEvent (.delayedTrigger (.consumed dt)) idx).currentBatch = g.currentBatch ∧
      (g.applyRulesEvent (.delayedTrigger (.consumed dt)) idx).stateIndex = g.stateIndex ∧
      (g.applyRulesEvent (.delayedTrigger (.consumed dt)) idx).players = g.players := by
    unfold Game.applyRulesEvent Game.applyDelayedTriggerEvent
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEq : g.applyChange (.rules (.delayedTrigger (.consumed dt))) idx =
      g.applyRulesEvent (.delayedTrigger (.consumed dt)) idx := rfl
  rw [hEq]
  exact h1

private theorem applyChange_triggered_clean (g : Game) (src : EventObject) (ctrl : PlayerId)
    (ab : TriggeredAbility) (orig : BatchId) (delayed : Bool) (grantorId? : Option ObjectId)
    (idx : Option Nat) :
    (g.applyChange (.rules (.triggerQueue (.triggered src ctrl ab orig delayed grantorId?))) idx).objects = g.objects ∧
    (g.applyChange (.rules (.triggerQueue (.triggered src ctrl ab orig delayed grantorId?))) idx).activeEffects = g.activeEffects ∧
    (g.applyChange (.rules (.triggerQueue (.triggered src ctrl ab orig delayed grantorId?))) idx).pendingPfeCheck = g.pendingPfeCheck ∧
    (g.applyChange (.rules (.triggerQueue (.triggered src ctrl ab orig delayed grantorId?))) idx).queuedLinkedExile = g.queuedLinkedExile ∧
    (g.applyChange (.rules (.triggerQueue (.triggered src ctrl ab orig delayed grantorId?))) idx).currentBatch = g.currentBatch ∧
    (g.applyChange (.rules (.triggerQueue (.triggered src ctrl ab orig delayed grantorId?))) idx).stateIndex = g.stateIndex ∧
    (g.applyChange (.rules (.triggerQueue (.triggered src ctrl ab orig delayed grantorId?))) idx).players = g.players := by
  unfold Game.applyChange Game.applyRulesEvent Game.applyTriggerQueueEvent
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem applyChange_waitingTriggers_clean (g : Game) (wts : Array WaitingTrigger)
    (idx : Option Nat) :
    (g.applyChange (.engine (.waitingTriggers wts)) idx).objects = g.objects ∧
    (g.applyChange (.engine (.waitingTriggers wts)) idx).activeEffects = g.activeEffects ∧
    (g.applyChange (.engine (.waitingTriggers wts)) idx).pendingPfeCheck = g.pendingPfeCheck ∧
    (g.applyChange (.engine (.waitingTriggers wts)) idx).queuedLinkedExile = g.queuedLinkedExile ∧
    (g.applyChange (.engine (.waitingTriggers wts)) idx).currentBatch = g.currentBatch ∧
    (g.applyChange (.engine (.waitingTriggers wts)) idx).stateIndex = g.stateIndex ∧
    (g.applyChange (.engine (.waitingTriggers wts)) idx).players = g.players := by
  unfold Game.applyChange Game.applyEngineChange Game.applyQueueLogPfeChange Game.applyQueueLogChange
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem applyChange_enqueueWaitingTriggers_clean (g : Game) (wts : Array WaitingTrigger)
    (idx : Option Nat) :
    (g.applyChange (.engine (.enqueueWaitingTriggers wts)) idx).objects = g.objects ∧
    (g.applyChange (.engine (.enqueueWaitingTriggers wts)) idx).activeEffects = g.activeEffects ∧
    (g.applyChange (.engine (.enqueueWaitingTriggers wts)) idx).pendingPfeCheck = g.pendingPfeCheck ∧
    (g.applyChange (.engine (.enqueueWaitingTriggers wts)) idx).queuedLinkedExile = g.queuedLinkedExile ∧
    (g.applyChange (.engine (.enqueueWaitingTriggers wts)) idx).currentBatch = g.currentBatch ∧
    (g.applyChange (.engine (.enqueueWaitingTriggers wts)) idx).stateIndex = g.stateIndex ∧
    (g.applyChange (.engine (.enqueueWaitingTriggers wts)) idx).players = g.players := by
  have h1 : (g.applyEngineChange (.enqueueWaitingTriggers wts) idx).objects = g.objects ∧
      (g.applyEngineChange (.enqueueWaitingTriggers wts) idx).activeEffects = g.activeEffects ∧
      (g.applyEngineChange (.enqueueWaitingTriggers wts) idx).pendingPfeCheck = g.pendingPfeCheck ∧
      (g.applyEngineChange (.enqueueWaitingTriggers wts) idx).queuedLinkedExile = g.queuedLinkedExile ∧
      (g.applyEngineChange (.enqueueWaitingTriggers wts) idx).currentBatch = g.currentBatch ∧
      (g.applyEngineChange (.enqueueWaitingTriggers wts) idx).stateIndex = g.stateIndex ∧
      (g.applyEngineChange (.enqueueWaitingTriggers wts) idx).players = g.players := by
    unfold Game.applyEngineChange Game.applyQueueLogPfeChange Game.applyQueueLogChange
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEq : g.applyChange (.engine (.enqueueWaitingTriggers wts)) idx =
      g.applyEngineChange (.enqueueWaitingTriggers wts) idx := rfl
  rw [hEq]
  exact h1

private theorem closeBatchPlayerDesignations_clean (batchId : BatchId) (g : Game) (pl : Player) :
    (closeBatchPlayerDesignations batchId g pl).objects = g.objects ∧
    (closeBatchPlayerDesignations batchId g pl).activeEffects = g.activeEffects ∧
    (closeBatchPlayerDesignations batchId g pl).pendingPfeCheck = g.pendingPfeCheck ∧
    (closeBatchPlayerDesignations batchId g pl).queuedLinkedExile = g.queuedLinkedExile ∧
    (closeBatchPlayerDesignations batchId g pl).currentBatch = g.currentBatch ∧
    (closeBatchPlayerDesignations batchId g pl).stateIndex.battlefieldIds = g.stateIndex.battlefieldIds ∧
    (∀ id, (closeBatchPlayerDesignations batchId g pl).stateIndex.findObjIdx? id = g.stateIndex.findObjIdx? id) ∧
    ((∀ q ∈ (closeBatchPlayerDesignations batchId g pl).players, q.ringBearerId = none) ↔
      (∀ q ∈ g.players, q.ringBearerId = none)) := by
  unfold closeBatchPlayerDesignations
  have step1 : ∀ (g1 : Game) (d : PlayerDesignation) (msg : String),
      let g2 := pushInBatch batchId (pushInBatch batchId g1 (GameEvent.gainedDesignation g1.turnNumber pl.id d (cause := some (.gameRule .staticAbility))))
        (GameEvent.engine (pushInBatch batchId g1 (GameEvent.gainedDesignation g1.turnNumber pl.id d (cause := some (.gameRule .staticAbility)))).turnNumber (.logMsg msg))
      g2.objects = g1.objects ∧ g2.activeEffects = g1.activeEffects ∧
      g2.pendingPfeCheck = g1.pendingPfeCheck ∧ g2.queuedLinkedExile = g1.queuedLinkedExile ∧
      g2.currentBatch = g1.currentBatch ∧
      g2.stateIndex.battlefieldIds = g1.stateIndex.battlefieldIds ∧
      (∀ id, g2.stateIndex.findObjIdx? id = g1.stateIndex.findObjIdx? id) ∧
      ((∀ q ∈ g2.players, q.ringBearerId = none) ↔ (∀ q ∈ g1.players, q.ringBearerId = none)) := by
    intro g1 d msg
    let gMid := pushInBatch batchId g1 (GameEvent.gainedDesignation g1.turnNumber pl.id d (cause := some (.gameRule .staticAbility)))
    have h1 := pushInBatch_preserves_clean batchId g1
      (GameEvent.gainedDesignation g1.turnNumber pl.id d (cause := some (.gameRule .staticAbility)))
      (fun g0 idx => applyChange_gainedDesignation_clean g0 pl.id d idx)
    have h2 := pushInBatch_preserves_clean batchId gMid
      (GameEvent.engine gMid.turnNumber (.logMsg msg))
      (fun g0 idx => by
        dsimp only [GameEvent.change]
        have hm := applyChange_logMsg_clean g0 msg idx
        exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.2.2.1,
          by rw [hm.2.2.2.2.2.2.2.2.2.2], fun id => by rw [hm.2.2.2.2.2.2.2.2.2.2],
          by rw [hm.2.2.2.2.1]⟩)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
      h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
      h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
      fun id => (h2.2.2.2.2.2.2.1 id).trans (h1.2.2.2.2.2.2.1 id),
      h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩
  dsimp only
  split <;> split
  · let gA :=
      pushInBatch batchId
        (pushInBatch batchId g (GameEvent.gainedDesignation g.turnNumber pl.id .enduringStory
          (cause := some (.gameRule .staticAbility))))
        (GameEvent.engine (pushInBatch batchId g (GameEvent.gainedDesignation g.turnNumber pl.id .enduringStory
          (cause := some (.gameRule .staticAbility)))).turnNumber
          (.logMsg s!"{(pushInBatch batchId g (GameEvent.gainedDesignation g.turnNumber pl.id .enduringStory (cause := some (.gameRule .staticAbility)))).playerName pl.id} has an enduring story"))
    have ha := step1 g .enduringStory
      s!"{(pushInBatch batchId g (GameEvent.gainedDesignation g.turnNumber pl.id .enduringStory (cause := some (.gameRule .staticAbility)))).playerName pl.id} has an enduring story"
    have hb := step1 gA .citysBlessing
      s!"{(pushInBatch batchId gA (GameEvent.gainedDesignation gA.turnNumber pl.id .citysBlessing (cause := some (.gameRule .staticAbility)))).playerName pl.id} has the city's blessing"
    exact ⟨hb.1.trans ha.1, hb.2.1.trans ha.2.1, hb.2.2.1.trans ha.2.2.1,
      hb.2.2.2.1.trans ha.2.2.2.1, hb.2.2.2.2.1.trans ha.2.2.2.2.1,
      hb.2.2.2.2.2.1.trans ha.2.2.2.2.2.1,
      fun id => (hb.2.2.2.2.2.2.1 id).trans (ha.2.2.2.2.2.2.1 id),
      hb.2.2.2.2.2.2.2.trans ha.2.2.2.2.2.2.2⟩
  · exact step1 g .enduringStory _
  · exact step1 g .citysBlessing _
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, Iff.rfl⟩

private theorem recordTriggeredWithOrigin_clean (g : Game) (src : EventObject)
    (ctrl : PlayerId) (ab : TriggeredAbility) (orig : BatchId)
    (grantorId? : Option ObjectId := none) :
    (g.recordTriggeredWithOrigin src ctrl ab orig grantorId?).objects = g.objects ∧
    (g.recordTriggeredWithOrigin src ctrl ab orig grantorId?).activeEffects = g.activeEffects ∧
    (g.recordTriggeredWithOrigin src ctrl ab orig grantorId?).pendingPfeCheck = g.pendingPfeCheck ∧
    (g.recordTriggeredWithOrigin src ctrl ab orig grantorId?).queuedLinkedExile = g.queuedLinkedExile ∧
    (g.recordTriggeredWithOrigin src ctrl ab orig grantorId?).currentBatch = g.currentBatch ∧
    (g.recordTriggeredWithOrigin src ctrl ab orig grantorId?).stateIndex.battlefieldIds = g.stateIndex.battlefieldIds ∧
    (∀ id, (g.recordTriggeredWithOrigin src ctrl ab orig grantorId?).stateIndex.findObjIdx? id = g.stateIndex.findObjIdx? id) ∧
    (g.recordTriggeredWithOrigin src ctrl ab orig grantorId?).players = g.players := by
  unfold Game.recordTriggeredWithOrigin
  dsimp only [GameEvent.triggered, GameEvent.withBatch, GameEvent.change]
  let ev := (GameEvent.triggered g.turnNumber src ctrl ab orig (grantorId? := grantorId?)).withBatch orig
  let g1 : Game := { g.pushEvent ev with nextBatchId := max g.nextBatchId (orig.raw + 1) }
  have hc := applyChange_triggered_clean g1 src ctrl ab orig false grantorId? (some g.events.size)
  have hpe := pushEvent_preserves_bf_and_find g ev
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
    hc.2.2.2.2.2.1 ▸ hpe.1,
    fun id => hc.2.2.2.2.2.1 ▸ hpe.2 id,
    hc.2.2.2.2.2.2⟩

/-- Closing a batch on a clean non-combat, non-World battlefield with no ring-bearers
and an empty pre-batch board preserves `objects`, `activeEffects`, `pendingPfeCheck`,
`queuedLinkedExile`, `currentBatch`, and `stateIndex` object lookups verbatim. -/
theorem closeBatch_preserves_objects_clean (g : Game) (pre : GameSnapshot)
    (batchId : BatchId) (batchEvents : Array GameEvent)
    (hpreObj : pre.objects = #[])
    (hrb : ∀ pl ∈ g.players, pl.ringBearerId = none)
    (hclean : ∀ o ∈ g.objects,
      o.status.attackingTarget = none ∧ o.status.blocking = #[] ∧
      o.status.worldSupertypeSince = none)
    (hnoWorld : ∀ (g2 : Game) (o : GameObject),
      g2.objects = g.objects → g2.activeEffects = g.activeEffects →
      (∀ pl ∈ g2.players, pl.ringBearerId = none) →
      o ∈ g.objects → g2.hasSupertype o .world = false) :
    (g.closeBatch pre batchId batchEvents).objects = g.objects ∧
    (g.closeBatch pre batchId batchEvents).activeEffects = g.activeEffects ∧
    (g.closeBatch pre batchId batchEvents).pendingPfeCheck = g.pendingPfeCheck ∧
    (g.closeBatch pre batchId batchEvents).queuedLinkedExile = g.queuedLinkedExile ∧
    (g.closeBatch pre batchId batchEvents).currentBatch = g.currentBatch ∧
    (g.closeBatch pre batchId batchEvents).stateIndex.battlefieldIds = g.stateIndex.battlefieldIds ∧
    (∀ id, (g.closeBatch pre batchId batchEvents).stateIndex.findObjIdx? id = g.stateIndex.findObjIdx? id) := by
  unfold closeBatch
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hdes : ∀ (ps : List Player) (acc : Game),
        let r := ps.foldl (closeBatchPlayerDesignations batchId) acc
        r.objects = acc.objects ∧ r.activeEffects = acc.activeEffects ∧
        r.pendingPfeCheck = acc.pendingPfeCheck ∧ r.queuedLinkedExile = acc.queuedLinkedExile ∧
        r.currentBatch = acc.currentBatch ∧
        r.stateIndex.battlefieldIds = acc.stateIndex.battlefieldIds ∧
        (∀ id, r.stateIndex.findObjIdx? id = acc.stateIndex.findObjIdx? id) ∧
        ((∀ q ∈ r.players, q.ringBearerId = none) ↔ (∀ q ∈ acc.players, q.ringBearerId = none)) := by
      intro ps
      induction ps with
      | nil => intro acc; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, Iff.rfl⟩
      | cons pl ps ih =>
        intro acc
        simp only [List.foldl_cons]
        have h1 := closeBatchPlayerDesignations_clean batchId acc pl
        have h2 := ih (closeBatchPlayerDesignations batchId acc pl)
        exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
          h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
          h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
          fun id => (h2.2.2.2.2.2.2.1 id).trans (h1.2.2.2.2.2.2.1 id),
          h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩
    let g1 := g.players.foldl (closeBatchPlayerDesignations batchId) g
    have hg1 : g1.objects = g.objects ∧ g1.activeEffects = g.activeEffects ∧
        g1.pendingPfeCheck = g.pendingPfeCheck ∧ g1.queuedLinkedExile = g.queuedLinkedExile ∧
        g1.currentBatch = g.currentBatch ∧
        g1.stateIndex.battlefieldIds = g.stateIndex.battlefieldIds ∧
        (∀ id, g1.stateIndex.findObjIdx? id = g.stateIndex.findObjIdx? id) ∧
        (∀ q ∈ g1.players, q.ringBearerId = none) := by
      have h := hdes g.players.toList g
      dsimp only at h
      rw [Array.foldl_toList] at h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.mpr hrb⟩
    have htrig : ∀ (gC : Game) (wts : Array WaitingTrigger),
        let gT :=
          if wts.isEmpty then gC
          else
            let firedDelayed := wts.filterMap (fun wt =>
              match wt.delayedTrigger with
              | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none
              | none => none)
            let gA := firedDelayed.foldl (closeBatchConsumeDelayed batchId) gC
            let preWaiting := gA.waitingTriggers
            let res := wts.foldl (closeBatchEnqueueStep batchId preWaiting)
              (gA, #[], (#[] : Array (ObjectId × TriggeredAbility)))
            if res.2.1.isEmpty then res.1 else res.1.enqueueWaitingTriggers res.2.1
        gT.objects = gC.objects ∧ gT.activeEffects = gC.activeEffects ∧
        gT.pendingPfeCheck = gC.pendingPfeCheck ∧ gT.queuedLinkedExile = gC.queuedLinkedExile ∧
        gT.currentBatch = gC.currentBatch ∧
        gT.stateIndex.battlefieldIds = gC.stateIndex.battlefieldIds ∧
        (∀ id, gT.stateIndex.findObjIdx? id = gC.stateIndex.findObjIdx? id) ∧
        gT.players = gC.players := by
      intro gC wts
      dsimp only
      split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
      · have hcd : ∀ (xs : List (PlayerId × DelayedTriggerKind × EventCause)) (acc : Game),
            let r := xs.foldl (closeBatchConsumeDelayed batchId) acc
            r.objects = acc.objects ∧ r.activeEffects = acc.activeEffects ∧
            r.pendingPfeCheck = acc.pendingPfeCheck ∧ r.queuedLinkedExile = acc.queuedLinkedExile ∧
            r.currentBatch = acc.currentBatch ∧
            r.stateIndex.battlefieldIds = acc.stateIndex.battlefieldIds ∧
            (∀ id, r.stateIndex.findObjIdx? id = acc.stateIndex.findObjIdx? id) ∧
            r.players = acc.players := by
          intro xs; induction xs with
          | nil => intro acc; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
          | cons item xs ih =>
            intro acc
            simp only [List.foldl_cons]
            have h1 : let acc' := closeBatchConsumeDelayed batchId acc item
                acc'.objects = acc.objects ∧ acc'.activeEffects = acc.activeEffects ∧
                acc'.pendingPfeCheck = acc.pendingPfeCheck ∧ acc'.queuedLinkedExile = acc.queuedLinkedExile ∧
                acc'.currentBatch = acc.currentBatch ∧
                acc'.stateIndex.battlefieldIds = acc.stateIndex.battlefieldIds ∧
                (∀ id, acc'.stateIndex.findObjIdx? id = acc.stateIndex.findObjIdx? id) ∧
                acc'.players = acc.players := by
              rcases item with ⟨ctrl, k, c⟩
              unfold closeBatchConsumeDelayed
              dsimp only
              split
              · rename_i dt _
                have hp := pushInBatch_preserves_clean batchId acc
                  (GameEvent.delayedTriggerConsumed acc.turnNumber dt)
                  (fun g0 idx => by
                    dsimp only [GameEvent.delayedTriggerConsumed, GameEvent.change]
                    have hc := applyChange_delayedTriggerConsumed_clean g0 dt idx
                    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
                      by rw [hc.2.2.2.2.2.1], fun id => by rw [hc.2.2.2.2.2.1],
                      by rw [hc.2.2.2.2.2.2]⟩)
                have hpl : (pushInBatch batchId acc (GameEvent.delayedTriggerConsumed acc.turnNumber dt)).players = acc.players := by
                  unfold pushInBatch
                  dsimp only [GameEvent.withBatch, GameEvent.delayedTriggerConsumed, GameEvent.change]
                  exact (applyChange_delayedTriggerConsumed_clean _ dt _).2.2.2.2.2.2
                exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
                  hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hpl⟩
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
            have h2 := ih (closeBatchConsumeDelayed batchId acc item)
            exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
              h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
              h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
              fun id => (h2.2.2.2.2.2.2.1 id).trans (h1.2.2.2.2.2.2.1 id),
              h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩
        have henqStep : ∀ (preW : Array WaitingTrigger) (xs : List WaitingTrigger)
            (st : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)),
            let r := (xs.foldl (closeBatchEnqueueStep batchId preW) st).1
            r.objects = st.1.objects ∧ r.activeEffects = st.1.activeEffects ∧
            r.pendingPfeCheck = st.1.pendingPfeCheck ∧ r.queuedLinkedExile = st.1.queuedLinkedExile ∧
            r.currentBatch = st.1.currentBatch ∧
            r.stateIndex.battlefieldIds = st.1.stateIndex.battlefieldIds ∧
            (∀ id, r.stateIndex.findObjIdx? id = st.1.stateIndex.findObjIdx? id) ∧
            r.players = st.1.players := by
          intro preW xs
          induction xs with
          | nil => intro st; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
          | cons wt xs ih =>
            intro st
            simp only [List.foldl_cons]
            have h1 : let acc' := (closeBatchEnqueueStep batchId preW st wt).1
                acc'.objects = st.1.objects ∧ acc'.activeEffects = st.1.activeEffects ∧
                acc'.pendingPfeCheck = st.1.pendingPfeCheck ∧ acc'.queuedLinkedExile = st.1.queuedLinkedExile ∧
                acc'.currentBatch = st.1.currentBatch ∧
                acc'.stateIndex.battlefieldIds = st.1.stateIndex.battlefieldIds ∧
                (∀ id, acc'.stateIndex.findObjIdx? id = st.1.stateIndex.findObjIdx? id) ∧
                acc'.players = st.1.players := by
              rcases st with ⟨acc, q, coal⟩
              unfold closeBatchEnqueueStep
              dsimp only
              split
              · split
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
                · let amt := wt.lastKnownPower.getD 0
                  let wt' := acc.waitingTriggers.map (fun t =>
                    if t.source.id == wt.source.id && t.ability == wt.ability &&
                        ((t.pattern == .thisDealtDamage || t.pattern == .thisDealtNoncombatDamage) &&
                          t.ability.grouping == .oncePerBatch) then
                      { t with lastKnownPower := some (t.lastKnownPower.getD 0 + amt) }
                    else t)
                  have hp := pushInBatch_preserves_clean batchId acc
                    (GameEvent.engine acc.turnNumber (.waitingTriggers wt'))
                    (fun g0 idx => by
                      dsimp only [GameEvent.change]
                      have hc := applyChange_waitingTriggers_clean g0 wt' idx
                      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
                        by rw [hc.2.2.2.2.2.1], fun id => by rw [hc.2.2.2.2.2.1],
                        by rw [hc.2.2.2.2.2.2]⟩)
                  have hpl : (pushInBatch batchId acc (GameEvent.engine acc.turnNumber (.waitingTriggers wt'))).players = acc.players := by
                    unfold pushInBatch
                    dsimp only [GameEvent.withBatch, GameEvent.change]
                    exact (applyChange_waitingTriggers_clean _ wt' _).2.2.2.2.2.2
                  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
                    hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hpl⟩
              · exact recordTriggeredWithOrigin_clean acc _ wt.controller wt.ability batchId wt.grantorId?
            have h2 := ih (closeBatchEnqueueStep batchId preW st wt)
            exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
              h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
              h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
              fun id => (h2.2.2.2.2.2.2.1 id).trans (h1.2.2.2.2.2.2.1 id),
              h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩
        have henqAll : ∀ (gX : Game) (q : Array WaitingTrigger),
            (gX.enqueueWaitingTriggers q).objects = gX.objects ∧
            (gX.enqueueWaitingTriggers q).activeEffects = gX.activeEffects ∧
            (gX.enqueueWaitingTriggers q).pendingPfeCheck = gX.pendingPfeCheck ∧
            (gX.enqueueWaitingTriggers q).queuedLinkedExile = gX.queuedLinkedExile ∧
            (gX.enqueueWaitingTriggers q).currentBatch = gX.currentBatch ∧
            (gX.enqueueWaitingTriggers q).stateIndex.battlefieldIds = gX.stateIndex.battlefieldIds ∧
            (∀ id, (gX.enqueueWaitingTriggers q).stateIndex.findObjIdx? id = gX.stateIndex.findObjIdx? id) ∧
            (gX.enqueueWaitingTriggers q).players = gX.players := by
          intro gX q
          unfold Game.enqueueWaitingTriggers
          dsimp only
          split
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
          · let wts' := q.filter (fun wt => gX.stillInGame wt.controller)
            have hpe := pushEvent_preserves_bf_and_find gX (GameEvent.engine gX.turnNumber (.enqueueWaitingTriggers wts'))
            have hc := applyChange_enqueueWaitingTriggers_clean
              (gX.pushEvent (GameEvent.engine gX.turnNumber (.enqueueWaitingTriggers wts'))) wts' none
            exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
              hc.2.2.2.2.2.1 ▸ hpe.1, fun id => hc.2.2.2.2.2.1 ▸ hpe.2 id, hc.2.2.2.2.2.2⟩
        let firedDelayed := wts.filterMap (fun wt =>
          match wt.delayedTrigger with
          | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none
          | none => none)
        have hA := hcd firedDelayed.toList gC
        dsimp only at hA
        rw [Array.foldl_toList] at hA
        let gA := firedDelayed.foldl (closeBatchConsumeDelayed batchId) gC
        let res := wts.foldl (closeBatchEnqueueStep batchId gA.waitingTriggers) (gA, #[], #[])
        have hR := henqStep gA.waitingTriggers wts.toList (gA, #[], #[])
        dsimp only at hR
        rw [Array.foldl_toList] at hR
        split
        · exact ⟨hR.1.trans hA.1, hR.2.1.trans hA.2.1, hR.2.2.1.trans hA.2.2.1,
            hR.2.2.2.1.trans hA.2.2.2.1, hR.2.2.2.2.1.trans hA.2.2.2.2.1,
            hR.2.2.2.2.2.1.trans hA.2.2.2.2.2.1,
            fun id => (hR.2.2.2.2.2.2.1 id).trans (hA.2.2.2.2.2.2.1 id),
            hR.2.2.2.2.2.2.2.trans hA.2.2.2.2.2.2.2⟩
        · have hE := henqAll res.1 res.2.1
          exact ⟨hE.1.trans (hR.1.trans hA.1), hE.2.1.trans (hR.2.1.trans hA.2.1),
            hE.2.2.1.trans (hR.2.2.1.trans hA.2.2.1), hE.2.2.2.1.trans (hR.2.2.2.1.trans hA.2.2.2.1),
            hE.2.2.2.2.1.trans (hR.2.2.2.2.1.trans hA.2.2.2.2.1),
            hE.2.2.2.2.2.1.trans (hR.2.2.2.2.2.1.trans hA.2.2.2.2.2.1),
            fun id => (hE.2.2.2.2.2.2.1 id).trans ((hR.2.2.2.2.2.2.1 id).trans (hA.2.2.2.2.2.2.1 id)),
            hE.2.2.2.2.2.2.2.trans (hR.2.2.2.2.2.2.2.trans hA.2.2.2.2.2.2.2)⟩
    have hworld : ∀ (gX : Game),
        gX.objects = g.objects → gX.activeEffects = g.activeEffects →
        (∀ q ∈ gX.players, q.ringBearerId = none) →
        closeBatchWorldSupertypes pre batchId batchEvents gX = gX := by
      intro gX hxo hxe hxrb
      unfold closeBatchWorldSupertypes
      have hbfW : gX.battlefield.foldl (closeBatchWorldSupertype pre batchId) gX = gX := by
        rw [← Array.foldl_toList]
        suffices ∀ (os : List GameObject),
            (∀ o ∈ os, o.status.worldSupertypeSince = none ∧ gX.hasSupertype o .world = false) →
            os.foldl (closeBatchWorldSupertype pre batchId) gX = gX by
          apply this gX.battlefield.toList
          intro o ho
          have hmem : o ∈ g.objects := by
            rw [← hxo]; exact (Game.battlefield_mem_objects gX o (Array.mem_toList_iff.mp ho)).1
          exact ⟨(hclean o hmem).2.2, hnoWorld gX o hxo hxe hxrb hmem⟩
        intro os; induction os with
        | nil => intro _; rfl
        | cons o os ih =>
          intro hall; simp only [List.foldl_cons]
          have ⟨hws, hnw⟩ := hall o List.mem_cons_self
          have hstep : closeBatchWorldSupertype pre batchId gX o = gX := by
            unfold closeBatchWorldSupertype; simp [hws, hnw]
          rw [hstep]; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hpreBf : pre.battlefield = #[] := Game.battlefield_empty pre hpreObj
      rw [hbfW, hpreBf]
      split <;> rfl
    have hfinish : ∀ (g1' : Game),
        g1'.objects = g.objects → g1'.activeEffects = g.activeEffects →
        g1'.pendingPfeCheck = g.pendingPfeCheck → g1'.queuedLinkedExile = g.queuedLinkedExile →
        g1'.currentBatch = g.currentBatch →
        g1'.stateIndex.battlefieldIds = g.stateIndex.battlefieldIds →
        (∀ id, g1'.stateIndex.findObjIdx? id = g.stateIndex.findObjIdx? id) →
        (∀ q ∈ g1'.players, q.ringBearerId = none) →
        let gR := g1'.players.foldl (closeBatchRingBearer batchId) g1'
        let gC := gR.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) gR
        let wts := (matchTriggers pre gC batchEvents).filter (fun wt => gC.stillInGame wt.controller)
        let gT :=
          if wts.isEmpty then gC
          else
            let firedDelayed := wts.filterMap (fun wt =>
              match wt.delayedTrigger with
              | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none
              | none => none)
            let gA := firedDelayed.foldl (closeBatchConsumeDelayed batchId) gC
            let preWaiting := gA.waitingTriggers
            let res := wts.foldl (closeBatchEnqueueStep batchId preWaiting)
              (gA, #[], (#[] : Array (ObjectId × TriggeredAbility)))
            if res.2.1.isEmpty then res.1 else res.1.enqueueWaitingTriggers res.2.1
        let gW := closeBatchWorldSupertypes pre batchId batchEvents gT
        gW.objects = g.objects ∧ gW.activeEffects = g.activeEffects ∧
        gW.pendingPfeCheck = g.pendingPfeCheck ∧ gW.queuedLinkedExile = g.queuedLinkedExile ∧
        gW.currentBatch = g.currentBatch ∧
        gW.stateIndex.battlefieldIds = g.stateIndex.battlefieldIds ∧
        (∀ id, gW.stateIndex.findObjIdx? id = g.stateIndex.findObjIdx? id) := by
      intro g1' h1o h1e h1p h1q h1c h1bf h1fi h1rb
      have hring' : g1'.players.foldl (closeBatchRingBearer batchId) g1' = g1' := by
        rw [← Array.foldl_toList]
        suffices ∀ (ps : List Player), (∀ q ∈ ps, q.ringBearerId = none) →
            ps.foldl (closeBatchRingBearer batchId) g1' = g1' from
          this g1'.players.toList (fun q hq => h1rb q (Array.mem_toList_iff.mp hq))
        intro ps; induction ps with
        | nil => intro _; rfl
        | cons pl ps ih =>
          intro hall; simp only [List.foldl_cons]
          have hstep : closeBatchRingBearer batchId g1' pl = g1' := by
            unfold closeBatchRingBearer; simp [hall pl List.mem_cons_self]
          rw [hstep]; exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      have hcomb' : g1'.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g1' = g1' := by
        rw [← Array.foldl_toList]
        suffices ∀ (os : List GameObject),
            (∀ o ∈ os, o.status.attackingTarget = none ∧ o.status.blocking = #[]) →
            os.foldl (closeBatchNonCreatureCombat pre batchId) g1' = g1' by
          apply this g1'.battlefield.toList
          intro o ho
          have hmem : o ∈ g.objects := by
            rw [← h1o]; exact (Game.battlefield_mem_objects g1' o (Array.mem_toList_iff.mp ho)).1
          exact ⟨(hclean o hmem).1, (hclean o hmem).2.1⟩
        intro os; induction os with
        | nil => intro _; rfl
        | cons o os ih =>
          intro hall; simp only [List.foldl_cons]
          have ⟨hatk, hblk⟩ := hall o List.mem_cons_self
          have hstep : closeBatchNonCreatureCombat pre batchId g1' o = g1' := by
            unfold closeBatchNonCreatureCombat; simp [Status.attacking, hatk, hblk]
          rw [hstep]; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      dsimp only
      rw [hring', hcomb']
      let wts := (matchTriggers pre g1' batchEvents).filter (fun wt => g1'.stillInGame wt.controller)
      have ht := htrig g1' wts
      dsimp only at ht
      have hworldStep : ∀ (gX : Game),
          gX.objects = g1'.objects → gX.activeEffects = g1'.activeEffects →
          gX.pendingPfeCheck = g1'.pendingPfeCheck → gX.queuedLinkedExile = g1'.queuedLinkedExile →
          gX.currentBatch = g1'.currentBatch →
          gX.stateIndex.battlefieldIds = g1'.stateIndex.battlefieldIds →
          (∀ id, gX.stateIndex.findObjIdx? id = g1'.stateIndex.findObjIdx? id) →
          gX.players = g1'.players →
          (closeBatchWorldSupertypes pre batchId batchEvents gX).objects = g.objects ∧
          (closeBatchWorldSupertypes pre batchId batchEvents gX).activeEffects = g.activeEffects ∧
          (closeBatchWorldSupertypes pre batchId batchEvents gX).pendingPfeCheck = g.pendingPfeCheck ∧
          (closeBatchWorldSupertypes pre batchId batchEvents gX).queuedLinkedExile = g.queuedLinkedExile ∧
          (closeBatchWorldSupertypes pre batchId batchEvents gX).currentBatch = g.currentBatch ∧
          (closeBatchWorldSupertypes pre batchId batchEvents gX).stateIndex.battlefieldIds = g.stateIndex.battlefieldIds ∧
          (∀ id, (closeBatchWorldSupertypes pre batchId batchEvents gX).stateIndex.findObjIdx? id = g.stateIndex.findObjIdx? id) := by
        intro gX hxo hxe hxp hxq hxc hxbf hxfi hxpl
        rw [hworld gX (hxo.trans h1o) (hxe.trans h1e) (by rw [hxpl]; exact h1rb)]
        exact ⟨hxo.trans h1o, hxe.trans h1e, hxp.trans h1p, hxq.trans h1q, hxc.trans h1c,
          hxbf.trans h1bf, fun id => (hxfi id).trans (h1fi id)⟩
      exact hworldStep _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2.1
        ht.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2
    exact hfinish g1 hg1.1 hg1.2.1 hg1.2.2.1 hg1.2.2.2.1 hg1.2.2.2.2.1 hg1.2.2.2.2.2.1
      hg1.2.2.2.2.2.2.1 hg1.2.2.2.2.2.2.2

private def cr111_10EmptyGame : Game :=
  { players := #[
      { id := ⟨0⟩, name := "Alice", life := 20 },
      { id := ⟨1⟩, name := "Bob", life := 20 }
    ]
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .precombatMain
    turnNumber := 1
  }

/-- Layer 1–5 helper: on any clean game (`g.activeEffects = #[]`) with a face-up,
non-LKI, non-Room object `tok`, `g.baseCard tok = tok.printed`. -/
private theorem singleToken_baseCard (g : Game) (tok : GameObject)
    (heff : g.activeEffects = #[])
    (hzone : tok.zone = .battlefield) (hfd : tok.status.faceDown = false)
    (hlki : tok.isLkiSnapshot = false) (hroom : tok.printed.isRoomCard = false) :
    g.baseCard tok = tok.printed := by
  simp [Game.baseCard, Game.copiableValues, Game.unmaskedCopiableValues,
    Game.layerSummary, Game.isFaceDownMasked, Game.isFaceDownExiled,
    heff, hzone, hfd, hlki, hroom]

/-- Layer 1–5 helper: on any single-token clean battlefield with a non-Room
printed `CardDef`, `g.name tok = tok.printed.name`. -/
private theorem singleToken_name (g : Game) (tok : GameObject)
    (hobj : g.objects = #[tok]) (heff : g.activeEffects = #[])
    (hzone : tok.zone = .battlefield) (hfd : tok.status.faceDown = false)
    (hlki : tok.isLkiSnapshot = false) (hroom : tok.printed.isRoomCard = false) :
    g.name tok = tok.printed.name := by
  rw [Game.name_eq_baseCard_name_noL3 g tok heff hlki]
  · rw [singleToken_baseCard g tok heff hzone hfd hlki hroom]
  · intro att hatt hne
    have hmem := (Game.battlefield_mem_objects g att hatt).1
    have heq : att = tok := by simpa [hobj] using hmem
    exact absurd (congrArg GameObject.id heq) hne

private theorem singleToken_bf_noStat (g : Game) (tok : GameObject)
    (hobj : g.objects = #[tok]) (heff : g.activeEffects = #[])
    (hfd : tok.status.faceDown = false) (hroom : tok.printed.isRoomCard = false)
    (hstat : tok.printed.staticAbilities = #[]) :
    ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities = #[] := by
  intro src hsrc
  have hmem := (Game.battlefield_mem_objects g src hsrc).1
  have heq : src = tok := by simpa [hobj] using hmem
  subst heq
  right
  have hnoCopy : g.layerSummary.hasCopy = false := by
    unfold Game.layerSummary; simp [heff]
  rw [hnoCopy]
  unfold Game.fastBaseCard
  simp [hfd, hroom, hstat]

private theorem singleToken_cmd_noStat (g : Game) (tok : GameObject)
    (hobj : g.objects = #[tok]) (hzone : tok.zone = .battlefield) :
    ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[] := by
  intro src hsrc
  have ⟨hmem, hk⟩ := Game.zoneObjects_mem_objects g .command src hsrc
  have heq : src = tok := by simpa [hobj] using hmem
  subst heq
  rw [hzone] at hk
  cases hk

private theorem singleToken_objectManaValue (g : Game) (tok : GameObject)
    (heff : g.activeEffects = #[])
    (hzone : tok.zone = .battlefield) (hfd : tok.status.faceDown = false)
    (hlki : tok.isLkiSnapshot = false) (hcopy : tok.isCopy = false)
    (hmeld : tok.meldCards = none) (hroom : tok.printed.isRoomCard = false)
    (hsplit : tok.printed.splitFace = none) (hmc : tok.printed.manaCost = ManaCost.empty)
    (hother : tok.printed.otherFace = none) :
    g.objectManaValue tok = 0 := by
  have hne : (Zone.battlefield != Zone.stack) = true := rfl
  unfold Game.objectManaValue Game.nonStackManaValue
  simp [Game.isFaceDownMasked, Game.isFaceDownExiled, Game.isCopyObject,
    Game.copiableValues, Game.unmaskedCopiableValues, Game.layerSummary,
    heff, hzone, hfd, hlki, hcopy, hmeld, hne, hroom, hsplit, hmc, hother,
    ManaCost.manaValue, ManaCost.empty]

/-- Plain combat/indestructible keywords carrying no ETB replacement behavior
(covers all non-Role CR 111.10a–x predefined tokens, including Vibranium's
`indestructible`, as well as modified tokens with `menace`). -/
private def isPlainNonEtbKeyword : KeywordAbility → Bool
  | .simple .indestructible | .simple .menace => true
  | _ => false

/-- Helper: build the clean entering `GameObject` constructed by `createOneToken`
on an empty board for `(ctrl, printed, nextObjId, ts)`. -/
private def cleanEnteringTokenObj (ctrl : PlayerId) (printed : CardDef)
    (nextObjId ts : Nat) : GameObject :=
  { id := ⟨nextObjId⟩
    printed := printed
    owner := ctrl
    controller := some ctrl
    defaultController := some ctrl
    zone := .battlefield
    status := {
      tapped := false
      summoningSick := true
      attackingTarget := none
      prepared := printed.entersPrepared
      isEmbalmed := false }
    timestamp := ts + 1 }

/-- Helper: clean `EtbReplacementResult` with no replacements applied. -/
private def cleanEtbResult (obj : GameObject) : EtbReplacementResult :=
  { candidate := obj }

private theorem array_any_false_of_all_plain (kws : Array KeywordAbility)
    (hkw : kws.all isPlainNonEtbKeyword = true) (p : KeywordAbility → Bool)
    (hp : ∀ kw, isPlainNonEtbKeyword kw = true → p kw = false) :
    kws.any p = false := by
  rw [← Array.any_toList]
  have hall : ∀ kw ∈ kws.toList, isPlainNonEtbKeyword kw = true := by
    intro kw hmem
    rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hmem) with ⟨i, hi, rfl⟩
    exact (Array.all_eq_true.mp hkw) i hi
  suffices ∀ (xs : List KeywordAbility), (∀ kw ∈ xs, isPlainNonEtbKeyword kw = true) →
      xs.any p = false from this kws.toList hall
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hxs
    simp [List.any_cons, hp x (hxs x List.mem_cons_self),
      ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]

/-- Empty-board Layer 6 helper: on an empty board (`board.objects = #[]`,
`board.activeEffects = #[]`) with no blitz/dash events, any face-up non-LKI
non-Room entering token with `staticAbilities = #[]` and plain keywords has
`board.staticAbilities cur = #[]` and `board.currentKeywords cur = printed.keywords`. -/
private theorem emptyBoard_etb_layer6 (board : Game) (ctrl : PlayerId) (printed : CardDef)
    (nextObjId ts : Nat)
    (hobj : board.objects = #[]) (heff : board.activeEffects = #[])
    (hblitz : board.stateIndex.indexedEventsSize = board.events.size ∧ board.stateIndex.hasBlitzCast = false)
    (hdash : board.stateIndex.hasDashCast = false)
    (hroom : printed.isRoomCard = false) (hstat : printed.staticAbilities = #[])
    (hkw : printed.keywords.all isPlainNonEtbKeyword = true) :
    let cur := cleanEnteringTokenObj ctrl printed nextObjId ts
    board.staticAbilities cur = #[] ∧
    board.currentKeywords cur = printed.keywords := by
  intro cur
  have hbf : board.battlefield = #[] := Game.battlefield_empty board hobj
  have hcmd : board.zoneObjects .command = #[] := Game.zoneObjects_empty board .command hobj
  have hls : board.layerSummary = {} := by unfold Game.layerSummary; simp [heff]
  have hbc : board.baseCard cur = printed :=
    singleToken_baseCard board cur heff rfl rfl rfl hroom
  have hl3 : board.evalLayer3 cur = #[] := by
    unfold Game.evalLayer3; simp [hls]
  have hnoBlitz : castForBlitzFast board ⟨nextObjId⟩ = false := by
    unfold castForBlitzFast; simp [hblitz.1, hblitz.2]
  have hnoDash : castForDashFast board ⟨nextObjId⟩ = false := by
    unfold castForDashFast; simp [hblitz.1, hdash]
  have hscan : ∀ (mode : Layer6Mode),
      board.scanLayer6Board {} #[] #[] mode cur false = {} := fun mode => by
    have hfindNone : ∀ id, board.findObject? id = none := fun id => by
      unfold Game.findObject? Game.findObjectIdx?
      simp only [hobj, Array.size_empty, Array.findIdx?_empty, Array.getElem?_empty]
      split
      · cases board.stateIndex.findObjIdx? id <;> rfl
      · rfl
    have hforIn_noop : ∀ {α β : Type} (xs : List α) (s : β) (f : α → β → Id (ForInStep β)),
        (∀ a u, f a u = ForInStep.yield u) → forIn (m := Id) xs s f = s := by
      intro α β xs
      induction xs with
      | nil => intro _ _ _; rfl
      | cons x xs ih =>
        intro s f hf
        simp only [List.forIn_cons, hf x s, bind]
        exact ih s f hf
    have hbfEq : (Zone.battlefield == Zone.battlefield) = true := rfl
    unfold Game.scanLayer6Board
    simp only [Id.run, pure, bind, cur, cleanEnteringTokenObj, GameObject.isOnBattlefield,
      hbfEq, Bool.false_eq_true, Bool.and_false, Bool.not_false, Bool.and_self, ↓reduceIte,
      ← Array.forIn_toList, List.forIn_nil]
    rw [hforIn_noop board.players.toList (false, false, false, #[]) _ (fun pl u => by
      rw [hforIn_noop pl.graveyard.toList _ _ (fun oid v => by rw [hfindNone oid])])]
  have hcant : ∀ f, cantHaveForbiddenKeywords board f cur = #[] := fun f => by
    unfold cantHaveForbiddenKeywords
    simp [hls, hbf, hcmd]
  have hresProt : resolveProtectionKeywords cur printed.keywords (dropUnchosen := false) = printed.keywords := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    have hall : ∀ kw ∈ printed.keywords.toList, isPlainNonEtbKeyword kw = true := by
      intro kw hkwm
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hkwm) with ⟨i, hi, rfl⟩
      exact (Array.all_eq_true.mp hkw) i hi
    have hfoldPush : ∀ (f : Array KeywordAbility → KeywordAbility → Array KeywordAbility)
        (xs : List KeywordAbility) (acc : Array KeywordAbility),
        (∀ a k, isPlainNonEtbKeyword k = true → f a k = a.push k) →
        (∀ kw ∈ xs, isPlainNonEtbKeyword kw = true) →
        xs.foldl f acc = acc ++ xs.toArray := by
      intro f xs
      induction xs with
      | nil => intro acc _ _; simp
      | cons x xs ih =>
        intro acc hf hxs
        simp only [List.foldl_cons, hf acc x (hxs x List.mem_cons_self)]
        rw [ih (acc.push x) hf (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
        apply Array.ext'
        simp
    apply Eq.trans (hfoldPush _ printed.keywords.toList #[]
      (fun a k hk => by cases k with | simple _ => rfl | _ => cases hk) hall)
    simp
  have hprep : ∀ (mode : Layer6Mode), (mode == .full) = false →
      let p := evalLayer6Prepare board mode (some (fun need m x => evalLayer6Aux board need m 1 x)) cur printed
      p.trackKw = (mode != .statics) ∧ p.oTcs = #[] ∧ p.oIsCreature = false ∧
      p.l4Subtypes = #[] ∧ p.isMaskedOrStripped = false ∧ p.intrinsicLandMana = #[] ∧
      p.mappedOwnStatics = #[] ∧ p.pending = #[] := by
    intro mode hnf
    unfold evalLayer6Prepare evalLayer6PrepareCore
    have hbfEq : (Zone.battlefield == Zone.battlefield) = true := rfl
    have hstEq : (Zone.battlefield == Zone.stack) = false := rfl
    have hisSt : isStackAbilityObj cur = false := rfl
    simp only [hbf, hcmd, hls, hisSt, hscan, hl3, hstat, hnf]
    simp only [cur, cleanEnteringTokenObj, evalLayer6SelfPending, GameObject.isOnBattlefield,
      isFaceDownMasked, hbfEq, hstEq, hnoBlitz, hnoDash, Array.isEmpty_empty,
      Bool.false_eq_true, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false, Bool.true_and,
      ↓reduceIte, Array.foldl_empty]
    simp
  have hprepS := hprep .statics rfl
  have hprepK := hprep .keywords rfl
  constructor
  · unfold Game.staticAbilities evalLayer6Aux evalLayer6Step
    have hcurLki : cur.isLkiSnapshot = false := rfl
    simp only [hcurLki, Bool.false_eq_true, ↓reduceIte, hbc]
    cases hp : evalLayer6Prepare board .statics
        (some (fun need m x => evalLayer6Aux board need m 1 x)) cur printed with
    | mk tk tcs ic l4s ms ilm mos pso pend =>
      rw [hp] at hprepS
      rcases hprepS with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
      subst h1 h2 h3 h4 h5 h6 h7 h8
      have htkS : (Layer6Mode.statics != Layer6Mode.statics) = false := by decide
      have hstS : (Layer6Mode.statics == Layer6Mode.statics) = true := by decide
      unfold evalLayer6FromPrepared runLayer6Entries mkLayer6InitState finalizeLayer6State
      simp [htkS, hstS]
  · unfold Game.currentKeywords evalLayer6Aux evalLayer6Step
    have hcurLki : cur.isLkiSnapshot = false := rfl
    simp only [hcurLki, Bool.false_eq_true, ↓reduceIte, hbc]
    cases hp : evalLayer6Prepare board .keywords
        (some (fun need m x => evalLayer6Aux board need m 1 x)) cur printed with
    | mk tk tcs ic l4s ms ilm mos pso pend =>
      rw [hp] at hprepK
      rcases hprepK with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
      subst h1 h2 h3 h4 h5 h6 h7 h8
      have htkK : (Layer6Mode.keywords != Layer6Mode.statics) = true := by decide
      have hksK : (Layer6Mode.keywords == Layer6Mode.statics) = false := by decide
      have hkfK : (Layer6Mode.keywords != Layer6Mode.full) = true := by decide
      have hkkK : (Layer6Mode.keywords == Layer6Mode.keywords) = true := by decide
      unfold evalLayer6FromPrepared runLayer6Entries mkLayer6InitState finalizeLayer6State
      simp only [htkK, hksK, hkfK, hkkK, hresProt, Array.isEmpty_empty, ↓reduceIte,
        Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true]
      split
      · simp [hcant]
      · rfl

/-- Empty-board Layer 4 helper: on an empty board (`board.objects = #[]`,
`board.activeEffects = #[]`), a clean entering token with `staticAbilities = #[]`
and plain keywords has `board.types cur = printed.types`, and for any subtype `s`
absent from `printed.subtypes`, `board.hasSubtype cur s = false`. -/
private theorem emptyBoard_etb_layer4 (board : Game) (ctrl : PlayerId) (printed : CardDef)
    (nextObjId ts : Nat)
    (hobj : board.objects = #[]) (heff : board.activeEffects = #[])
    (hroom : printed.isRoomCard = false) (hstat : printed.staticAbilities = #[])
    (hkw : printed.keywords.all isPlainNonEtbKeyword = true) :
    let cur := cleanEnteringTokenObj ctrl printed nextObjId ts
    board.types cur = printed.types ∧
    (∀ s : CardSubtype, printed.subtypes.contains s = false → board.hasSubtype cur s = false) := by
  intro cur
  have hbf : board.battlefield = #[] := Game.battlefield_empty board hobj
  have hcmd : board.zoneObjects .command = #[] := Game.zoneObjects_empty board .command hobj
  have hls : board.layerSummary = {} := by unfold Game.layerSummary; simp [heff]
  have hfast : board.fastBaseCard false cur = printed := by
    unfold Game.fastBaseCard; simp [cur, cleanEnteringTokenObj, hroom]
  have hnoLM : printed.hasSimpleKeyword (.mechanic .livingMetal) = false := by
    unfold CardDef.hasSimpleKeyword KeywordAbility.hasSimple
    exact array_any_false_of_all_plain printed.keywords hkw _ (fun kw h => by
      cases kw with
      | simple sk => cases sk <;> first | rfl | cases h
      | _ => cases h)
  have hnoCh : printed.hasSimpleKeyword .changeling = false := by
    unfold CardDef.hasSimpleKeyword KeywordAbility.hasSimple
    exact array_any_false_of_all_plain printed.keywords hkw _ (fun kw h => by
      cases kw with
      | simple sk => cases sk <;> first | rfl | cases h
      | _ => cases h)
  have hnoReconf : printed.keywords.any (fun | .reconfigure _ => true | _ => false) = false :=
    array_any_false_of_all_plain printed.keywords hkw _ (fun kw h => by
      cases kw with
      | simple _ => rfl
      | _ => cases h)
  have hcurBf : cur.isOnBattlefield = true := rfl
  have hcurLki : cur.isLkiSnapshot = false := rfl
  have hcurBestow : isBestowAura cur = false := rfl
  have hcurFd : cur.status.faceDown = false := rfl
  have hcurChCT : cur.status.chosenCardType = none := rfl
  have hcurAtt : cur.attachedTo = none := rfl
  have hnoProtCC : printed.hasProtectionFromChosenCardType = false := by
    unfold CardDef.hasProtectionFromChosenCardType Array.contains
    simp only [hstat, Array.any_empty, Bool.or_false]
    exact array_any_false_of_all_plain printed.keywords hkw
      (fun a => (KeywordAbility.protection .chosenCardType == a)) (fun kw h => by
        cases kw with
        | simple sk => (cases sk <;> first | rfl | cases h)
        | _ => cases h)
  have hnoL4Match : ∀ pred, board.hasAnyL4StaticMatching cur pred false = false := fun pred => by
    unfold Game.hasAnyL4StaticMatching
    simp [Id.run, pure, bind, hbf, hcmd, hfast, hstat, hnoLM, hcurFd,
      ← Array.forIn_toList, List.forIn_nil]
  have hreconf : board.isReconfiguredAttached cur false = false := by
    unfold Game.isReconfiguredAttached; simp [hcurAtt]
  constructor
  · unfold Game.types
    simp [hcurLki, hcurBestow, hcurBf, hls, hreconf, hnoL4Match, hfast, hstat, hnoProtCC,
      hcurFd, hcurChCT]
  · intro s hns
    have hl4Full : (board.evalLayer4Full cur (some board.layerSummary)).subtypes =
        if printed.types.contains .creature || printed.types.contains .kindred then printed.subtypes
        else printed.subtypes.filter CardSubtype.isNoncreature := by
      have hbas : board.hasActiveBasicLandSetEffect (some board.layerSummary) = false := by
        unfold Game.hasActiveBasicLandSetEffect
        simp [hls, hbf, hcmd, heff]
      unfold Game.evalLayer4Full Game.evalLayer4Finish Game.evalLayer4Prepare Game.evalLayer4PrepareWith
      simp [hcurLki, hcurBestow, hcurBf, hcurFd, hcurChCT, hcurAtt, hls, hbf, hcmd, heff,
        hfast, hstat, hnoProtCC, hnoCh, hnoLM,
        Id.run, pure, bind, ← Array.forIn_toList]
    unfold Game.hasSubtype
    simp only [hcurLki, hcurBestow, hcurBf, hls, hfast, hstat, hnoCh, hreconf, hnoL4Match,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      ↓reduceIte, Array.any_empty]
    split
    · rfl
    · split
      · exact hns
      · rw [← hls, hl4Full]
        split
        · exact hns
        · cases h : (printed.subtypes.filter CardSubtype.isNoncreature).contains s with
          | false => rfl
          | true =>
            have hmem : ∃ i, ∃ (hi : i < printed.subtypes.size),
                printed.subtypes[i].isNoncreature = true ∧ (s == printed.subtypes[i]) = true := by
              simpa [Array.contains, Array.any_eq_true] using h
            rcases hmem with ⟨i, hi, _, hxs⟩
            have hhas : printed.subtypes.contains s = true := by
              simp only [Array.contains, Array.any_eq_true]
              exact ⟨i, hi, hxs⟩
            rw [hns] at hhas
            cases hhas

/-- Helper for `applyEtbReplacements_emptyBoard_clean`: proves the self-interactive
and self-counters/copy ETB replacement collectors return `#[]` for a clean plain-keyword
token on an empty board. -/
private theorem emptyBoard_etb_self_collect_empty (g board : Game) (ctrl : PlayerId)
    (printed : CardDef) (nextObjId ts : Nat) (preBfOk : GameObject → Bool)
    (hstatB : board.staticAbilities (cleanEnteringTokenObj ctrl printed nextObjId ts) = #[])
    (hkwB : board.currentKeywords (cleanEnteringTokenObj ctrl printed nextObjId ts) = printed.keywords)
    (hnotBat : board.isBattle (cleanEnteringTokenObj ctrl printed nextObjId ts) = false)
    (hnotPw : board.isPlaneswalker (cleanEnteringTokenObj ctrl printed nextObjId ts) = false)
    (hnotSaga : board.hasSubtype (cleanEnteringTokenObj ctrl printed nextObjId ts) .saga = false)
    (hkw : printed.keywords.all isPlainNonEtbKeyword = true) :
    let baseObj := cleanEnteringTokenObj ctrl printed nextObjId ts
    collectEtbSelfInteractive g board baseObj baseObj ctrl #[] #[] #[] preBfOk none #[] #[] = #[] ∧
    collectEtbSelfCountersAndCopy g board baseObj baseObj ctrl printed #[] #[] preBfOk none #[] = #[] ∧
    (∀ ok, board.selfEntersTapped ctrl baseObj ok = false) := by
  intro baseObj
  have hkwList : ∀ kw ∈ printed.keywords.toList, isPlainNonEtbKeyword kw = true := fun kw hm => by
    rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hm) with ⟨i, hi, rfl⟩
    exact (Array.all_eq_true.mp hkw) i hi
  have hkwFM : ∀ (α : Type) (f : KeywordAbility → Option α),
      (∀ kw, isPlainNonEtbKeyword kw = true → f kw = none) →
      printed.keywords.filterMap f = #[] := by
    intro α f hf
    apply Array.ext'
    rw [Array.toList_filterMap]
    suffices ∀ (xs : List KeywordAbility), (∀ kw ∈ xs, isPlainNonEtbKeyword kw = true) →
        xs.filterMap f = [] from this printed.keywords.toList hkwList
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hxs
      simp [hf x (hxs x List.mem_cons_self),
        ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
  have hkwFold0 : ∀ (f : Nat → KeywordAbility → Nat),
      (∀ acc kw, isPlainNonEtbKeyword kw = true → f acc kw = acc) →
      printed.keywords.foldl f 0 = 0 := by
    intro f hf
    rw [← Array.foldl_toList]
    suffices ∀ (xs : List KeywordAbility) (init : Nat),
        (∀ kw ∈ xs, isPlainNonEtbKeyword kw = true) → xs.foldl f init = init from
      this printed.keywords.toList 0 hkwList
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro init hxs
      simp only [List.foldl_cons, hf init x (hxs x List.mem_cons_self)]
      exact ih init (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
  have hdev0 : board.devourValues baseObj = #[] := by
    unfold Game.devourValues KeywordAbility.devourValues; rw [hkwB]
    exact hkwFM _ _ (fun kw h => by cases kw with | simple _ => rfl | _ => cases h)
  have hdevL : board.devourLandValues baseObj = #[] := by
    unfold Game.devourLandValues KeywordAbility.devourLandValues; rw [hkwB]
    exact hkwFM _ _ (fun kw h => by cases kw with | simple _ => rfl | _ => cases h)
  have hdevF : board.devourFoodValues baseObj = #[] := by
    unfold Game.devourFoodValues KeywordAbility.devourFoodValues; rw [hkwB]
    exact hkwFM _ _ (fun kw h => by cases kw with | simple _ => rfl | _ => cases h)
  have hriot : board.riotCount baseObj = 0 := by
    unfold Game.riotCount KeywordAbility.riotCount; rw [hkwB]
    exact hkwFold0 _ (fun acc kw h => by
      cases kw with
      | simple sk => (cases sk <;> first | rfl | cases h)
      | _ => cases h)
  have hunl : board.unleashCount baseObj = 0 := by
    unfold Game.unleashCount KeywordAbility.unleashCount; rw [hkwB]
    exact hkwFold0 _ (fun acc kw h => by
      cases kw with
      | simple sk => (cases sk <;> first | rfl | cases h)
      | _ => cases h)
  have hamp : board.amplifyValues baseObj = #[] := by
    unfold Game.amplifyValues KeywordAbility.amplifyValues; rw [hkwB]
    exact hkwFM _ _ (fun kw h => by cases kw with | simple _ => rfl | _ => cases h)
  have hbud : (board.currentKeywords baseObj).contains (.simple (.playtest .buddyList)) = false := by
    rw [hkwB]
    unfold Array.contains
    exact array_any_false_of_all_plain printed.keywords hkw _ (fun kw h => by
      cases kw with
      | simple sk => (cases sk <;> first | rfl | cases h)
      | _ => cases h)
  have hsun : KeywordAbility.countSimple printed.keywords .sunburst = 0 := by
    unfold KeywordAbility.countSimple
    exact hkwFold0 _ (fun acc kw h => by
      cases kw with
      | simple sk => (cases sk <;> first | rfl | cases h)
      | _ => cases h)
  have hbt : bloodthirstEtbReplacementSpec? g board baseObj baseObj ctrl none = none := by
    have hbt0 : ∀ n, printed.keywords.foldl (fun acc kw =>
        match kw with
        | .counted .bloodthirst m => acc + m
        | .simple (.mechanic .bloodthirstX) => acc + n
        | _ => acc) 0 = 0 := fun n =>
      hkwFold0 _ (fun acc kw h => by
        cases kw with
        | simple sk => (cases sk <;> first | rfl | cases h)
        | _ => cases h)
    have hbtTotal : ∀ n, bloodthirstCounterTotal printed.keywords n = 0 := fun n => by
      unfold bloodthirstCounterTotal
      split
      · rfl
      · exact hbt0 n
    unfold bloodthirstEtbReplacementSpec? mkEtbStackKeywordBoard
    dsimp only
    rw [hkwB, hbtTotal]
    split <;> rfl
  have hrav : KeywordAbility.ravenousCount printed.keywords = 0 := by
    unfold KeywordAbility.ravenousCount
    exact hkwFold0 _ (fun acc kw h => by
      cases kw with
      | simple sk => (cases sk <;> first | rfl | cases h)
      | _ => cases h)
  have hfd : baseObj.status.faceDown = false := rfl
  have hnotBat' : board.isBattle baseObj = false := hnotBat
  have hnotPw' : board.isPlaneswalker baseObj = false := hnotPw
  have hnotSaga' : board.hasSubtype baseObj .saga = false := hnotSaga
  have hkwB' : board.currentKeywords baseObj = printed.keywords := hkwB
  have hfor0 : ∀ {α : Type} (init : α) (f : Nat → α → Id (ForInStep α)),
      forIn (m := Id) [0:0] init f = init := by
    intro α init f
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp [Std.Legacy.Range.size, pure]
  refine ⟨?_, ?_, ?_⟩
  · unfold collectEtbSelfInteractive mkEtbStackKeywordBoard
    simp only [hfd, hnotBat', hdev0, hdevL, hdevF, hriot, hunl, hbud, hamp,
      Array.map_empty, Array.append_empty, Array.any_empty, hfor0,
      Id.run, pure, bind, Bool.false_eq_true, Bool.not_false,
      Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false,
      ↓reduceIte, ← Array.forIn_toList, List.forIn_nil]
  · unfold collectEtbSelfCountersAndCopy mkEtbStackKeywordBoard
    simp only [hfd, hnotPw', hnotBat', hnotSaga', hbt, hkwB', hsun, hrav,
      Nat.add_zero, Nat.zero_mul, Nat.not_lt_zero,
      Id.run, pure, bind, Bool.false_eq_true, Bool.not_false,
      Bool.false_and, ↓reduceIte, ← Array.forIn_toList, List.forIn_nil]
    rw [hkwFold0 _ (fun acc kw h => by cases kw with | simple _ => rfl | _ => cases h),
        hkwFold0 _ (fun acc kw h => by cases kw with | simple _ => rfl | _ => cases h),
        hkwFold0 _ (fun acc kw h => by cases kw with | simple _ => rfl | _ => cases h),
        hkwFold0 _ (fun acc kw h => by cases kw with | simple _ => rfl | _ => cases h)]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    split <;> rfl
  · intro ok
    unfold Game.selfEntersTapped
    have hcurEq : ({ baseObj with zone := .battlefield, controller := some ctrl, defaultController := some ctrl } : GameObject) = baseObj := rfl
    dsimp only
    rw [hcurEq, hstatB]
    split <;> simp

private theorem emptyBoard_etb_other_empty (g board : Game) (ctrl : PlayerId)
    (printed : CardDef) (nextObjId ts : Nat) (preBfOk : GameObject → Bool)
    (st : EtbLoopState) (retains : Bool)
    (hbfB : board.battlefield = #[]) (heffB : board.activeEffects = #[])
    (hday : printed.daybound = false)
    (hnotIS : cardFaceIsInstantOrSorcery printed = false)
    (hnotAura : board.isAura (cleanEnteringTokenObj ctrl printed nextObjId ts) = false) :
    let baseObj := cleanEnteringTokenObj ctrl printed nextObjId ts
    collectEtbOtherReplacements g board baseObj baseObj ctrl printed retains true false false true
      none #[] preBfOk none st #[] false = (st, #[]) := by
  intro baseObj
  have hnotBlk : etbBlockedAsInstantOrSorcery baseObj #[] #[] = false := by
    unfold etbBlockedAsInstantOrSorcery; simp [hnotIS, baseObj, cleanEnteringTokenObj]
  have hfd : baseObj.status.faceDown = false := rfl
  have htr : baseObj.status.transformed = false := rfl
  have hnotAura' : board.isAura baseObj = false := hnotAura
  unfold collectEtbOtherReplacements
  simp only [Id.run, pure, bind, htr, hfd, hday, hbfB, heffB, hnotBlk, hnotAura',
    ← Array.forIn_toList, List.forIn_nil,
    Bool.false_eq_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_false,
    Bool.or_false, ↓reduceIte]

private theorem applyEtbReplacements_of_board_clean (g board : Game) (ctrl : PlayerId)
    (printed : CardDef)
    (hord : g.replacementOrder = #[])
    (hmkBoard : mkEtbLookaheadBoard g (cleanEnteringTokenObj ctrl printed g.nextObjectId g.timestamp)
      { cur := cleanEnteringTokenObj ctrl printed g.nextObjectId g.timestamp, rawCounters := #[], curCause := none }
      none none = board)
    (hbfB : board.battlefield = #[]) (heffB : board.activeEffects = #[])
    (hbcB : board.baseCard (cleanEnteringTokenObj ctrl printed g.nextObjectId g.timestamp) = printed)
    (hstatB : board.staticAbilities (cleanEnteringTokenObj ctrl printed g.nextObjectId g.timestamp) = #[])
    (hkwB : board.currentKeywords (cleanEnteringTokenObj ctrl printed g.nextObjectId g.timestamp) = printed.keywords)
    (hnotBat : board.isBattle (cleanEnteringTokenObj ctrl printed g.nextObjectId g.timestamp) = false)
    (hnotPw : board.isPlaneswalker (cleanEnteringTokenObj ctrl printed g.nextObjectId g.timestamp) = false)
    (hnotSaga : board.hasSubtype (cleanEnteringTokenObj ctrl printed g.nextObjectId g.timestamp) .saga = false)
    (hnotAura : board.isAura (cleanEnteringTokenObj ctrl printed g.nextObjectId g.timestamp) = false)
    (hday : printed.daybound = false)
    (hnotIS : cardFaceIsInstantOrSorcery printed = false)
    (hkw : printed.keywords.all isPlainNonEtbKeyword = true) :
    let baseObj := cleanEnteringTokenObj ctrl printed g.nextObjectId g.timestamp
    g.applyEtbReplacements baseObj (asOf := g.timestamp) (extraCounters := #[])
      (cause := none) (nonCastBattlefield := true) (resumeState? := none) =
      cleanEtbResult baseObj := by
  intro baseObj
  unfold Game.applyEtbReplacements
  simp (config := { zeta := false }) only [Id.run, pure, bind, hord, Array.foldl_empty,
    Nat.not_lt_zero, ↓reduceIte]
  let initSt : EtbLoopState := { cur := baseObj, rawCounters := #[], curCause := none }
  have hinitSt : (let initRawCounters0 : CounterBag := #[]; let initRawCounters : CounterBag := initRawCounters0;
      (({ cur := baseObj, rawCounters := initRawCounters, curCause := none } : EtbLoopState), (#[] : Array ReplacementId))).1 = initSt := rfl
  have hinitApp : (let initRawCounters0 : CounterBag := #[]; let initRawCounters : CounterBag := initRawCounters0;
      (({ cur := baseObj, rawCounters := initRawCounters, curCause := none } : EtbLoopState), (#[] : Array ReplacementId))).2 = #[] := rfl
  rw [hinitSt, hinitApp]
  extract_lets preBfOk loop
  have hloop : loop = { state := initSt, applied := #[], choice? := none, remainingOrder := #[] } := by
    unfold loop
    rw [runReplacementLoop_empty_predef g initSt _ _ #[] #[] 128 (by decide)]
    dsimp only [initSt]
    have hctrlEq : baseObj.controller.getD baseObj.owner = ctrl := rfl
    have hcurEq : ({ baseObj with zone := .battlefield, controller := some ctrl, defaultController := some ctrl } : GameObject) = baseObj := rfl
    have hfd : baseObj.status.faceDown = false := rfl
    have htap : baseObj.status.tapped = false := rfl
    rw [hctrlEq, hcurEq, hmkBoard, hbcB, hstatB]
    have ⟨hselfInt, hselfCnt, hselfTap⟩ :=
      emptyBoard_etb_self_collect_empty g board ctrl printed g.nextObjectId g.timestamp preBfOk
        hstatB hkwB hnotBat hnotPw hnotSaga hkw
    have hselfInt' : collectEtbSelfInteractive g board baseObj baseObj ctrl #[] #[] #[] preBfOk none #[] #[] = #[] := hselfInt
    have hselfCnt' : collectEtbSelfCountersAndCopy g board baseObj baseObj ctrl printed #[] #[] preBfOk none #[] = #[] := hselfCnt
    have hselfTap' : board.selfEntersTapped ctrl baseObj preBfOk = false := hselfTap preBfOk
    have hother' : collectEtbOtherReplacements g board baseObj baseObj ctrl printed
        (board.retainsPrintedAbilities baseObj) true false false true none #[] preBfOk none
        { cur := baseObj, rawCounters := #[], curCause := none } #[] false =
        ({ cur := baseObj, rawCounters := #[], curCause := none }, #[]) :=
      emptyBoard_etb_other_empty g board ctrl printed g.nextObjectId g.timestamp
        preBfOk { cur := baseObj, rawCounters := #[], curCause := none }
        (board.retainsPrintedAbilities baseObj) hbfB heffB hday hnotIS hnotAura
    simp only [hfd, htap, hselfTap', hselfInt', hselfCnt', hother', Bool.false_eq_true, ↓reduceIte,
      Array.foldl_empty, Array.map_empty, Bool.not_false, Bool.true_and, Bool.and_false]
  clear_value loop
  subst hloop
  simp (config := { zetaDelta := true }) [cleanEtbResult, cleanEnteringTokenObj]

/-- Algebraic CR 616.1a–g theorem: on an empty board (`g.objects = #[]`,
`g.activeEffects = #[]`, `g.openBatch.objects = #[]`, `g.openBatch.effects = #[]`,
no blitz/dash events), `Game.applyEtbReplacements` on a clean non-instant/sorcery,
non-Planeswalker, non-Battle, non-Aura, non-Saga, non-Room token with
`staticAbilities = #[]` and plain keywords produces zero replacements and returns
`cleanEtbResult baseObj`. -/
theorem applyEtbReplacements_emptyBoard_clean (g : Game) (ctrl : PlayerId)
    (printed : CardDef)
    (hobj : g.objects = #[]) (heff : g.activeEffects = #[])
    (hopenObj : g.openBatch.objects = #[]) (hopenEff : g.openBatch.effects = #[])
    (hord : g.replacementOrder = #[])
    (hblitz : g.stateIndex.indexedEventsSize = g.events.size ∧ g.stateIndex.hasBlitzCast = false)
    (hdash : g.stateIndex.hasDashCast = false)
    (hnotIS : cardFaceIsInstantOrSorcery printed = false)
    (hroom : printed.isRoomCard = false) (hstat : printed.staticAbilities = #[])
    (hnoPw : printed.types.contains .planeswalker = false)
    (hnoBat : printed.types.contains .battle = false)
    (hnoAura : printed.subtypes.contains .aura = false)
    (hnoSaga : printed.subtypes.contains .saga = false)
    (hkw : printed.keywords.all isPlainNonEtbKeyword = true) :
    let baseObj := cleanEnteringTokenObj ctrl printed g.nextObjectId g.timestamp
    g.applyEtbReplacements baseObj (asOf := g.timestamp) (extraCounters := #[])
      (cause := none) (nonCastBattlefield := true) (resumeState? := none) =
      cleanEtbResult baseObj := by
  intro baseObj
  have hday : printed.daybound = false := by
    unfold CardDef.daybound KeywordAbility.hasDaybound KeywordAbility.hasSimple
    exact array_any_false_of_all_plain printed.keywords hkw _ (fun kw h => by
      cases kw with
      | simple sk => cases sk <;> first | rfl | cases h
      | _ => cases h)
  let board := g.preBatchAuraBoard none (some baseObj.id)
  have hboard : board.objects = #[] ∧ board.activeEffects = #[] ∧
      board.events = g.events ∧
      board.stateIndex.indexedEventsSize = board.events.size ∧
      board.stateIndex.hasBlitzCast = false ∧
      board.stateIndex.hasDashCast = false := by
    have hfindNone : g.findObject? baseObj.id = none := by
      unfold Game.findObject? Game.findObjectIdx?
      simp only [hobj, Array.size_empty, Array.findIdx?_empty, Array.getElem?_empty]
      split
      · cases g.stateIndex.findObjIdx? baseObj.id <;> rfl
      · rfl
    have hreb : (g.stateIndex.rebuildObjects #[]).indexedEventsSize = g.stateIndex.indexedEventsSize ∧
        (g.stateIndex.rebuildObjects #[]).hasBlitzCast = g.stateIndex.hasBlitzCast ∧
        (g.stateIndex.rebuildObjects #[]).hasDashCast = g.stateIndex.hasDashCast := by
      unfold StateIndex.rebuildObjects
      dsimp only
      rw [StateIndex.rebuildObjectsLoop]
      simp
    have hboardEq : board = g ∨
        board = { g.withObjects #[] with
          players := g.openBatch.players
          activeEffects := #[]
          stack := g.openBatch.stack } := by
      unfold board Game.preBatchAuraBoard
      cases hcb : g.currentBatch with
      | none =>
        left
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      | some _ =>
        right
        dsimp only [Option.isSome]
        have hfiltEmpty : ∀ {α : Type} (p : α → Bool), (#[] : Array α).filter p = #[] := fun _ => rfl
        rw [heff, hopenEff, hopenObj, hfiltEmpty, hfiltEmpty]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.append_empty,
          Array.any_empty, hfindNone]
    rcases hboardEq with hbEq | hbEq
    · rw [hbEq]; exact ⟨hobj, heff, rfl, hblitz.1, hblitz.2, hdash⟩
    · rw [hbEq]; exact ⟨rfl, rfl, rfl, hreb.1.trans hblitz.1, hreb.2.1.trans hblitz.2, hreb.2.2.trans hdash⟩
  have hbfB : board.battlefield = #[] := Game.battlefield_empty board hboard.1
  have hl6 := emptyBoard_etb_layer6 board ctrl printed g.nextObjectId g.timestamp
    hboard.1 hboard.2.1 ⟨hboard.2.2.2.1, hboard.2.2.2.2.1⟩ hboard.2.2.2.2.2 hroom hstat hkw
  have hl4 := emptyBoard_etb_layer4 board ctrl printed g.nextObjectId g.timestamp
    hboard.1 hboard.2.1 hroom hstat hkw
  have hbcB : board.baseCard baseObj = printed :=
    singleToken_baseCard board baseObj hboard.2.1 rfl rfl rfl hroom
  have hnotBat : board.isBattle baseObj = false := by
    unfold Game.isBattle Game.hasType; rw [hl4.1]; exact hnoBat
  have hnotPw : board.isPlaneswalker baseObj = false := by
    unfold Game.isPlaneswalker Game.hasType; rw [hl4.1]; exact hnoPw
  have hnotSaga : board.hasSubtype baseObj .saga = false := hl4.2 .saga hnoSaga
  have hnotAura : board.isAura baseObj = false := by
    unfold Game.isAura; rw [hl4.2 .aura hnoAura]; simp
  have hmkBoard : mkEtbLookaheadBoard g baseObj
      { cur := baseObj, rawCounters := #[], curCause := none } none none = board := by
    unfold mkEtbLookaheadBoard mkEtbStackCharBoard
    simp [board]
  exact applyEtbReplacements_of_board_clean g board ctrl printed hord hmkBoard hbfB hboard.2.1
    hbcB hl6.1 hl6.2 hnotBat hnotPw hnotSaga hnotAura hday hnotIS hkw

private theorem cardSubtype_beq_false_of_ne {a b : CardSubtype} (h : a ≠ b) : (a == b) = false := by
  cases a with | mk i => cases b with | mk j =>
    have hij : i ≠ j := fun he => h (by subst he; rfl)
    change (i == j) = false
    exact beq_false_of_ne hij

private theorem cardSubtype_contains_false_of_not_mem (xs : Array CardSubtype) (s : CardSubtype)
    (hnm : s ∉ xs) : xs.contains s = false := by
  simp only [Array.contains, Array.any_eq_false]
  intro i hi
  have hne : xs[i] ≠ s := fun he => hnm (he ▸ Array.getElem_mem hi)
  have hbf := cardSubtype_beq_false_of_ne hne.symm
  simp [hbf]

private theorem saga_englishName : CardSubtype.saga.englishName = "Saga" := by
  unfold CardSubtype.saga; exact CardSubtype.ofName_englishName "Saga" _

private theorem saga_ne_of_englishName {b : CardSubtype} {nb : String}
    (hb : b.englishName = nb) (hne : "Saga" ≠ nb) : CardSubtype.saga ≠ b :=
  cardSubtype_ne_of_englishName saga_englishName hb hne

private theorem predefinedTokenPrinted_not_aura_of_not_role (p : PredefinedToken)
    (hnr : p.isRole = false) :
    (predefinedTokenPrinted p).subtypes.contains .aura = false := by
  apply cardSubtype_contains_false_of_not_mem
  intro hmem
  have hr := (predefinedTokenPrinted_isRole_iff_aura p).mpr hmem
  rw [hnr] at hr
  cases hr

private theorem predefinedTokenPrinted_not_saga (p : PredefinedToken) :
    (predefinedTokenPrinted p).subtypes.contains .saga = false := by
  apply cardSubtype_contains_false_of_not_mem
  intro hmem
  rw [← Array.mem_toList_iff] at hmem
  cases p <;>
    simp only [predefinedTokenPrinted, treasureToken, goldToken, walkerToken, creatureToken,
      foodToken, clueToken, bloodToken, powerstoneToken, vibraniumToken, heartwoodToken,
      shardToken, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.treasure; exact CardSubtype.ofName_englishName "Treasure" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.gold; exact CardSubtype.ofName_englishName "Gold" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.zombie; exact CardSubtype.ofName_englishName "Zombie" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.food; exact CardSubtype.ofName_englishName "Food" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.clue; exact CardSubtype.ofName_englishName "Clue" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.blood; exact CardSubtype.ofName_englishName "Blood" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.powerstone; exact CardSubtype.ofName_englishName "Powerstone" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.incubator; exact CardSubtype.ofName_englishName "Incubator" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.map; exact CardSubtype.ofName_englishName "Map" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.junk; exact CardSubtype.ofName_englishName "Junk" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.lander; exact CardSubtype.ofName_englishName "Lander" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.mutagen; exact CardSubtype.ofName_englishName "Mutagen" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.vibranium; exact CardSubtype.ofName_englishName "Vibranium" _) (by decide) hmem
  · exact saga_ne_of_englishName (by unfold CardSubtype.heartwood; exact CardSubtype.ofName_englishName "Heartwood" _) (by decide) hmem
  · rcases hmem with h | h
    · exact saga_ne_of_englishName aura_englishName (by decide) h
    · exact saga_ne_of_englishName (by unfold CardSubtype.role; exact CardSubtype.ofName_englishName "Role" _) (by decide) h
  · rcases hmem with h | h
    · exact saga_ne_of_englishName aura_englishName (by decide) h
    · exact saga_ne_of_englishName (by unfold CardSubtype.role; exact CardSubtype.ofName_englishName "Role" _) (by decide) h
  · rcases hmem with h | h
    · exact saga_ne_of_englishName aura_englishName (by decide) h
    · exact saga_ne_of_englishName (by unfold CardSubtype.role; exact CardSubtype.ofName_englishName "Role" _) (by decide) h
  · rcases hmem with h | h
    · exact saga_ne_of_englishName aura_englishName (by decide) h
    · exact saga_ne_of_englishName (by unfold CardSubtype.role; exact CardSubtype.ofName_englishName "Role" _) (by decide) h
  · rcases hmem with h | h
    · exact saga_ne_of_englishName aura_englishName (by decide) h
    · exact saga_ne_of_englishName (by unfold CardSubtype.role; exact CardSubtype.ofName_englishName "Role" _) (by decide) h
  · rcases hmem with h | h
    · exact saga_ne_of_englishName aura_englishName (by decide) h
    · exact saga_ne_of_englishName (by unfold CardSubtype.role; exact CardSubtype.ofName_englishName "Role" _) (by decide) h
  · rcases hmem with h | h
    · exact saga_ne_of_englishName aura_englishName (by decide) h
    · exact saga_ne_of_englishName (by unfold CardSubtype.role; exact CardSubtype.ofName_englishName "Role" _) (by decide) h
  · rcases hmem with h | h
    · exact saga_ne_of_englishName aura_englishName (by decide) h
    · exact saga_ne_of_englishName (by unfold CardSubtype.role; exact CardSubtype.ofName_englishName "Role" _) (by decide) h
  · exact saga_ne_of_englishName (by unfold CardSubtype.shard; exact CardSubtype.ofName_englishName "Shard" _) (by decide) hmem

private theorem withBatchCoreReturn_some_clean {α : Type} (g : Game) (bid : BatchId)
    (f : Game → Game × α) (g1 : Game) (r1 : α) (nextCause? : Option EventCause)
    (hBat : g.currentBatch = some (bid, none))
    (hSup : g.openBatchSuppressInteractive = false)
    (hOver : g.over = false) (hTasks : g.tasks = #[])
    (hf : f g = (g1, r1))
    (hF : g1.currentBatch = some (bid, nextCause?)) :
    let res := g.withBatchCoreReturn none f
    res.2 = r1 ∧
    res.1.objects = g1.objects ∧
    res.1.activeEffects = g1.activeEffects ∧
    res.1.players = g1.players ∧
    res.1.pendingPfeCheck = g1.pendingPfeCheck ∧
    res.1.queuedLinkedExile = g1.queuedLinkedExile ∧
    res.1.sbaPaused = g1.sbaPaused ∧
    res.1.currentBatch = some (bid, nextCause?) ∧
    res.1.pending = g1.pending ∧
    res.1.over = g1.over ∧
    res.1.openBatch = g1.openBatch ∧
    res.1.tasks = g1.tasks ∧
    res.1.openBatchSuppressInteractive = false ∧
    res.1.stateIndex.battlefieldIds = g1.stateIndex.battlefieldIds ∧
    (∀ id, res.1.stateIndex.findObjIdx? id = g1.stateIndex.findObjIdx? id) := by
  have hRep : g.suppressInteractiveReplay = false := by
    unfold Game.suppressInteractiveReplay; simp [hTasks]
  have hgEq : ({ g with currentBatch := some (bid, none), openBatchSuppressInteractive := false } : Game) = g := by
    cases g with
    | mk core os ti ts pc ev =>
      cases core
      simp only at hBat hSup
      subst hBat hSup
      rfl
  unfold Game.withBatchCoreReturn
  simp only [hBat, hSup, hOver, hRep, Bool.false_or, Option.orElse_none, hgEq, hf, hF]
  have htar : ∀ b : Bool, (if b = true then nextCause? else nextCause?) = nextCause? := fun b => by
    cases b <;> rfl
  have hg2Core : ∀ (r : Option (BatchId × Option EventCause)),
      let g2Core :=
        match r with
        | some (pBid, pCause?) =>
          if pBid == bid && pCause? != nextCause? then g1.change (.setPausedBatchCause nextCause?)
          else { g1 with currentBatch := some (bid, nextCause?) }
        | none => { g1 with currentBatch := some (bid, nextCause?) }
      let g2 : Game := { g2Core with openBatchSuppressInteractive := false }
      g2.objects = g1.objects ∧
      g2.activeEffects = g1.activeEffects ∧
      g2.players = g1.players ∧
      g2.pendingPfeCheck = g1.pendingPfeCheck ∧
      g2.queuedLinkedExile = g1.queuedLinkedExile ∧
      g2.sbaPaused = g1.sbaPaused ∧
      g2.currentBatch = some (bid, nextCause?) ∧
      g2.pending = g1.pending ∧
      g2.over = g1.over ∧
      g2.openBatch = g1.openBatch ∧
      g2.tasks = g1.tasks ∧
      True ∧
      g2.stateIndex.battlefieldIds = g1.stateIndex.battlefieldIds ∧
      (∀ id, g2.stateIndex.findObjIdx? id = g1.stateIndex.findObjIdx? id) := by
    intro r
    cases r with
    | none =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl, fun _ => rfl⟩
    | some p =>
      rcases p with ⟨pBid, pCause?⟩
      dsimp only
      cases hcc : (pBid == bid && pCause? != nextCause?) with
      | true =>
        simp only [↓reduceIte]
        unfold Game.change Game.applyEngineEvent
        dsimp only [GameEvent.change]
        rw [applyChange_setPausedBatchCause_eq]
        have hpe := pushEvent_preserves_bf_and_find g1
          (GameEvent.engine g1.turnNumber (.setPausedBatchCause nextCause?))
        have hcbPush : (g1.pushEvent (GameEvent.engine g1.turnNumber (.setPausedBatchCause nextCause?))).currentBatch =
            some (bid, nextCause?) := hF
        rw [hcbPush]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, hpe.1, hpe.2⟩
      | false =>
        change
          let g2 : Game := { { g1 with currentBatch := some (bid, nextCause?) } with openBatchSuppressInteractive := false }
          g2.objects = g1.objects ∧ g2.activeEffects = g1.activeEffects ∧ g2.players = g1.players ∧
          g2.pendingPfeCheck = g1.pendingPfeCheck ∧ g2.queuedLinkedExile = g1.queuedLinkedExile ∧
          g2.sbaPaused = g1.sbaPaused ∧ g2.currentBatch = some (bid, nextCause?) ∧
          g2.pending = g1.pending ∧ g2.over = g1.over ∧ g2.openBatch = g1.openBatch ∧
          g2.tasks = g1.tasks ∧ True ∧ g2.stateIndex.battlefieldIds = g1.stateIndex.battlefieldIds ∧
          (∀ id, g2.stateIndex.findObjIdx? id = g1.stateIndex.findObjIdx? id)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl, fun _ => rfl⟩
  simp only [Option.map_some, Option.join_some, Option.isSome_none, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, htar]
  exact ⟨trivial, hg2Core _⟩

private theorem withBatchCoreReturn_none_eq {α : Type} (g : Game) (f : Game → Game × α)
    (g1 : Game) (r1 : α)
    (hBat : g.currentBatch = none) (hSup : g.openBatchSuppressInteractive = false)
    (hOver : g.over = false) (hRep : g.suppressInteractiveReplay = false)
    (hf : f { g with
      currentBatch := some (⟨g.nextBatchId⟩, none)
      openBatch := g.captureOpenBatchSnapshot
      openBatchSuppressInteractive := false } = (g1, r1))
    (hPend : g1.pending = .none) (hRep1 : g1.suppressInteractiveReplay = false) :
    g.withBatchCoreReturn none f =
      (g1.finishOpenBatchSync ⟨g.nextBatchId⟩ g.events.size (suppressInteractive := false), r1) := by
  unfold Game.withBatchCoreReturn
  simp only [hBat, hSup, hOver, hRep, Bool.false_or, hf, hPend, hRep1, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

private theorem createOneToken_openBatch_clean (gB : Game) (ctrl : PlayerId) (printed : CardDef)
    (bid : BatchId) (cRes : Game × GameObject) (nextCause? : Option EventCause)
    (hSba : gB.sbaPaused = false) (hLiv : gB.stillInGame ctrl = true)
    (hProh : gB.tokenProhibited ctrl printed = false)
    (hNorm : ({ printed with isToken := true, otherFace := printed.otherFace.map (fun f => { f with isToken := true }) } : CardDef) = printed)
    (hBat : gB.currentBatch = some (bid, none))
    (hSup : gB.openBatchSuppressInteractive = false)
    (hOver : gB.over = false) (hTasks : gB.tasks = #[])
    (hetb : gB.applyEtbReplacements
      (cleanEnteringTokenObj ctrl printed gB.nextObjectId gB.timestamp)
      (asOf := gB.timestamp) (extraCounters := #[]) (cause := none)
      (nonCastBattlefield := true) (resumeState? := none) =
      cleanEtbResult (cleanEnteringTokenObj ctrl printed gB.nextObjectId gB.timestamp))
    (hcRes : createOneTokenCommit gB ctrl printed ⟨gB.nextObjectId⟩
      (cleanEtbResult (cleanEnteringTokenObj ctrl printed gB.nextObjectId gB.timestamp)) true = cRes)
    (hCommitBat : cRes.1.currentBatch = some (bid, nextCause?)) :
    let res := gB.createOneToken ctrl printed (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := none) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)
    res.2 = cRes.2 ∧
    res.1.objects = cRes.1.objects ∧
    res.1.activeEffects = cRes.1.activeEffects ∧
    res.1.players = cRes.1.players ∧
    res.1.pendingPfeCheck = cRes.1.pendingPfeCheck ∧
    res.1.queuedLinkedExile = cRes.1.queuedLinkedExile ∧
    res.1.sbaPaused = cRes.1.sbaPaused ∧
    res.1.currentBatch = some (bid, nextCause?) ∧
    res.1.pending = cRes.1.pending ∧
    res.1.over = cRes.1.over ∧
    res.1.openBatch = cRes.1.openBatch ∧
    res.1.tasks = cRes.1.tasks ∧
    res.1.openBatchSuppressInteractive = false ∧
    res.1.stateIndex.battlefieldIds = cRes.1.stateIndex.battlefieldIds ∧
    (∀ id, res.1.stateIndex.findObjIdx? id = cRes.1.stateIndex.findObjIdx? id) := by
  intro res
  unfold res Game.createOneToken
  simp only [hSba, hLiv, hProh, hBat, Option.isSome_some, Bool.false_eq_true, Bool.not_true,
    Bool.false_and, ↓reduceIte]
  apply withBatchCoreReturn_some_clean gB bid _ cRes.1 cRes.2 nextCause? hBat hSup hOver hTasks _ hCommitBat
  simp only [hNorm, Option.bind_none, bindTokenCreatorId]
  have hbaseEq :
      ({ id := ⟨gB.nextObjectId⟩, printed := printed, owner := ctrl,
         controller := some ctrl, defaultController := some ctrl, zone := .battlefield,
         attachedTo := none, attachedToPlayer := none,
         status := { tapped := false, summoningSick := true,
                     attackingTarget := gB.resolveEnteringAttackTarget? ctrl false none,
                     prepared := printed.entersPrepared, isEmbalmed := false },
         timestamp := gB.timestamp + 1 } : GameObject) =
      cleanEnteringTokenObj ctrl printed gB.nextObjectId gB.timestamp := rfl
  rw [hbaseEq, hetb]
  have hcons : gB.consumeReplacementOrder #[] = gB := by
    unfold Game.consumeReplacementOrder; simp
  dsimp only [cleanEtbResult]
  simp only [Bool.false_eq_true, ↓reduceIte, hcons]
  exact hcRes

private theorem applyZoneCreatedEvent_emptyBoard_clean (gPush : Game) (eo : EventObject)
    (ctrl : PlayerId) (printed : CardDef) (newId : ObjectId) (evIdx? : Option Nat)
    (hobj : gPush.objects = #[]) (hbfIds : gPush.stateIndex.battlefieldIds = #[])
    (hcnt : gPush.stateIndex.objCount = 0)
    (histok : printed.isToken = true)
    (hof : printed.otherFace.map (fun f => { f with isToken := true }) = printed.otherFace)
    (heoId : eo.id = some newId) (heoPr : eo.printed = some printed)
    (heoZone : eo.zone = .battlefield) (heoOwn : eo.owner = ctrl)
    (heoCtrl : eo.controller = some ctrl) (heoDefCtrl : eo.defaultController = some ctrl)
    (heoTok : eo.token = true) (heoTap : eo.tapped = false)
    (heoPh : eo.phasedOut = false) (heoFd : eo.faceDown = false)
    (heoAtk : eo.attackingTarget = none) (heoCnt : eo.counters = #[])
    (heoPrep : eo.prepared = false) (heoCopy : eo.isCopy = false)
    (heoCmd : eo.isCommander = false) (heoAtt : eo.attachedTo = none)
    (heoAttPl : eo.attachedToPlayer = none) (heoCop : eo.copiable.isSome = true) :
    let g1 := gPush.applyZoneCreatedEvent eo ctrl evIdx?
    ∃ tok : GameObject,
      g1.objects = #[tok] ∧
      g1.activeEffects = gPush.activeEffects ∧
      g1.players = gPush.players ∧
      g1.pendingPfeCheck = gPush.pendingPfeCheck ∧
      g1.queuedLinkedExile = gPush.queuedLinkedExile ∧
      g1.sbaPaused = gPush.sbaPaused ∧
      g1.currentBatch = gPush.currentBatch ∧
      g1.continuations = gPush.continuations ∧
      g1.pending = gPush.pending ∧
      g1.over = gPush.over ∧
      g1.openBatch = gPush.openBatch ∧
      g1.tasks = gPush.tasks ∧
      g1.stateIndex.battlefieldIds = #[tok.id] ∧
      g1.stateIndex.findObjIdx? tok.id = some 0 ∧
      tok.id = newId ∧
      tok.zone = .battlefield ∧
      tok.owner = ctrl ∧
      tok.controller = some ctrl ∧
      tok.defaultController = some ctrl ∧
      tok.printed = printed ∧
      tok.printed.isToken = true ∧
      tok.isCopy = false ∧
      tok.isLkiSnapshot = false ∧
      tok.meldCards = none ∧
      tok.status.tapped = false ∧
      tok.status.summoningSick = true ∧
      tok.status.phasedOut = false ∧
      tok.status.faceDown = false ∧
      tok.status.prepared = false ∧
      tok.status.attackingTarget = none ∧
      tok.status.blocking = #[] ∧
      tok.status.worldSupertypeSince = none := by
  have hcard : adjustTokenCardDef true eo.toCardDef = printed := by
    simp only [EventObject.toCardDef, heoPr, adjustTokenCardDef, hof]
    cases printed; simp only at histok; subst histok; rfl
  have hownZone : Zone.battlefield.toOwnerZone ctrl = .battlefield := rfl
  have hbfEq : (Zone.battlefield == Zone.battlefield) = true := rfl
  have hbfSt : (Zone.battlefield == Zone.stack) = false := rfl
  have hins : ∀ (g1 : Game) (id : ObjectId), g1.insertIntoZoneList id .battlefield none = g1 :=
    fun _ _ => rfl
  have hputClean : ∀ (o : GameObject),
      o.zone = .battlefield →
      (gPush.putObject o).objects = #[o] ∧
      (gPush.putObject o).activeEffects = gPush.activeEffects ∧
      (gPush.putObject o).players = gPush.players ∧
      (gPush.putObject o).pendingPfeCheck = gPush.pendingPfeCheck ∧
      (gPush.putObject o).queuedLinkedExile = gPush.queuedLinkedExile ∧
      (gPush.putObject o).sbaPaused = gPush.sbaPaused ∧
      (gPush.putObject o).currentBatch = gPush.currentBatch ∧
      (gPush.putObject o).continuations = gPush.continuations ∧
      (gPush.putObject o).pending = gPush.pending ∧
      (gPush.putObject o).over = gPush.over ∧
      (gPush.putObject o).openBatch = gPush.openBatch ∧
      (gPush.putObject o).tasks = gPush.tasks ∧
      (gPush.putObject o).stateIndex.battlefieldIds = #[o.id] ∧
      (gPush.putObject o).stateIndex.findObjIdx? o.id = some 0 := by
    intro o hz1
    have hfindNone : gPush.findObjectIdx? o.id = none := by
      unfold Game.findObjectIdx?
      simp only [hobj, Array.size_empty, Array.findIdx?_empty]
      split
      · cases gPush.stateIndex.findObjIdx? o.id <;> rfl
      · rfl
    have hsc : (gPush.stateIndex.objCount == gPush.objects.size) = true := by
      simp [hobj, hcnt]
    have hputEq : gPush.putObject o =
        { gPush with
          objects := #[o]
          stateIndex := gPush.stateIndex.recordInsert o 0 (by simp [hcnt]) } := by
      unfold Game.putObject
      dsimp only
      split
      · rename_i i hfound
        simp only [hsc, ↓reduceIte] at hfound
        rw [hfindNone] at hfound
        cases hfound
      · simp only [hobj, Array.size_empty, hcnt, beq_self_eq_true, ↓reduceIte, Array.push_empty]
    rw [hputEq]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · unfold StateIndex.recordInsert StateIndex.addZoneId StateIndex.setObjIdx
      rw [hz1]
      dsimp only
      split <;> simp [hbfIds]
    · unfold StateIndex.recordInsert
      have hadd := StateIndex.addZoneId_objFields (gPush.stateIndex.setObjIdx o.id (some 0)) o.id o.zone
      unfold StateIndex.findObjIdx?
      rw [hadd.2.1, hadd.2.2]
      exact StateIndex.setObjIdx_findObjIdx?_self gPush.stateIndex o.id (some 0)
  unfold Game.applyZoneCreatedEvent
  simp only [heoId, heoZone, heoOwn, hownZone, heoTok, hcard, heoCtrl, heoDefCtrl,
    heoTap, heoPh, heoFd, heoAtk, heoCnt, heoPrep, heoCopy, heoCmd, heoAtt, heoAttPl, heoCop,
    hbfEq, hbfSt, Bool.not_false, Bool.true_and, Bool.or_false, ↓reduceIte,
    Array.isEmpty_empty, Option.orElse_some, Option.getD_some, hins]
  suffices ∀ (o : GameObject),
      o.id = newId → o.zone = .battlefield → o.owner = ctrl → o.controller = some ctrl →
      o.defaultController = some ctrl → o.printed = printed → o.isCopy = false →
      o.isLkiSnapshot = false → o.meldCards = none → o.status.tapped = false →
      o.status.summoningSick = true → o.status.phasedOut = false → o.status.faceDown = false →
      o.status.prepared = false → o.status.attackingTarget = none →
      o.status.blocking = #[] → o.status.worldSupertypeSince = none →
      ∃ tok : GameObject,
        (gPush.putObject o).objects = #[tok] ∧
        (gPush.putObject o).activeEffects = gPush.activeEffects ∧
        (gPush.putObject o).players = gPush.players ∧
        (gPush.putObject o).pendingPfeCheck = gPush.pendingPfeCheck ∧
        (gPush.putObject o).queuedLinkedExile = gPush.queuedLinkedExile ∧
        (gPush.putObject o).sbaPaused = gPush.sbaPaused ∧
        (gPush.putObject o).currentBatch = gPush.currentBatch ∧
        (gPush.putObject o).continuations = gPush.continuations ∧
        (gPush.putObject o).pending = gPush.pending ∧
        (gPush.putObject o).over = gPush.over ∧
        (gPush.putObject o).openBatch = gPush.openBatch ∧
        (gPush.putObject o).tasks = gPush.tasks ∧
        (gPush.putObject o).stateIndex.battlefieldIds = #[tok.id] ∧
        (gPush.putObject o).stateIndex.findObjIdx? tok.id = some 0 ∧
        tok.id = newId ∧ tok.zone = .battlefield ∧ tok.owner = ctrl ∧
        tok.controller = some ctrl ∧ tok.defaultController = some ctrl ∧
        tok.printed = printed ∧ tok.printed.isToken = true ∧
        tok.isCopy = false ∧ tok.isLkiSnapshot = false ∧ tok.meldCards = none ∧
        tok.status.tapped = false ∧ tok.status.summoningSick = true ∧
        tok.status.phasedOut = false ∧ tok.status.faceDown = false ∧
        tok.status.prepared = false ∧ tok.status.attackingTarget = none ∧
        tok.status.blocking = #[] ∧ tok.status.worldSupertypeSince = none by
    exact this _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have hpc := hputClean o h2
  exact ⟨o, hpc.1, hpc.2.1, hpc.2.2.1, hpc.2.2.2.1, hpc.2.2.2.2.1, hpc.2.2.2.2.2.1,
    hpc.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.2.1,
    hpc.2.2.2.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpc.2.2.2.2.2.2.2.2.2.2.2.2.2,
    h1, h2, h3, h4, h5, h6, h6 ▸ histok, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

private theorem recordCreated_emptyBoard_clean (gOpen : Game) (ctrl : PlayerId)
    (printed : CardDef) (bid : BatchId) (eo : EventObject) (rawCause : EventCause)
    (cause' : EventCause) (bumpId? : Option EffectId) (nextCause? : Option EventCause)
    (hrc : gOpen.resolveCauseInBatch none rawCause = (cause', bumpId?, nextCause?))
    (hobj : gOpen.objects = #[]) (heff : gOpen.activeEffects = #[])
    (hcont : gOpen.continuations = #[]) (hqle : gOpen.queuedLinkedExile = #[])
    (hpfe : gOpen.pendingPfeCheck = #[]) (hsba : gOpen.sbaPaused = false)
    (hbat : gOpen.currentBatch = some (bid, none))
    (hover : gOpen.over = false) (hpend : gOpen.pending = .none)
    (htasks : gOpen.tasks = #[])
    (hixEv : gOpen.stateIndex.indexedEventsSize = gOpen.events.size)
    (hixBf : gOpen.stateIndex.battlefieldIds = #[])
    (hixCnt : gOpen.stateIndex.objCount = 0)
    (histok : printed.isToken = true)
    (hof : printed.otherFace.map (fun f => { f with isToken := true }) = printed.otherFace)
    (heoId : eo.id = some ⟨gOpen.nextObjectId⟩) (heoPr : eo.printed = some printed)
    (heoZone : eo.zone = .battlefield) (heoOwn : eo.owner = ctrl)
    (heoCtrl : eo.controller = some ctrl) (heoDefCtrl : eo.defaultController = some ctrl)
    (heoTok : eo.token = true) (heoTap : eo.tapped = false)
    (heoPh : eo.phasedOut = false) (heoFd : eo.faceDown = false)
    (heoAtk : eo.attackingTarget = none) (heoCnt : eo.counters = #[])
    (heoPrep : eo.prepared = false) (heoCopy : eo.isCopy = false)
    (heoCmd : eo.isCommander = false) (heoAtt : eo.attachedTo = none)
    (heoAttPl : eo.attachedToPlayer = none) (heoCop : eo.copiable.isSome = true) :
    let gRec := gOpen.record (GameEvent.created gOpen.turnNumber ctrl eo (cause := rawCause))
    ∃ tok : GameObject,
      gRec.objects = #[tok] ∧
      gRec.activeEffects = #[] ∧
      gRec.players = gOpen.players ∧
      gRec.pendingPfeCheck = #[] ∧
      gRec.queuedLinkedExile = #[] ∧
      gRec.sbaPaused = false ∧
      gRec.currentBatch = some (bid, nextCause?) ∧
      gRec.continuations = #[] ∧
      gRec.pending = .none ∧
      gRec.over = false ∧
      gRec.openBatch = gOpen.openBatch ∧
      gRec.tasks = #[] ∧
      gRec.stateIndex.battlefieldIds = #[tok.id] ∧
      gRec.stateIndex.findObjIdx? tok.id = some 0 ∧
      tok.id = ⟨gOpen.nextObjectId⟩ ∧
      tok.zone = .battlefield ∧
      tok.owner = ctrl ∧
      tok.controller = some ctrl ∧
      tok.defaultController = some ctrl ∧
      tok.printed = printed ∧
      tok.printed.isToken = true ∧
      tok.isCopy = false ∧
      tok.isLkiSnapshot = false ∧
      tok.meldCards = none ∧
      tok.status.tapped = false ∧
      tok.status.summoningSick = true ∧
      tok.status.phasedOut = false ∧
      tok.status.faceDown = false ∧
      tok.status.prepared = false ∧
      tok.status.attackingTarget = none ∧
      tok.status.blocking = #[] ∧
      tok.status.worldSupertypeSince = none := by
  intro gRec
  let evCreate : GameEvent := .rules gOpen.turnNumber (.zone (.created eo ctrl)) cause' (some bid)
  let gPush : Game :=
    { gOpen.pushEvent evCreate with
      nextBatchId := max gOpen.nextBatchId (bid.raw + 1)
      currentBatch := some (bid, nextCause?) }
  have heoIdNone : eo.id.isNone = false := by rw [heoId]; rfl
  have heoNotPh : (eo.zone != .battlefield || !eo.phasedOut) = true := by
    rw [heoPh]; simp
  have hgRecEq : gRec =
      match bumpId? with
      | some actualId =>
        let g1 := gPush.applyZoneCreatedEvent eo ctrl (some gOpen.events.size)
        { g1 with nextEffectId := max g1.nextEffectId (actualId.raw + 1) }
      | none => gPush.applyZoneCreatedEvent eo ctrl (some gOpen.events.size) := by
    have hcbPush : ∀ ev, (gOpen.pushEvent ev).currentBatch = some (bid, none) := fun _ => hbat
    have hnbPush : ∀ ev, (gOpen.pushEvent ev).nextBatchId = gOpen.nextBatchId := fun _ => rfl
    unfold gRec Game.record Game.applyEvent Game.applySingleRulesEventInBatch
    simp only [hbat, hcbPush, hnbPush, Option.map_some, Option.join_some, GameEvent.created, hrc, heoIdNone,
      Bool.false_eq_true, ↓reduceIte]
    have hchgEq := gPush.applyChange_zoneCreated_noEff eo ctrl (some gOpen.events.size) heff heoNotPh
    cases bumpId? with
    | none => exact hchgEq
    | some actualId =>
      exact congrArg (fun g1 => { g1 with nextEffectId := max g1.nextEffectId (actualId.raw + 1) }) hchgEq
  have hgPush := pushEvent_preserves_bf_and_find gOpen evCreate
  have hgPushCnt : gPush.stateIndex.objCount = 0 := by
    unfold gPush Game.pushEvent
    dsimp only
    rw [hixEv]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact (StateIndex.recordEvent_objFields gOpen.stateIndex evCreate gOpen.events.size).1.trans hixCnt
  have hzc := applyZoneCreatedEvent_emptyBoard_clean gPush eo ctrl printed ⟨gOpen.nextObjectId⟩
    (some gOpen.events.size) hobj (hgPush.1.trans hixBf) hgPushCnt histok hof
    heoId heoPr heoZone heoOwn heoCtrl heoDefCtrl heoTok heoTap heoPh heoFd
    heoAtk heoCnt heoPrep heoCopy heoCmd heoAtt heoAttPl heoCop
  rcases hzc with ⟨tok, hzcRest⟩
  rw [hgRecEq]
  cases bumpId? with
  | none =>
    exact ⟨tok, hzcRest.1, hzcRest.2.1.trans heff, hzcRest.2.2.1,
      hzcRest.2.2.2.1.trans hpfe, hzcRest.2.2.2.2.1.trans hqle, hzcRest.2.2.2.2.2.1.trans hsba,
      hzcRest.2.2.2.2.2.2.1, hzcRest.2.2.2.2.2.2.2.1.trans hcont,
      hzcRest.2.2.2.2.2.2.2.2.1.trans hpend, hzcRest.2.2.2.2.2.2.2.2.2.1.trans hover,
      hzcRest.2.2.2.2.2.2.2.2.2.2.1, hzcRest.2.2.2.2.2.2.2.2.2.2.2.1.trans htasks,
      hzcRest.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | some actualId =>
    exact ⟨tok, hzcRest.1, hzcRest.2.1.trans heff, hzcRest.2.2.1,
      hzcRest.2.2.2.1.trans hpfe, hzcRest.2.2.2.2.1.trans hqle, hzcRest.2.2.2.2.2.1.trans hsba,
      hzcRest.2.2.2.2.2.2.1, hzcRest.2.2.2.2.2.2.2.1.trans hcont,
      hzcRest.2.2.2.2.2.2.2.2.1.trans hpend, hzcRest.2.2.2.2.2.2.2.2.2.1.trans hover,
      hzcRest.2.2.2.2.2.2.2.2.2.2.1, hzcRest.2.2.2.2.2.2.2.2.2.2.2.1.trans htasks,
      hzcRest.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem createOneTokenCommit_emptyBoard_clean (gOpen : Game) (ctrl : PlayerId)
    (printed : CardDef) (bid : BatchId)
    (hliv : gOpen.stillInGame ctrl = true)
    (hobj : gOpen.objects = #[]) (heff : gOpen.activeEffects = #[])
    (hcont : gOpen.continuations = #[]) (hqle : gOpen.queuedLinkedExile = #[])
    (hpfe : gOpen.pendingPfeCheck = #[]) (hsba : gOpen.sbaPaused = false)
    (hbat : gOpen.currentBatch = some (bid, none))
    (hover : gOpen.over = false) (hpend : gOpen.pending = .none)
    (htasks : gOpen.tasks = #[])
    (hixEv : gOpen.stateIndex.indexedEventsSize = gOpen.events.size)
    (hixBf : gOpen.stateIndex.battlefieldIds = #[])
    (hixCnt : gOpen.stateIndex.objCount = 0)
    (histok : printed.isToken = true)
    (hof : printed.otherFace.map (fun f => { f with isToken := true }) = printed.otherFace)
    (hprep : printed.entersPrepared = false) :
    let baseObj := cleanEnteringTokenObj ctrl printed gOpen.nextObjectId gOpen.timestamp
    let resCommit := createOneTokenCommit gOpen ctrl printed ⟨gOpen.nextObjectId⟩ (cleanEtbResult baseObj) true
    ∃ tok : GameObject, ∃ nextCause? : Option EventCause,
      resCommit.1.objects = #[tok] ∧
      resCommit.1.activeEffects = #[] ∧
      resCommit.1.players = gOpen.players ∧
      resCommit.1.pendingPfeCheck = #[] ∧
      resCommit.1.queuedLinkedExile = #[] ∧
      resCommit.1.sbaPaused = false ∧
      resCommit.1.currentBatch = some (bid, nextCause?) ∧
      resCommit.1.pending = .none ∧
      resCommit.1.over = false ∧
      resCommit.1.openBatch = gOpen.openBatch ∧
      resCommit.1.tasks = #[] ∧
      resCommit.1.stateIndex.battlefieldIds = #[tok.id] ∧
      resCommit.1.stateIndex.findObjIdx? tok.id = some 0 ∧
      resCommit.2 = tok ∧
      tok.id = ⟨gOpen.nextObjectId⟩ ∧
      tok.zone = .battlefield ∧
      tok.owner = ctrl ∧
      tok.controller = some ctrl ∧
      tok.defaultController = some ctrl ∧
      tok.printed = printed ∧
      tok.printed.isToken = true ∧
      tok.isCopy = false ∧
      tok.isLkiSnapshot = false ∧
      tok.meldCards = none ∧
      tok.status.tapped = false ∧
      tok.status.summoningSick = true ∧
      tok.status.phasedOut = false ∧
      tok.status.faceDown = false ∧
      tok.status.attackingTarget = none ∧
      tok.status.blocking = #[] ∧
      tok.status.worldSupertypeSince = none := by
  intro baseObj resCommit
  have hsnap :
      let eo := gOpen.snapshot baseObj
      eo.id = some ⟨gOpen.nextObjectId⟩ ∧ eo.printed = some printed ∧ eo.zone = .battlefield ∧
      eo.owner = ctrl ∧ eo.controller = some ctrl ∧ eo.defaultController = some ctrl ∧
      eo.token = true ∧ eo.tapped = false ∧ eo.phasedOut = false ∧ eo.faceDown = false ∧
      eo.attackingTarget = none ∧ eo.counters = #[] ∧ eo.prepared = false ∧
      eo.isCopy = false ∧ eo.isCommander = false ∧ eo.attachedTo = none ∧
      eo.attachedToPlayer = none ∧ eo.copiable.isSome = true := by
    have hls : gOpen.layerSummary = {} := by unfold Game.layerSummary; rw [heff]; rfl
    have hbf : gOpen.battlefield = #[] := Game.battlefield_empty gOpen hobj
    have hnotLeft : ∀ (h : ctrl.idx < gOpen.players.size), (gOpen.playerOf ctrl h).leftTheGame = false := by
      intro h
      unfold Game.stillInGame Game.HasPlayer at hliv
      simp only [h, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at hliv
      exact hliv.2
    have hctrlOf : gOpen.controllerOf baseObj = some ctrl := by
      have hnoAtt : gOpen.hasAttachedGainControlAura {} ⟨gOpen.nextObjectId⟩ = false := by
        unfold Game.hasAttachedGainControlAura; simp [hbf]
      have hbfNe : (Zone.battlefield != Zone.battlefield) = false := rfl
      have hbfNeCmd : (Zone.battlefield == Zone.command) = false := rfl
      unfold Game.controllerOf Game.effectiveController? Game.effectiveControllerWithApplied
        Game.initialControllerOf
      simp [hls, hnoAtt, hbfNe, hbfNeCmd, baseObj, cleanEnteringTokenObj]
      exact hnotLeft
    have hsnapCopy : snapshotIsCopy gOpen baseObj = false := by
      unfold snapshotIsCopy
      simp [hls, baseObj, cleanEnteringTokenObj]
    have hcan : CounterBag.canonical #[] = #[] := by decide
    unfold Game.snapshot
    dsimp only
    rw [hctrlOf, hsnapCopy]
    simp [baseObj, cleanEnteringTokenObj, histok, hprep, Status.toCounterBag, hcan]
  let eo := gOpen.snapshot baseObj
  let rawCause := gOpen.resolveOptionalCause none (fallbackCtrl := some ctrl)
  let gRec := gOpen.record (GameEvent.created gOpen.turnNumber ctrl eo (cause := rawCause))
  cases hrc : gOpen.resolveCauseInBatch none rawCause with
  | mk cause' p =>
  cases p with
  | mk bumpId? nextCause? =>
  have hgRec := recordCreated_emptyBoard_clean gOpen ctrl printed bid eo rawCause
    cause' bumpId? nextCause? hrc hobj heff hcont hqle hpfe hsba hbat hover hpend htasks
    hixEv hixBf hixCnt histok hof
    hsnap.1 hsnap.2.1 hsnap.2.2.1 hsnap.2.2.2.1 hsnap.2.2.2.2.1 hsnap.2.2.2.2.2.1
    hsnap.2.2.2.2.2.2.1 hsnap.2.2.2.2.2.2.2.1 hsnap.2.2.2.2.2.2.2.2.1
    hsnap.2.2.2.2.2.2.2.2.2.1 hsnap.2.2.2.2.2.2.2.2.2.2.1 hsnap.2.2.2.2.2.2.2.2.2.2.2.1
    hsnap.2.2.2.2.2.2.2.2.2.2.2.2.1 hsnap.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hsnap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsnap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hsnap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsnap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases hgRec with ⟨tok, htokObj, htokEff, htokPl, htokPfe, htokQle, htokSba, htokBat,
    htokCont, htokPend, htokOver, htokOpenB, htokTasks, htokBfIds, htokFindIdx, htokId,
    htokZone, htokOwn, htokCtrl, htokDefCtrl, htokPr, htokIsT, htokCopy, htokLki, htokMeld,
    htokTap, htokSick, htokPh, htokFd, htokPrep, htokAtk, htokBlk, htokWs⟩
  have hlogCommit : ∀ (msg : String),
      let gLog := gRec.logMsg msg
      gLog.findObject? ⟨gOpen.nextObjectId⟩ = some tok ∧
      gLog.ensurePreparedCopy tok = gLog ∧
      gLog.continuations.isEmpty = true ∧
      gLog.objects = #[tok] ∧
      gLog.activeEffects = #[] ∧
      gLog.players = gOpen.players ∧
      gLog.pendingPfeCheck = #[] ∧
      gLog.queuedLinkedExile = #[] ∧
      gLog.sbaPaused = false ∧
      gLog.currentBatch = some (bid, nextCause?) ∧
      gLog.pending = .none ∧
      gLog.over = false ∧
      gLog.openBatch = gOpen.openBatch ∧
      gLog.tasks = #[] ∧
      gLog.stateIndex.battlefieldIds = #[tok.id] ∧
      gLog.stateIndex.findObjIdx? tok.id = some 0 := by
    intro msg
    let gLog := gRec.logMsg msg
    have hlg := logMsg_clean gRec msg
    have hfindLog : gLog.findObject? ⟨gOpen.nextObjectId⟩ = some tok := by
      have hidEq : tok.id = ⟨gOpen.nextObjectId⟩ := htokId
      have hidxLog : gLog.stateIndex.findObjIdx? tok.id = some 0 :=
        (hlg.2.2.2.2.2.2.2.2.2.2.2 tok.id).trans htokFindIdx
      have hobjLog : gLog.objects = #[tok] := hlg.1.trans htokObj
      have hbfEq : (tok.id == tok.id) = true := by cases tok.id; exact Nat.beq_refl _
      have hfi : (#[tok] : Array GameObject).findIdx? (fun o => o.id == tok.id) = some 0 := by
        rw [Array.findIdx?_eq_some_iff_getElem]
        exact ⟨Nat.zero_lt_one, hbfEq, fun j hj => by omega⟩
      have hidxC : gLog.findObjectIdx? tok.id = some 0 := by
        unfold Game.findObjectIdx?
        simp only [hobjLog, hidxLog, hfi]
        split <;> simp [hbfEq]
      rw [← hidEq]
      unfold Game.findObject?
      rw [hidxC, hobjLog]
      rfl
    have hens : gLog.ensurePreparedCopy tok = gLog := by
      unfold Game.ensurePreparedCopy
      simp [htokPrep]
    have hcontLog : gLog.continuations.isEmpty = true := by
      rw [hlg.2.2.2.2.2.2.2.1, htokCont]; rfl
    have hopenBLog : gLog.openBatch = gOpen.openBatch := by
      unfold gLog Game.logMsg Game.change Game.applyEngineEvent
      dsimp only [GameEvent.change]
      rw [applyChange_logMsg_eq]
      exact htokOpenB
    have htasksLog : gLog.tasks = #[] := by
      unfold gLog Game.logMsg Game.change Game.applyEngineEvent
      dsimp only [GameEvent.change]
      rw [applyChange_logMsg_eq]
      exact htokTasks
    exact ⟨hfindLog, hens, hcontLog, hlg.1.trans htokObj, hlg.2.1.trans htokEff,
      hlg.2.2.2.2.1.trans htokPl, hlg.2.2.1.trans htokPfe, hlg.2.2.2.1.trans htokQle,
      hlg.2.2.2.2.2.1.trans htokSba, hlg.2.2.2.2.2.2.1.trans htokBat,
      hlg.2.2.2.2.2.2.2.2.1.trans htokPend, hlg.2.2.2.2.2.2.2.2.2.1.trans htokOver,
      hopenBLog, htasksLog, hlg.2.2.2.2.2.2.2.2.2.2.1.trans htokBfIds,
      (hlg.2.2.2.2.2.2.2.2.2.2.2 tok.id).trans htokFindIdx⟩
  have hresEq : ∃ msg : String, resCommit = (gRec.logMsg msg, tok) := by
    have hstepLog : ∀ (msg : String),
        (let g := gRec.logMsg msg
         let g := if 0 > 0 then g.logMsg s!"{msg} enters with 0 additional +1/+1 counter(s)" else g
         let g := match g.findObject? ⟨gOpen.nextObjectId⟩ with
           | some curObj => if curObj.isOnBattlefield then g.ensurePreparedCopy curObj else g
           | none => g
         let g := if true && !g.continuations.isEmpty then g.change (.recentTokenIds (g.recentTokenIds.push ⟨gOpen.nextObjectId⟩)) else g
         (g, (g.findObject? ⟨gOpen.nextObjectId⟩).orElse (fun _ => g.followMovedToZone? ⟨gOpen.nextObjectId⟩ (fun _ => true))
           |>.getD (noTokenCreated ctrl printed))) = (gRec.logMsg msg, tok) := by
      intro msg
      have hbfEq : (Zone.battlefield == Zone.battlefield) = true := rfl
      have hlc := hlogCommit msg
      simp only [Nat.not_lt_zero, Bool.false_eq_true, ↓reduceIte, hlc.1, GameObject.isOnBattlefield,
        htokZone, htokPh, hbfEq, Bool.not_false, Bool.and_self, hlc.2.1, hlc.2.2.1, Bool.not_true,
        Bool.and_false, Option.orElse_some, Option.getD_some]
    unfold resCommit createOneTokenCommit
    dsimp only [cleanEtbResult]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [createOneTokenProbeAndSnap_clean gOpen ctrl ⟨gOpen.nextObjectId⟩ baseObj rfl]
    dsimp only
    have hpe : ∀ c, createTokenEtbPersistentEffects gRec ⟨gOpen.nextObjectId⟩ { candidate := baseObj } c = gRec :=
      fun c => by unfold createTokenEtbPersistentEffects; simp
    have hrea : ∀ c, gRec.recordEnteredAttackingIfNeeded none ⟨gOpen.nextObjectId⟩ c = gRec :=
      fun _ => rfl
    rw [hpe, hrea]
    exact ⟨_, hstepLog _⟩
  rcases hresEq with ⟨msg, hresMsg⟩
  have hlc := hlogCommit msg
  rw [hresMsg]
  exact ⟨tok, nextCause?, hlc.2.2.2.1, hlc.2.2.2.2.1, hlc.2.2.2.2.2.1,
    hlc.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.2.1,
    hlc.2.2.2.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.2.2.2.1,
    hlc.2.2.2.2.2.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, rfl,
    htokId, htokZone, htokOwn, htokCtrl, htokDefCtrl, htokPr, htokIsT, htokCopy,
    htokLki, htokMeld, htokTap, htokSick, htokPh, htokFd, htokAtk, htokBlk, htokWs⟩

private theorem singleToken_hasSupertype_world_false (gx : Game) (tok : GameObject)
    (printed : CardDef)
    (hgxObj : gx.objects = #[tok]) (hgxEff : gx.activeEffects = #[])
    (hgxRb : ∀ pl ∈ gx.players, pl.ringBearerId = none)
    (htokZone : tok.zone = .battlefield) (htokPh : tok.status.phasedOut = false)
    (htokFd : tok.status.faceDown = false) (htokLki : tok.isLkiSnapshot = false)
    (htokPr : tok.printed = printed)
    (hroom : printed.isRoomCard = false)
    (hnoWorld : printed.supertypes.contains .world = false)
    (hstat : printed.staticAbilities = #[])
    (hkw : printed.keywords.all isPlainNonEtbKeyword = true) :
    gx.hasSupertype tok .world = false := by
  have hnoLM : printed.hasSimpleKeyword (.mechanic .livingMetal) = false := by
    unfold CardDef.hasSimpleKeyword KeywordAbility.hasSimple
    exact array_any_false_of_all_plain printed.keywords hkw _ (fun kw h => by
      cases kw with
      | simple sk => cases sk <;> first | rfl | cases h
      | _ => cases h)
  have hls : gx.layerSummary = {} := by unfold Game.layerSummary; rw [hgxEff]; rfl
  have hfast : gx.fastBaseCard false tok = printed := by
    unfold Game.fastBaseCard; rw [htokPr]; simp [htokFd, hroom]
  have hnoL4 : ∀ pred, gx.hasAnyL4StaticMatching tok pred false = false := fun pred => by
    unfold Game.hasAnyL4StaticMatching
    dsimp only [Id.run]
    have hcmdEmpty : gx.zoneObjects .command = #[] := by
      cases h : (gx.zoneObjects .command).isEmpty with
      | true => exact Array.isEmpty_iff.mp h
      | false =>
        have hpos : 0 < (gx.zoneObjects .command).size :=
          Nat.pos_of_ne_zero (mt Array.size_eq_zero_iff.mp (Array.isEmpty_eq_false_iff.mp h))
        have ⟨hmem, hk⟩ := Game.zoneObjects_mem_objects gx .command _ (Array.getElem_mem hpos)
        have heq : (gx.zoneObjects .command)[0] = tok := by simpa [hgxObj] using hmem
        rw [heq, htokZone] at hk; cases hk
    have hbf_all_tok : ∀ x ∈ gx.battlefield.toList, x = tok := fun x hx => by
      have hmem := (Game.battlefield_mem_objects gx x (Array.mem_toList_iff.mp hx)).1
      simpa [hgxObj] using hmem
    have hstep_tok : ∀ (f : GameObject → Option Bool × Bool → Id (ForInStep (Option Bool × Bool))),
        (∀ s : Option Bool × Bool, ∃ s', f tok s = ForInStep.yield (none, s')) →
        ∀ (xs : List GameObject) (seen : Bool), (∀ x ∈ xs, x = tok) →
        (forIn (m := Id) xs (none, seen) f).1 = none := by
      intro f hf xs
      induction xs with
      | nil => intro _ _; rfl
      | cons x xs ih =>
        intro seen hall
        rw [hall x List.mem_cons_self, List.forIn_cons]
        rcases hf (none, seen) with ⟨s', hs'⟩
        simp only [hs', bind]
        exact ih s' (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    simp only [hcmdEmpty, ← Array.forIn_toList, List.forIn_nil, pure, bind]
    split
    · rename_i r hr
      have hcontra : none = some r :=
        (hstep_tok _ (fun s => ⟨if tok.id == tok.id then true else s.2, by
          simp only [hfast, hstat, hnoLM, Array.isEmpty_empty, Bool.not_true, Bool.false_and,
            Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          split <;> rfl⟩) gx.battlefield.toList false hbf_all_tok).symm.trans hr
      cases hcontra
    · simp [hfast, hstat, hnoLM]
  have hnoRb : gx.isLegendaryRingBearer tok = false := by
    unfold Game.isLegendaryRingBearer
    have hbfEq : (Zone.battlefield == Zone.battlefield) = true := rfl
    simp only [GameObject.isOnBattlefield, htokZone, htokPh, hbfEq, Bool.not_false, Bool.and_self,
      Bool.true_and]
    rw [Array.any_eq_false]
    intro i hi
    simp [hgxRb gx.players[i] (Array.getElem_mem hi)]
  have hbfEq : (Zone.battlefield == Zone.battlefield) = true := rfl
  unfold Game.hasSupertype Game.supertypes
  simp [htokLki, GameObject.isOnBattlefield, htokZone, htokPh, hbfEq, hls, hnoL4, hfast, hnoRb, hnoWorld]

private theorem finishOpenBatchSync_singleton_clean (g1 : Game) (tok : GameObject)
    (printed : CardDef) (bid : BatchId) (startIdx : Nat)
    (h1Obj : g1.objects = #[tok]) (h1Eff : g1.activeEffects = #[])
    (h1Pfe : g1.pendingPfeCheck = #[]) (h1Qle : g1.queuedLinkedExile = #[])
    (h1Over : g1.over = false) (h1Sup : g1.suppressInteractiveReplay = false)
    (h1OpenObj : g1.openBatch.objects = #[])
    (h1BfIds : g1.stateIndex.battlefieldIds = #[tok.id])
    (h1FindIdx : g1.stateIndex.findObjIdx? tok.id = some 0)
    (h1Rb : ∀ pl ∈ g1.players, pl.ringBearerId = none)
    (htokZone : tok.zone = .battlefield) (htokPh : tok.status.phasedOut = false)
    (htokFd : tok.status.faceDown = false) (htokLki : tok.isLkiSnapshot = false)
    (htokPr : tok.printed = printed)
    (htokAtk : tok.status.attackingTarget = none)
    (htokBlk : tok.status.blocking = #[])
    (htokWs : tok.status.worldSupertypeSince = none)
    (hroom : printed.isRoomCard = false)
    (hnoWorld : printed.supertypes.contains .world = false)
    (hstat : printed.staticAbilities = #[])
    (hkw : printed.keywords.all isPlainNonEtbKeyword = true) :
    let gFin := g1.finishOpenBatchSync bid startIdx (suppressInteractive := false)
    gFin.objects = #[tok] ∧
    gFin.battlefield = #[tok] ∧
    gFin.activeEffects = #[] ∧
    gFin.queuedLinkedExile = #[] ∧
    gFin.name tok = printed.name := by
  intro gFin
  unfold gFin Game.finishOpenBatchSync
  let g2 : Game := { g1 with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false }
  have hg2Over : ({ g1 with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false } : Game).over = false := h1Over
  have hg2Sup : ({ g1 with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false } : Game).suppressInteractiveReplay = false := h1Sup
  dsimp only
  simp only [hg2Over, hg2Sup, Bool.false_or]
  have hstep : ∀ (evList : Array GameEvent),
      let g3 :=
        if evList.isEmpty then g2
        else g2.closeBatch (g1.withOpenBatchSnapshot g1.openBatch (eventsEnd? := some startIdx)) bid evList
      let g4 :=
        if g3.suppressInteractiveReplay then g3
        else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)
      g4.objects = #[tok] ∧ g4.battlefield = #[tok] ∧ g4.activeEffects = #[] ∧
      g4.queuedLinkedExile = #[] ∧ g4.name tok = printed.name := by
    intro evList
    let g3 :=
      if evList.isEmpty then g2
      else g2.closeBatch (g1.withOpenBatchSnapshot g1.openBatch (eventsEnd? := some startIdx)) bid evList
    have hclose :
        g3.objects = #[tok] ∧ g3.activeEffects = #[] ∧
        g3.pendingPfeCheck = #[] ∧ g3.queuedLinkedExile = #[] ∧ g3.currentBatch = none ∧
        g3.stateIndex.battlefieldIds = #[tok.id] ∧
        g3.stateIndex.findObjIdx? tok.id = some 0 := by
      dsimp only [g3]
      split
      · exact ⟨h1Obj, h1Eff, h1Pfe, h1Qle, rfl, h1BfIds, h1FindIdx⟩
      · have hpreO : (g1.withOpenBatchSnapshot g1.openBatch (eventsEnd? := some startIdx)).objects = #[] := by
          unfold Game.withOpenBatchSnapshot; exact h1OpenObj
        have hcb := closeBatch_preserves_objects_clean g2
          (g1.withOpenBatchSnapshot g1.openBatch (eventsEnd? := some startIdx)) bid evList hpreO h1Rb
          (by
            intro o ho
            have hoeq : o = tok := by simpa [g2, h1Obj] using ho
            rw [hoeq]
            exact ⟨htokAtk, htokBlk, htokWs⟩)
          (by
            intro gx o hgxObj hgxEff hgxRb ho
            have hoeq : o = tok := by simpa [g2, h1Obj] using ho
            rw [hoeq]
            exact singleToken_hasSupertype_world_false gx tok printed
              (hgxObj.trans h1Obj) (hgxEff.trans h1Eff) hgxRb
              htokZone htokPh htokFd htokLki htokPr hroom hnoWorld hstat hkw)
        exact ⟨hcb.1.trans h1Obj, hcb.2.1.trans h1Eff, hcb.2.2.1.trans h1Pfe,
          hcb.2.2.2.1.trans h1Qle, hcb.2.2.2.2.1, hcb.2.2.2.2.2.1.trans h1BfIds,
          (hcb.2.2.2.2.2.2 tok.id).trans h1FindIdx⟩
    have hfinEq : (if g3.suppressInteractiveReplay then g3 else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)) = g3 := by
      have hf : g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork) = g3 := by
        unfold Game.flushPendingPfeCheck; simp [hclose.2.2.1]
      rw [hf]; split <;> rfl
    have hbf3 : g3.battlefield = #[tok] :=
      Game.battlefield_singleton g3 tok hclose.1 htokZone htokPh
        hclose.2.2.2.2.2.1 hclose.2.2.2.2.2.2
    have hnm3 : g3.name tok = printed.name := by
      rw [singleToken_name g3 tok hclose.1 hclose.2.1 htokZone htokFd htokLki (by rw [htokPr]; exact hroom), htokPr]
    dsimp only
    rw [hfinEq]
    exact ⟨hclose.1, hbf3, hclose.2.1, hclose.2.2.2.1, hnm3⟩
  exact hstep _

private theorem createOneToken_emptyBoard_clean (gOpen : Game) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification) (printed : CardDef) (bid : BatchId)
    (hopenObj : gOpen.objects = #[]) (hopenEff : gOpen.activeEffects = #[])
    (hopenCont : gOpen.continuations = #[]) (hopenQle : gOpen.queuedLinkedExile = #[])
    (hopenPfe : gOpen.pendingPfeCheck = #[]) (hopenOrd : gOpen.replacementOrder = #[])
    (hopenSba : gOpen.sbaPaused = false) (hopenBat : gOpen.currentBatch = some (bid, none))
    (hopenSup : gOpen.openBatchSuppressInteractive = false)
    (hopenOver : gOpen.over = false) (hopenPend : gOpen.pending = .none)
    (hopenTasks : gOpen.tasks = #[]) (hlivOpen : gOpen.stillInGame ctrl = true)
    (hopenSnapObj : gOpen.openBatch.objects = #[]) (hopenSnapEff : gOpen.openBatch.effects = #[])
    (hopenIxEv : gOpen.stateIndex.indexedEventsSize = gOpen.events.size)
    (hopenIxBl : gOpen.stateIndex.hasBlitzCast = false)
    (hopenIxDa : gOpen.stateIndex.hasDashCast = false)
    (hopenIxBf : gOpen.stateIndex.battlefieldIds = #[])
    (hopenIxCnt : gOpen.stateIndex.objCount = 0)
    (hfin : finalizePredefinedTokenPrinted p mods = some printed)
    (hnoPw : printed.types.contains .planeswalker = false)
    (hnoBat : printed.types.contains .battle = false)
    (hnoAura : printed.subtypes.contains .aura = false)
    (hnoSaga : printed.subtypes.contains .saga = false)
    (hroom : printed.isRoomCard = false)
    (hstat : printed.staticAbilities = #[])
    (hkw : printed.keywords.all isPlainNonEtbKeyword = true) :
    let resOne := gOpen.createOneToken ctrl printed (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := none) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)
    ∃ tok : GameObject,
      resOne.1.objects = #[tok] ∧
      resOne.1.activeEffects = #[] ∧
      resOne.1.players = gOpen.players ∧
      resOne.1.pendingPfeCheck = #[] ∧
      resOne.1.queuedLinkedExile = #[] ∧
      resOne.1.sbaPaused = false ∧
      resOne.1.pending = .none ∧
      resOne.1.over = false ∧
      resOne.1.openBatch = gOpen.openBatch ∧
      resOne.1.tasks = #[] ∧
      resOne.1.stateIndex.battlefieldIds = #[tok.id] ∧
      resOne.1.stateIndex.findObjIdx? tok.id = some 0 ∧
      resOne.2 = tok ∧
      tok.id = ⟨gOpen.nextObjectId⟩ ∧
      tok.zone = .battlefield ∧
      tok.owner = ctrl ∧
      tok.controller = some ctrl ∧
      tok.defaultController = some ctrl ∧
      tok.printed = printed ∧
      tok.printed.isToken = true ∧
      tok.isCopy = false ∧
      tok.isLkiSnapshot = false ∧
      tok.meldCards = none ∧
      tok.status.tapped = false ∧
      tok.status.summoningSick = true ∧
      tok.status.phasedOut = false ∧
      tok.status.faceDown = false ∧
      tok.status.attackingTarget = none ∧
      tok.status.blocking = #[] ∧
      tok.status.worldSupertypeSince = none := by
  have hprep : printed.entersPrepared = false := by
    unfold CardDef.entersPrepared; simp [hstat]
  have histok : printed.isToken = true := finalizePredefinedTokenPrinted_isToken p mods printed hfin
  have hnotIS : cardFaceIsInstantOrSorcery printed = false :=
    finalizePredefinedTokenPrinted_not_instantOrSorcery p mods printed hfin
  have hof : printed.otherFace.map (fun f => { f with isToken := true }) = printed.otherFace := by
    cases hbf : printed.otherFace with
    | none => rfl
    | some bf =>
      have hbfTok := finalizePredefinedTokenPrinted_otherFace_isToken p mods printed bf hfin hbf
      cases bf; simp only at hbfTok; subst hbfTok; rfl
  have hprintedNorm :
      ({ printed with isToken := true, otherFace := printed.otherFace.map (fun f => { f with isToken := true }) } : CardDef) =
        printed := by
    rw [hof]
    cases printed; simp only at histok; subst histok; rfl
  have hprohOpen : gOpen.tokenProhibited ctrl printed = false :=
    tokenProhibited_predefined_false gOpen ctrl p mods printed hfin
  have hetb :
      gOpen.applyEtbReplacements
        (cleanEnteringTokenObj ctrl printed gOpen.nextObjectId gOpen.timestamp)
        (asOf := gOpen.timestamp) (extraCounters := #[]) (cause := none)
        (nonCastBattlefield := true) (resumeState? := none) =
      cleanEtbResult (cleanEnteringTokenObj ctrl printed gOpen.nextObjectId gOpen.timestamp) :=
    applyEtbReplacements_emptyBoard_clean gOpen ctrl printed
      hopenObj hopenEff hopenSnapObj hopenSnapEff
      hopenOrd ⟨hopenIxEv, hopenIxBl⟩ hopenIxDa
      hnotIS hroom hstat hnoPw hnoBat hnoAura hnoSaga hkw
  have hcommit := createOneTokenCommit_emptyBoard_clean gOpen ctrl printed bid
    hlivOpen hopenObj hopenEff hopenCont hopenQle hopenPfe hopenSba hopenBat hopenOver hopenPend hopenTasks
    hopenIxEv hopenIxBf hopenIxCnt histok hof hprep
  rcases hcommit with ⟨tok, nextCause?, hcObj, hcEff, hcPl, hcPfe, hcQle, hcSba, hcBat, hcPend, hcOver,
    hcOpenB, hcTasks, hcBfIds, hcFindIdx, hcRet, htokId, htokZone, htokOwn, htokCtrl, htokDefCtrl,
    htokPr, htokIsT, htokCopy, htokLki, htokMeld, htokTap, htokSick, htokPh, htokFd,
    htokAtk, htokBlk, htokWs⟩
  have hone := createOneToken_openBatch_clean gOpen ctrl printed bid _ nextCause?
    hopenSba hlivOpen hprohOpen hprintedNorm hopenBat hopenSup hopenOver hopenTasks hetb rfl hcBat
  exact ⟨tok, hone.2.1.trans hcObj, hone.2.2.1.trans hcEff, hone.2.2.2.1.trans hcPl,
    hone.2.2.2.2.1.trans hcPfe, hone.2.2.2.2.2.1.trans hcQle, hone.2.2.2.2.2.2.1.trans hcSba,
    hone.2.2.2.2.2.2.2.2.1.trans hcPend, hone.2.2.2.2.2.2.2.2.2.1.trans hcOver,
    hone.2.2.2.2.2.2.2.2.2.2.1.trans hcOpenB, hone.2.2.2.2.2.2.2.2.2.2.2.1.trans hcTasks,
    hone.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hcBfIds,
    (hone.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tok.id).trans hcFindIdx, hone.1.trans hcRet,
    htokId, htokZone, htokOwn, htokCtrl, htokDefCtrl, htokPr, htokIsT, htokCopy, htokLki,
    htokMeld, htokTap, htokSick, htokPh, htokFd, htokAtk, htokBlk, htokWs⟩

private theorem createTokenBatches_withOpen_clean (g0 gOpen : Game) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification) (printed : CardDef)
    (resOne : Game × GameObject)
    (hgOpen : gOpen = { g0 with
      currentBatch := some (⟨g0.nextBatchId⟩, none)
      openBatch := g0.captureOpenBatchSnapshot
      openBatchSuppressInteractive := false })
    (hresOne : gOpen.createOneToken ctrl printed (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := none) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false) = resOne)
    (hobj : g0.objects = #[]) (heff : g0.activeEffects = #[])
    (hcont : g0.continuations = #[]) (hqle : g0.queuedLinkedExile = #[])
    (hpfe : g0.pendingPfeCheck = #[]) (hord : g0.replacementOrder = #[])
    (hbatch : g0.currentBatch = none) (hsba : g0.sbaPaused = false)
    (hover : g0.over = false) (hpend : g0.pending = .none)
    (hsup : g0.openBatchSuppressInteractive = false)
    (hrep : g0.suppressInteractiveReplay = false)
    (htasks : g0.tasks = #[]) (hliv0 : g0.stillInGame ctrl = true)
    (hixEv : g0.stateIndex.indexedEventsSize = g0.events.size)
    (hixBl : g0.stateIndex.hasBlitzCast = false)
    (hixDa : g0.stateIndex.hasDashCast = false)
    (hixBf : g0.stateIndex.battlefieldIds = #[])
    (hixCnt : g0.stateIndex.objCount = 0)
    (hrb : ∀ pl ∈ g0.players, pl.ringBearerId = none)
    (hfin : finalizePredefinedTokenPrinted p mods = some printed)
    (hnoPw : printed.types.contains .planeswalker = false)
    (hnoBat : printed.types.contains .battle = false)
    (hnoAura : printed.subtypes.contains .aura = false)
    (hnoSaga : printed.subtypes.contains .saga = false)
    (hnoWorld : printed.supertypes.contains .world = false)
    (hroom : printed.isRoomCard = false)
    (hstat : printed.staticAbilities = #[])
    (hkw : printed.keywords.all isPlainNonEtbKeyword = true) :
    let res := g0.createTokenBatches #[predefinedProposedBatch ctrl printed 1 (cause := none)]
      (recordRecent := true) (cause := none)
    ∃ tok : GameObject,
      res.1.objects = #[tok] ∧
      res.1.battlefield = #[tok] ∧
      res.1.activeEffects = #[] ∧
      tok.id = ⟨g0.nextObjectId⟩ ∧
      tok.zone = .battlefield ∧
      tok.owner = ctrl ∧
      tok.controller = some ctrl ∧
      tok.defaultController = some ctrl ∧
      tok.printed = printed ∧
      tok.printed.isToken = true ∧
      tok.isCopy = false ∧
      tok.isLkiSnapshot = false ∧
      tok.meldCards = none ∧
      tok.status.tapped = false ∧
      tok.status.summoningSick = true ∧
      tok.status.phasedOut = false ∧
      tok.status.faceDown = false ∧
      res.1.name tok = printed.name := by
  intro res
  have hopenPl : gOpen.players = g0.players := by rw [hgOpen]
  have hopenNid : gOpen.nextObjectId = g0.nextObjectId := by rw [hgOpen]
  have hopenSnap : gOpen.openBatch = g0.captureOpenBatchSnapshot := by rw [hgOpen]
  have hone := createOneToken_emptyBoard_clean gOpen ctrl p mods printed ⟨g0.nextBatchId⟩
    (by rw [hgOpen]; exact hobj) (by rw [hgOpen]; exact heff) (by rw [hgOpen]; exact hcont)
    (by rw [hgOpen]; exact hqle) (by rw [hgOpen]; exact hpfe) (by rw [hgOpen]; exact hord)
    (by rw [hgOpen]; exact hsba) (by rw [hgOpen]) (by rw [hgOpen])
    (by rw [hgOpen]; exact hover) (by rw [hgOpen]; exact hpend) (by rw [hgOpen]; exact htasks)
    (by rw [hgOpen]; exact hliv0)
    (by rw [hopenSnap]; simp [Game.captureOpenBatchSnapshot, hobj])
    (by rw [hopenSnap]; simp [Game.captureOpenBatchSnapshot, heff])
    (by rw [hgOpen]; exact hixEv) (by rw [hgOpen]; exact hixBl) (by rw [hgOpen]; exact hixDa)
    (by rw [hgOpen]; exact hixBf) (by rw [hgOpen]; exact hixCnt)
    hfin hnoPw hnoBat hnoAura hnoSaga hroom hstat hkw
  dsimp only at hone
  rw [hresOne] at hone
  rcases hone with ⟨tok, h1Obj, h1Eff, h1PlOpen, h1Pfe, h1Qle, h1Sba, h1Pend, h1Over, h1OpenB,
    h1Tasks, h1BfIds, h1FindIdx, h1Ret, htokId, htokZone, htokOwn, htokCtrl, htokDefCtrl,
    htokPr, htokIsT, htokCopy, htokLki, htokMeld, htokTap, htokSick, htokPh, htokFd,
    htokAtk, htokBlk, htokWs⟩
  have h1Sup : resOne.1.suppressInteractiveReplay = false := by
    unfold Game.suppressInteractiveReplay; simp [h1Tasks]
  have h1OpenObj : resOne.1.openBatch.objects = #[] := by
    rw [h1OpenB, hopenSnap]; simp [Game.captureOpenBatchSnapshot, hobj]
  have hfin := finishOpenBatchSync_singleton_clean resOne.1 tok printed ⟨g0.nextBatchId⟩ g0.events.size
    h1Obj h1Eff h1Pfe h1Qle h1Over h1Sup h1OpenObj h1BfIds h1FindIdx
    (by rw [h1PlOpen, hopenPl]; exact hrb) htokZone htokPh htokFd htokLki htokPr htokAtk htokBlk htokWs
    hroom hnoWorld hstat hkw
  have hqleEmpty : (resOne.1.finishOpenBatchSync ⟨g0.nextBatchId⟩ g0.events.size false).queuedLinkedExile.isEmpty = true := by
    simp [hfin.2.2.2.1]
  have hresFst : res.1 = resOne.1.finishOpenBatchSync ⟨g0.nextBatchId⟩ g0.events.size (suppressInteractive := false) := by
    dsimp only [res]
    unfold Game.createTokenBatches
    rw [withBatchCoreReturn_none_eq g0 _ resOne.1 tok hbatch hsup hover hrep _ h1Pend h1Sup]
    · dsimp only
      simp only [hqleEmpty, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [Id.run]
      have hfor1 : ∀ {α : Type} (init : α)
          (f : (i : Nat) → i ∈ [0:(#[predefinedProposedBatch ctrl printed 1 (cause := none)] : Array ProposedTokenBatch).size] → α → Id (ForInStep α)),
          forIn' (m := Id) [0:(#[predefinedProposedBatch ctrl printed 1 (cause := none)] : Array ProposedTokenBatch).size] init f =
            match f 0 ⟨Nat.zero_le 0, by simp, by simp⟩ init with
            | ForInStep.done a => a
            | ForInStep.yield a => a := by
        intro α init f
        rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
        have hr : List.range' 0 ([0:(#[predefinedProposedBatch ctrl printed 1 (cause := none)] : Array ProposedTokenBatch).size].size) 1 = [0] := by
          simp [Std.Legacy.Range.size]
        simp only [hr, List.forIn'_cons, List.forIn'_nil, pure, bind]
        cases f 0 _ init <;> rfl
      rw [hfor1, ← hgOpen]
      have h0 : ∀ {α : Type} (x : α) (h : 0 < (#[x] : Array α).size), (#[x] : Array α)[0]'h = x :=
        fun _ _ => rfl
      have hfindC : resOne.1.findObject? tok.id = some tok := by
        have hidEq : (tok.id == tok.id) = true := by cases tok.id; exact Nat.beq_refl _
        have hfi : (#[tok] : Array GameObject).findIdx? (fun o => o.id == tok.id) = some 0 := by
          rw [Array.findIdx?_eq_some_iff_getElem]
          exact ⟨Nat.zero_lt_one, hidEq, fun j hj => by omega⟩
        have hidxC : resOne.1.findObjectIdx? tok.id = some 0 := by
          unfold Game.findObjectIdx?
          simp only [h1Obj, h1FindIdx, hfi]
          split <;> simp [hidEq]
        unfold Game.findObject?
        rw [hidxC, h1Obj]
        rfl
      have hbfEq : (Zone.battlefield == Zone.battlefield) = true := rfl
      have hbeqTriv : ((none : Option AttackTarget) == none && (#[] : CounterBag) == #[]) = true := by decide
      simp only [h0, predefinedProposedBatch, hresOne, h1Ret, htokZone, hbfEq, h1Sba, hfindC,
        hbeqTriv, pure, bind, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.true_and,
        Bool.and_true, beq_self_eq_true, Option.getD_some]
  rw [hresFst]
  exact ⟨tok, hfin.1, hfin.2.1, hfin.2.2.1, htokId.trans (congrArg ObjectId.mk hopenNid),
    htokZone, htokOwn, htokCtrl, htokDefCtrl,
    htokPr, htokIsT, htokCopy, htokLki, htokMeld, htokTap, htokSick, htokPh, htokFd, hfin.2.2.2.2⟩

private theorem createTokenBatches_singleton_emptyBoard_clean (g0 : Game) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification) (printed : CardDef)
    (hobj : g0.objects = #[]) (heff : g0.activeEffects = #[])
    (hcont : g0.continuations = #[]) (hqle : g0.queuedLinkedExile = #[])
    (hpfe : g0.pendingPfeCheck = #[]) (hord : g0.replacementOrder = #[])
    (hbatch : g0.currentBatch = none) (hsba : g0.sbaPaused = false)
    (hover : g0.over = false) (hpend : g0.pending = .none)
    (hsup : g0.openBatchSuppressInteractive = false)
    (hrep : g0.suppressInteractiveReplay = false)
    (htasks : g0.tasks = #[]) (hliv0 : g0.stillInGame ctrl = true)
    (hixEv : g0.stateIndex.indexedEventsSize = g0.events.size)
    (hixBl : g0.stateIndex.hasBlitzCast = false)
    (hixDa : g0.stateIndex.hasDashCast = false)
    (hixBf : g0.stateIndex.battlefieldIds = #[])
    (hixCnt : g0.stateIndex.objCount = 0)
    (hrb : ∀ pl ∈ g0.players, pl.ringBearerId = none)
    (hfin : finalizePredefinedTokenPrinted p mods = some printed)
    (hnoPw : printed.types.contains .planeswalker = false)
    (hnoBat : printed.types.contains .battle = false)
    (hnoAura : printed.subtypes.contains .aura = false)
    (hnoSaga : printed.subtypes.contains .saga = false)
    (hnoWorld : printed.supertypes.contains .world = false)
    (hroom : printed.isRoomCard = false)
    (hstat : printed.staticAbilities = #[])
    (hkw : printed.keywords.all isPlainNonEtbKeyword = true) :
    let res := g0.createTokenBatches #[predefinedProposedBatch ctrl printed 1 (cause := none)]
      (recordRecent := true) (cause := none)
    ∃ tok : GameObject,
      res.1.objects = #[tok] ∧
      res.1.battlefield = #[tok] ∧
      res.1.activeEffects = #[] ∧
      tok.id = ⟨g0.nextObjectId⟩ ∧
      tok.zone = .battlefield ∧
      tok.owner = ctrl ∧
      tok.controller = some ctrl ∧
      tok.defaultController = some ctrl ∧
      tok.printed = printed ∧
      tok.printed.isToken = true ∧
      tok.isCopy = false ∧
      tok.isLkiSnapshot = false ∧
      tok.meldCards = none ∧
      tok.status.tapped = false ∧
      tok.status.summoningSick = true ∧
      tok.status.phasedOut = false ∧
      tok.status.faceDown = false ∧
      res.1.name tok = printed.name :=
  createTokenBatches_withOpen_clean g0 _ ctrl p mods printed _ rfl rfl
    hobj heff hcont hqle hpfe hord hbatch hsba hover hpend hsup hrep htasks hliv0
    hixEv hixBl hixDa hixBf hixCnt hrb hfin hnoPw hnoBat hnoAura hnoSaga hnoWorld hroom hstat hkw

/-- CR 111.10 / CR 111.1–111.3 (End-to-End Runtime Token Creation Theorem):
Calling `Game.createKindTokens ctrl (.predefined p mods) 1` on any clean empty-board
game state `g` (no pre-existing objects/effects, no pending choices, living `ctrl`,
`finalizePredefinedTokenPrinted p mods = some printed`, non-prepared, non-World,
non-Planeswalker, non-Battle, non-Aura, non-Saga, non-Room, no static abilities,
non-daybound, plain keywords) creates a battlefield token `tok` such that
`g'.objects = #[tok]`, `g'.battlefield = #[tok]`, `g'.activeEffects = #[]`,
`tok.id = ⟨g.nextObjectId⟩`, `tok.zone = .battlefield`, `tok.owner = ctrl`,
`tok.controller = some ctrl`, `tok.defaultController = some ctrl`,
`tok.printed = printed`, `tok.printed.isToken = true`, and `g'.name tok = printed.name`. -/
theorem createKindTokens_predefined_emptyBoard_creates (g : Game) (ctrl : PlayerId)
    (p : PredefinedToken) (mods : Array CopyModification) (printed : CardDef)
    (hpaused : g.sbaPaused = false) (hliv : g.stillInGame ctrl = true)
    (hobj : g.objects = #[]) (heff : g.activeEffects = #[])
    (hcont : g.continuations = #[]) (hqle : g.queuedLinkedExile = #[])
    (hpfe : g.pendingPfeCheck = #[]) (hord : g.replacementOrder = #[])
    (hbatch : g.currentBatch = none) (hover : g.over = false)
    (hpend : g.pending = .none) (hsup : g.openBatchSuppressInteractive = false)
    (htasks : g.tasks = #[])
    (hixEv : g.stateIndex.indexedEventsSize = g.events.size)
    (hixBl : g.stateIndex.hasBlitzCast = false)
    (hixDa : g.stateIndex.hasDashCast = false)
    (hixBf : g.stateIndex.battlefieldIds = #[])
    (hixCnt : g.stateIndex.objCount = 0)
    (hrb : ∀ pl ∈ g.players, pl.ringBearerId = none)
    (hfin : finalizePredefinedTokenPrinted p mods = some printed)
    (hnoPw : printed.types.contains .planeswalker = false)
    (hnoBat : printed.types.contains .battle = false)
    (hnoAura : printed.subtypes.contains .aura = false)
    (hnoSaga : printed.subtypes.contains .saga = false)
    (hnoWorld : printed.supertypes.contains .world = false)
    (hroom : printed.isRoomCard = false)
    (hstat : printed.staticAbilities = #[])
    (hkw : printed.keywords.all isPlainNonEtbKeyword = true) :
    let g' := g.createKindTokens ctrl (.predefined p mods) 1
    ∃ tok : GameObject,
      g'.objects = #[tok] ∧
      g'.battlefield = #[tok] ∧
      g'.activeEffects = #[] ∧
      tok.id = ⟨g.nextObjectId⟩ ∧
      tok.zone = .battlefield ∧
      tok.owner = ctrl ∧
      tok.controller = some ctrl ∧
      tok.defaultController = some ctrl ∧
      tok.printed = printed ∧
      tok.printed.isToken = true ∧
      tok.isCopy = false ∧
      tok.isLkiSnapshot = false ∧
      tok.meldCards = none ∧
      tok.status.tapped = false ∧
      tok.status.summoningSick = true ∧
      tok.status.phasedOut = false ∧
      tok.status.faceDown = false ∧
      g'.name tok = printed.name := by
  intro g'
  dsimp only [g']
  have hrep : g.suppressInteractiveReplay = false := by
    unfold Game.suppressInteractiveReplay; simp [htasks]
  have hprep : printed.entersPrepared = false := by
    unfold CardDef.entersPrepared; simp [hstat]
  -- Step 1: `createKindTokens` -> `createToken`
  rw [createKindTokens_predefined_live g ctrl p mods printed 1 0 false false none true none {} #[] none none false
    hpaused hliv Nat.zero_lt_one hfin]
  simp only [↓reduceIte]
  let g0 := g.change (.recentTokenIds #[])
  have hg0Eq : g0 = g.pushEvent (GameEvent.engine g.turnNumber (.recentTokenIds #[])) := by
    have h1 : g0 = (g.pushEvent (GameEvent.engine g.turnNumber (.recentTokenIds #[]))).modifyTopFrame
        (applyContinuationChange · (.recentTokenIds #[])) := rfl
    rw [h1]
    have hcPush : (g.pushEvent (GameEvent.engine g.turnNumber (.recentTokenIds #[]))).continuations = #[] := hcont
    unfold Game.modifyTopFrame
    rw [hcPush]
    rfl
  have hg0Fields :
      g0.objects = #[] ∧ g0.activeEffects = #[] ∧ g0.continuations = #[] ∧
      g0.queuedLinkedExile = #[] ∧ g0.pendingPfeCheck = #[] ∧ g0.replacementOrder = #[] ∧
      g0.currentBatch = none ∧ g0.sbaPaused = false ∧ g0.over = false ∧
      g0.pending = .none ∧ g0.openBatchSuppressInteractive = false ∧
      g0.suppressInteractiveReplay = false ∧ g0.players = g.players ∧
      g0.nextObjectId = g.nextObjectId ∧ g0.timestamp = g.timestamp ∧ g0.tasks = #[] := by
    rw [hg0Eq]
    exact ⟨hobj, heff, hcont, hqle, hpfe, hord, hbatch, hpaused, hover, hpend, hsup, hrep, rfl, rfl, rfl, htasks⟩
  have hg0Ix :
      g0.stateIndex.indexedEventsSize = g0.events.size ∧
      g0.stateIndex.hasBlitzCast = false ∧
      g0.stateIndex.hasDashCast = false ∧
      g0.stateIndex.battlefieldIds = #[] ∧
      g0.stateIndex.objCount = 0 := by
    have hre := recordEvent_preserves_bf_and_find g.stateIndex
      (GameEvent.engine g.turnNumber (.recentTokenIds #[])) g.events.size
    have hro := StateIndex.recordEvent_objFields g.stateIndex
      (GameEvent.engine g.turnNumber (.recentTokenIds #[])) g.events.size
    have hrecFlags := recordEvent_engine_flags g.stateIndex g.turnNumber (.recentTokenIds #[]) g.events.size
    rw [hg0Eq]
    unfold Game.pushEvent
    dsimp only
    rw [hixEv]
    simp only [beq_self_eq_true, ↓reduceIte, Array.size_push]
    exact ⟨hrecFlags.1, hrecFlags.2.1.trans hixBl, hrecFlags.2.2.trans hixDa,
      hre.1.trans hixBf, hro.1.trans hixCnt⟩
  have hliv0 : g0.stillInGame ctrl = true := by
    unfold Game.stillInGame Game.HasPlayer Game.playerOf at hliv ⊢
    simp only [hg0Fields.2.2.2.2.2.2.2.2.2.2.2.2.1] at hliv ⊢
    exact hliv
  have hresAtk : g0.resolveEnteringAttackTarget? ctrl false none = none := rfl
  -- Step 2: `createToken` -> `createTokenBatches #[b]`
  have hrep0 : g0.replaceTokenBatchesChoice
      #[predefinedProposedBatch ctrl printed 1 (cause := none)] (applyFoodBonus := true) =
      (#[predefinedProposedBatch ctrl printed 1 (cause := none)], #[], none) :=
    replaceTokenBatchesChoice_empty_board g0 _ hg0Fields.1 hg0Fields.2.1 Nat.zero_lt_one
  have hgCreEq :
      (g0.createToken ctrl printed false false
        (g0.resolveEnteringAttackTarget? ctrl false none).isSome
        (g0.resolveEnteringAttackTarget? ctrl false none) true #[] true).fst =
      (g0.createTokenBatches #[predefinedProposedBatch ctrl printed 1 (cause := none)]
        (recordRecent := true) (cause := none)).fst := by
    simp only [hresAtk, Option.isSome_none]
    rw [createToken_predefined_replacement_applied g0 ctrl p mods printed 1 none
      #[predefinedProposedBatch ctrl printed 1 (cause := none)] #[]
      Nat.zero_lt_one hg0Fields.2.2.2.2.2.2.2.1 hliv0 hfin hrep0]
    have hcons : g0.consumeReplacementOrder #[] = g0 := by
      unfold Game.consumeReplacementOrder; simp
    have hrecRep : g0.recordTokenReplacementUses ctrl #[] none = g0 := by
      unfold Game.recordTokenReplacementUses; rfl
    have hexp : expandTokenBatches #[predefinedProposedBatch ctrl printed 1 (cause := none)] =
        #[predefinedProposedBatch ctrl printed 1 (cause := none)] :=
      expandTokenBatches_singleton_one_predef _ rfl
    rw [hcons, hrecRep, hexp]
  have hbatRes := createTokenBatches_singleton_emptyBoard_clean g0 ctrl p mods printed
    hg0Fields.1 hg0Fields.2.1 hg0Fields.2.2.1 hg0Fields.2.2.2.1 hg0Fields.2.2.2.2.1
    hg0Fields.2.2.2.2.2.1 hg0Fields.2.2.2.2.2.2.1 hg0Fields.2.2.2.2.2.2.2.1
    hg0Fields.2.2.2.2.2.2.2.2.1 hg0Fields.2.2.2.2.2.2.2.2.2.1
    hg0Fields.2.2.2.2.2.2.2.2.2.2.1 hg0Fields.2.2.2.2.2.2.2.2.2.2.2.1
    hg0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hliv0
    hg0Ix.1 hg0Ix.2.1 hg0Ix.2.2.1 hg0Ix.2.2.2.1 hg0Ix.2.2.2.2
    (by rw [hg0Fields.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hrb)
    hfin hnoPw hnoBat hnoAura hnoSaga hnoWorld hroom hstat hkw
  dsimp only at hbatRes
  rw [← hgCreEq] at hbatRes
  rcases hbatRes with ⟨tok, h1, h2, h3, hid, hrest⟩
  exact ⟨tok, h1, h2, h3, hid.trans (congrArg ObjectId.mk hg0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1), hrest⟩

/-- End-to-end runtime theorem covering EVERY non-Role CR 111.10a–x predefined
token (`Treasure`, `Food`, `Gold`, `Walker`, `Shard`, `Clue`, `Blood`, `Powerstone`,
`Incubator`, `Map`, `Junk`, `Lander`, `Mutagen`, `Vibranium`, `Heartwood`):
calling `cr111_10EmptyGame.createKindTokens ⟨0⟩ (.predefined p #[]) 1` directly
creates a battlefield token with exact printed characteristics `predefinedTokenPrinted p`,
evaluated Layer 1–3 name `p.name`, `isToken = true`, owner/controller `⟨0⟩`, and
untapped summoning-sick status. -/
theorem concrete_cr111_10_all_nonRole_createKindTokens_witness (p : PredefinedToken)
    (hnr : p.isRole = false) :
    let g' := cr111_10EmptyGame.createKindTokens ⟨0⟩ (.predefined p #[]) 1
    ∃ tok : GameObject,
      g'.battlefield = #[tok] ∧
      g'.name tok = p.name ∧
      tok.owner = ⟨0⟩ ∧
      tok.controller = some ⟨0⟩ ∧
      tok.printed = predefinedTokenPrinted p ∧
      tok.printed.isToken = true := by
  intro g'
  have hroom : (predefinedTokenPrinted p).isRoomCard = false := by
    cases p <;> simp [predefinedTokenPrinted, treasureToken, goldToken, walkerToken, creatureToken,
      foodToken, clueToken, bloodToken, powerstoneToken, vibraniumToken, heartwoodToken, shardToken,
      CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
  have hstat : (predefinedTokenPrinted p).staticAbilities = #[] := by
    cases p <;> (first
      | (simp [PredefinedToken.isRole] at hnr; done)
      | simp [predefinedTokenPrinted, treasureToken, goldToken, walkerToken, creatureToken,
          foodToken, clueToken, bloodToken, powerstoneToken, vibraniumToken, heartwoodToken, shardToken])
  have hnoPw : (predefinedTokenPrinted p).types.contains .planeswalker = false := by
    cases p <;> simp [predefinedTokenPrinted, treasureToken, goldToken, walkerToken, creatureToken,
      foodToken, clueToken, bloodToken, powerstoneToken, vibraniumToken, heartwoodToken, shardToken,
      Array.contains] <;> decide
  have hnoBat : (predefinedTokenPrinted p).types.contains .battle = false := by
    cases p <;> simp [predefinedTokenPrinted, treasureToken, goldToken, walkerToken, creatureToken,
      foodToken, clueToken, bloodToken, powerstoneToken, vibraniumToken, heartwoodToken, shardToken,
      Array.contains] <;> decide
  have hnoWorld : (predefinedTokenPrinted p).supertypes.contains .world = false := by
    rw [predefinedTokenPrinted_supertypes_empty]; simp
  have hkw : (predefinedTokenPrinted p).keywords.all isPlainNonEtbKeyword = true := by
    cases p <;> (first
      | (simp [PredefinedToken.isRole] at hnr; done)
      | simp [predefinedTokenPrinted, treasureToken, goldToken, walkerToken, creatureToken,
          foodToken, clueToken, bloodToken, powerstoneToken, vibraniumToken, heartwoodToken, shardToken,
          isPlainNonEtbKeyword, Keyword.indestructible])
  have hcr := createKindTokens_predefined_emptyBoard_creates cr111_10EmptyGame ⟨0⟩ p #[]
    (predefinedTokenPrinted p)
    rfl (by simp [cr111_10EmptyGame, Game.stillInGame, Game.HasPlayer, Game.playerOf])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (by simp [cr111_10EmptyGame])
    (finalizePredefinedTokenPrinted_empty p) hnoPw hnoBat
    (predefinedTokenPrinted_not_aura_of_not_role p hnr)
    (predefinedTokenPrinted_not_saga p) hnoWorld hroom hstat hkw
  rcases hcr with ⟨tok, _, hbf, _, _, _, hown, hctrl, _, hpr, histok, _, _, _, _, _, _, _, hnm⟩
  have hprName : (predefinedTokenPrinted p).name = p.name := by
    cases p <;> (first | (simp [PredefinedToken.isRole] at hnr; done) | rfl)
  rw [hprName] at hnm
  exact ⟨tok, hbf, hnm, hown, hctrl, hpr, histok⟩

/-- Concrete end-to-end witness (CR 111.10d): calling `Game.createKindTokens`
directly for a Walker token creates a battlefield token with evaluated name
`"Walker"`, evaluated color black, evaluated MV 0, and printed 2/2 Zombie
creature token characteristics. -/
theorem concrete_cr111_10d_walker_createKindTokens_witness :
    let g' := cr111_10EmptyGame.createKindTokens ⟨0⟩ (.predefined .walker #[]) 1
    ∃ o ∈ g'.battlefield,
      g'.name o = "Walker" ∧
      o.owner = ⟨0⟩ ∧
      o.controller = some ⟨0⟩ ∧
      o.printed.isToken = true ∧
      g'.colors o = ColorSet.singleton .black ∧
      o.printed.types = #[.creature] ∧
      o.printed.subtypes = #[.zombie] ∧
      o.printed.power = some (.fixed 2) ∧
      o.printed.toughness = some (.fixed 2) ∧
      g'.objectManaValue o = 0 := by
  intro g'
  have hsplit : walkerToken.splitFace = none := by simp [CardDef.splitFace, walkerToken, creatureToken]
  have hroom : walkerToken.isRoomCard = false := by simp [CardDef.isRoomCard, CardDef.isSplitCard, hsplit]
  have hcr := createKindTokens_predefined_emptyBoard_creates cr111_10EmptyGame ⟨0⟩ .walker #[] walkerToken
    rfl (by simp [cr111_10EmptyGame, Game.stillInGame, Game.HasPlayer, Game.playerOf])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (by simp [cr111_10EmptyGame])
    rfl (by simp [walkerToken, creatureToken]; decide)
    (by simp [walkerToken, creatureToken]; decide)
    (predefinedTokenPrinted_not_aura_of_not_role .walker rfl)
    (predefinedTokenPrinted_not_saga .walker)
    (by simp [walkerToken, creatureToken]) hroom rfl
    (by simp [walkerToken, creatureToken])
  rcases hcr with ⟨tok, hobj, hbf, heff, _, hzone, hown, hctrl, _, hpr, histok, hcopy, hlki,
    hmeld, _, _, _, hfd, hnm⟩
  have hbc : g'.baseCard tok = walkerToken := by
    rw [singleToken_baseCard g' tok heff hzone hfd hlki (by rw [hpr]; exact hroom), hpr]
  have hcol : g'.colors tok = ColorSet.singleton .black := by
    have hc := Game.colors_colorIndicator_allZones_noL5 g' tok (ColorSet.singleton .black)
      hlki (by unfold Game.isFaceDownMasked; simp [hfd])
      (by unfold Game.isFaceDownExiled; rw [hzone, hfd]; rfl)
      (by rw [hbc]; rfl) (by rw [hbc]; rfl) (by rw [hbc]; exact hsplit)
      (by rw [hbc]; exact hasDevoid_empty) (by rw [hbc]; simp [walkerToken, creatureToken])
      (by rw [hbc]; rfl)
      (by unfold Game.layerSummary; rw [heff]; rfl)
      (singleToken_bf_noStat g' tok hobj heff hfd (by rw [hpr]; exact hroom) (by rw [hpr]; rfl))
      (singleToken_cmd_noStat g' tok hobj hzone)
    rw [hc, hbc]; rfl
  have hmv : g'.objectManaValue tok = 0 :=
    singleToken_objectManaValue g' tok heff hzone hfd hlki hcopy hmeld
      (by rw [hpr]; exact hroom) (by rw [hpr]; exact hsplit) (by rw [hpr]; rfl) (by rw [hpr]; rfl)
  refine ⟨tok, by rw [hbf]; exact Array.mem_singleton_self tok, hnm, hown, hctrl, histok,
    hcol, by rw [hpr]; rfl, by rw [hpr]; rfl, by rw [hpr]; rfl, by rw [hpr]; rfl, hmv⟩

/-- Concrete end-to-end witness (CR 111.10x): calling `Game.createKindTokens`
directly for a Heartwood token creates a battlefield token with evaluated name
`"Heartwood"`, evaluated red and green colors, evaluated MV 0, and printed
Heartwood artifact token characteristics (including its mana ability). -/
theorem concrete_cr111_10x_heartwood_createKindTokens_witness :
    let g' := cr111_10EmptyGame.createKindTokens ⟨0⟩ (.predefined .heartwood #[]) 1
    ∃ o ∈ g'.battlefield,
      g'.name o = "Heartwood" ∧
      o.owner = ⟨0⟩ ∧
      o.controller = some ⟨0⟩ ∧
      o.printed.isToken = true ∧
      g'.colors o = ((ColorSet.singleton .red).insert .green) ∧
      o.printed.types = #[.artifact] ∧
      o.printed.subtypes = #[.heartwood] ∧
      o.printed.activatedAbilities.size = 1 ∧
      g'.objectManaValue o = 0 := by
  intro g'
  have hsplit : heartwoodToken.splitFace = none := by simp [CardDef.splitFace, heartwoodToken]
  have hroom : heartwoodToken.isRoomCard = false := by simp [CardDef.isRoomCard, CardDef.isSplitCard, hsplit]
  have hcr := createKindTokens_predefined_emptyBoard_creates cr111_10EmptyGame ⟨0⟩ .heartwood #[] heartwoodToken
    rfl (by simp [cr111_10EmptyGame, Game.stillInGame, Game.HasPlayer, Game.playerOf])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (by simp [cr111_10EmptyGame])
    rfl (by simp [heartwoodToken]; decide)
    (by simp [heartwoodToken]; decide)
    (predefinedTokenPrinted_not_aura_of_not_role .heartwood rfl)
    (predefinedTokenPrinted_not_saga .heartwood)
    (by simp [heartwoodToken]) hroom rfl
    (by simp [heartwoodToken])
  rcases hcr with ⟨tok, hobj, hbf, heff, _, hzone, hown, hctrl, _, hpr, histok, hcopy, hlki,
    hmeld, _, _, _, hfd, hnm⟩
  have hbc : g'.baseCard tok = heartwoodToken := by
    rw [singleToken_baseCard g' tok heff hzone hfd hlki (by rw [hpr]; exact hroom), hpr]
  have hcol : g'.colors tok = ((ColorSet.singleton .red).insert .green) := by
    have hc := Game.colors_colorIndicator_allZones_noL5 g' tok ((ColorSet.singleton .red).insert .green)
      hlki (by unfold Game.isFaceDownMasked; simp [hfd])
      (by unfold Game.isFaceDownExiled; rw [hzone, hfd]; rfl)
      (by rw [hbc]; rfl) (by rw [hbc]; rfl) (by rw [hbc]; exact hsplit)
      (by rw [hbc]; exact hasDevoid_empty) (by rw [hbc]; simp [heartwoodToken])
      (by rw [hbc]; rfl)
      (by unfold Game.layerSummary; rw [heff]; rfl)
      (singleToken_bf_noStat g' tok hobj heff hfd (by rw [hpr]; exact hroom) (by rw [hpr]; rfl))
      (singleToken_cmd_noStat g' tok hobj hzone)
    rw [hc, hbc]; rfl
  have hmv : g'.objectManaValue tok = 0 :=
    singleToken_objectManaValue g' tok heff hzone hfd hlki hcopy hmeld
      (by rw [hpr]; exact hroom) (by rw [hpr]; exact hsplit) (by rw [hpr]; rfl) (by rw [hpr]; rfl)
  refine ⟨tok, by rw [hbf]; exact Array.mem_singleton_self tok, hnm, hown, hctrl, histok,
    hcol, by rw [hpr]; rfl, by rw [hpr]; rfl, by rw [hpr]; rfl, hmv⟩

/-- Concrete end-to-end witness (CR 111.10 sentence 3 + CR 111.10a): calling
`Game.createKindTokens` directly for a Treasure token modified into a 1/1 red
creature in addition to its other types creates a battlefield token with
evaluated name `"Treasure"`, evaluated red color, and printed 1/1 Artifact
Creature — Treasure characteristics retaining Treasure's mana ability. -/
theorem concrete_cr111_10_modified_treasure_createKindTokens_witness :
    let mods : Array CopyModification :=
      #[.setBasePT 1 1, .setColors (ColorSet.singleton .red), .addTypes #[.creature]]
    let g' := cr111_10EmptyGame.createKindTokens ⟨0⟩ (.predefined .treasure mods) 1
    ∃ o ∈ g'.battlefield,
      g'.name o = "Treasure" ∧
      o.owner = ⟨0⟩ ∧
      o.controller = some ⟨0⟩ ∧
      o.printed.isToken = true ∧
      g'.colors o = ColorSet.singleton .red ∧
      o.printed.types = #[.artifact, .creature] ∧
      o.printed.subtypes = #[.treasure] ∧
      o.printed.power = some (.fixed 1) ∧
      o.printed.toughness = some (.fixed 1) ∧
      o.printed.activatedAbilities = #[ActivatedAbility.manaTapSacrificeAnyColor] := by
  intro mods g'
  let c : CardDef := {
    treasureToken with
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    colorIndicator := none
    copyColors? := some (ColorSet.singleton .red)
    types := #[.artifact, .creature]
    isToken := true
  }
  have hc : finalizePredefinedTokenPrinted .treasure mods = some c := by
    unfold finalizePredefinedTokenPrinted
    have hne : mods.isEmpty = false := rfl
    have hnc : (#[CardType.artifact]).contains .creature = false := by simp [Array.contains]; rfl
    have hkw : (#[] : Array KeywordAbility).filter (fun k => k != Keyword.devoid) = #[] := rfl
    have hnot : cardFaceIsInstantOrSorcery c = false := by
      unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
      simp [c, treasureToken, CardType.isInstantOrSorcery]
    simp only [mods, hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, predefinedTokenPrinted, treasureToken,
      CardDef.powerValue, CardDef.toughnessValue, applyCopyModification, hkw, hnc]
    change (if cardFaceIsInstantOrSorcery c = true then none else some c) = some c
    simp [hnot]
  have hsplit : c.splitFace = none := by simp [CardDef.splitFace, c, treasureToken]
  have hroom : c.isRoomCard = false := by simp [CardDef.isRoomCard, CardDef.isSplitCard, hsplit]
  have hcr := createKindTokens_predefined_emptyBoard_creates cr111_10EmptyGame ⟨0⟩ .treasure mods c
    rfl (by simp [cr111_10EmptyGame, Game.stillInGame, Game.HasPlayer, Game.playerOf])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (by simp [cr111_10EmptyGame])
    hc (by simp [c]; decide) (by simp [c]; decide)
    (predefinedTokenPrinted_not_aura_of_not_role .treasure rfl)
    (predefinedTokenPrinted_not_saga .treasure)
    (by simp [c, treasureToken]) hroom rfl
    (by simp [c, treasureToken])
  rcases hcr with ⟨tok, hobj, hbf, heff, _, hzone, hown, hctrl, _, hpr, histok, _, hlki,
    _, _, _, _, hfd, hnm⟩
  have hbc : g'.baseCard tok = applyCopyModification c (.setColors (ColorSet.singleton .red)) := by
    rw [singleToken_baseCard g' tok heff hzone hfd hlki (by rw [hpr]; exact hroom), hpr]
    simp [c, treasureToken, applyCopyModification]
  have hcol : g'.colors tok = ColorSet.singleton .red :=
    Game.colors_setColors_copy_noL5 g' tok c (ColorSet.singleton .red)
      hlki (by unfold Game.isFaceDownMasked; simp [hfd])
      (by unfold Game.isFaceDownExiled; rw [hzone, hfd]; rfl)
      hbc (by unfold Game.layerSummary; rw [heff]; rfl)
      (singleToken_bf_noStat g' tok hobj heff hfd (by rw [hpr]; exact hroom) (by rw [hpr]; rfl))
      (singleToken_cmd_noStat g' tok hobj hzone)
  refine ⟨tok, by rw [hbf]; exact Array.mem_singleton_self tok, hnm, hown, hctrl, histok,
    hcol, hpr ▸ rfl, hpr ▸ rfl, hpr ▸ rfl, hpr ▸ rfl, hpr ▸ rfl⟩

/-- Concrete end-to-end witness (CR 111.10 sentence 3 + CR 111.10d): calling
`Game.createKindTokens` directly for a legendary colorless 3/3 Walker named
`"Rick"` with menace creates a battlefield token with evaluated name `"Rick"`,
evaluated colorless color set, and printed legendary 3/3 Zombie creature token
characteristics with menace. -/
theorem concrete_cr111_10_modified_walker_createKindTokens_witness :
    let mods : Array CopyModification :=
      #[.addSupertypes #[.legendary], .setBasePT 3 3, .setColors ColorSet.empty,
        .setName "Rick", .addKeywords #[Keyword.menace]]
    let g' := cr111_10EmptyGame.createKindTokens ⟨0⟩ (.predefined .walker mods) 1
    ∃ o ∈ g'.battlefield,
      g'.name o = "Rick" ∧
      o.owner = ⟨0⟩ ∧
      o.controller = some ⟨0⟩ ∧
      o.printed.isToken = true ∧
      o.printed.supertypes = #[.legendary] ∧
      g'.colors o = ColorSet.empty ∧
      o.printed.types = #[.creature] ∧
      o.printed.subtypes = #[.zombie] ∧
      o.printed.power = some (.fixed 3) ∧
      o.printed.toughness = some (.fixed 3) ∧
      o.printed.keywords = #[Keyword.menace] := by
  intro mods g'
  let c : CardDef := {
    walkerToken with
    name := "Rick"
    supertypes := #[.legendary]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    colorIndicator := none
    copyColors? := some ColorSet.empty
    keywords := #[Keyword.menace]
    isToken := true
  }
  have hc : finalizePredefinedTokenPrinted .walker mods = some c := by
    unfold finalizePredefinedTokenPrinted
    have hne : mods.isEmpty = false := rfl
    have hkw1 : (#[] : Array KeywordAbility).filter (fun k => k != Keyword.devoid) = #[] := rfl
    have hkw2 : KeywordAbility.merge #[] #[Keyword.menace] = #[Keyword.menace] := by
      simp [KeywordAbility.merge, KeywordAbility.add]
    have hnot : cardFaceIsInstantOrSorcery c = false := by
      unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
      simp [c, walkerToken, creatureToken, CardType.isInstantOrSorcery]
    simp only [mods, hne, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, predefinedTokenPrinted, walkerToken, creatureToken,
      CardDef.powerValue, CardDef.toughnessValue, applyCopyModification, Array.contains,
      Array.any_empty, hkw1, hkw2]
    change (if cardFaceIsInstantOrSorcery c = true then none else some c) = some c
    simp [hnot]
  have hsplit : c.splitFace = none := by simp [CardDef.splitFace, c, walkerToken, creatureToken]
  have hroom : c.isRoomCard = false := by simp [CardDef.isRoomCard, CardDef.isSplitCard, hsplit]
  have hnoWorld : c.supertypes.contains .world = false := by
    simp [c, Array.contains]; decide
  have hcr := createKindTokens_predefined_emptyBoard_creates cr111_10EmptyGame ⟨0⟩ .walker mods c
    rfl (by simp [cr111_10EmptyGame, Game.stillInGame, Game.HasPlayer, Game.playerOf])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (by simp [cr111_10EmptyGame])
    hc (by simp [c, walkerToken, creatureToken]; decide)
    (by simp [c, walkerToken, creatureToken]; decide)
    (predefinedTokenPrinted_not_aura_of_not_role .walker rfl)
    (predefinedTokenPrinted_not_saga .walker)
    hnoWorld hroom rfl
    (by simp [c, isPlainNonEtbKeyword, Keyword.menace])
  rcases hcr with ⟨tok, hobj, hbf, heff, _, hzone, hown, hctrl, _, hpr, histok, _, hlki,
    _, _, _, _, hfd, hnm⟩
  have hbc : g'.baseCard tok = applyCopyModification c (.setColors ColorSet.empty) := by
    rw [singleToken_baseCard g' tok heff hzone hfd hlki (by rw [hpr]; exact hroom), hpr]
    have hne : (Keyword.menace != Keyword.devoid) = true := rfl
    simp [c, walkerToken, creatureToken, applyCopyModification, hne]
  have hcol : g'.colors tok = ColorSet.empty :=
    Game.colors_setColors_copy_noL5 g' tok c ColorSet.empty
      hlki (by unfold Game.isFaceDownMasked; simp [hfd])
      (by unfold Game.isFaceDownExiled; rw [hzone, hfd]; rfl)
      hbc (by unfold Game.layerSummary; rw [heff]; rfl)
      (singleToken_bf_noStat g' tok hobj heff hfd (by rw [hpr]; exact hroom) (by rw [hpr]; rfl))
      (singleToken_cmd_noStat g' tok hobj hzone)
  refine ⟨tok, by rw [hbf]; exact Array.mem_singleton_self tok, hnm, hown, hctrl, histok,
    hpr ▸ rfl, hcol, hpr ▸ rfl, hpr ▸ rfl, hpr ▸ rfl, hpr ▸ rfl, hpr ▸ rfl⟩

/-- Concrete end-to-end witness (CR 111.5 / 111.10 / 304.4): calling
`Game.createKindTokens` with a predefined token modified to have type `instant`
creates zero objects on the battlefield. -/
theorem concrete_cr111_10_prohibited_instant_mod_witness :
    (cr111_10EmptyGame.createKindTokens ⟨0⟩ (.predefined .walker #[.setTypes #[.instant]]) 2).objects = #[] := by
  have hsz := createKindTokens_predefined_prohibited_objects_size cr111_10EmptyGame ⟨0⟩ .walker
    #[.setTypes #[.instant]] 2 rfl
    (by simp [cr111_10EmptyGame, Game.stillInGame, Game.HasPlayer, Game.playerOf])
    (by decide)
    (finalizePredefinedTokenPrinted_setTypes_instant_none .walker)
  exact Array.eq_empty_of_size_eq_zero hsz

end Game

end Mtg.Engine
