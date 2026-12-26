import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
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

1. **Enumeration, Distinctness & Oracle Parsing / Naming Contracts**:
   - `PredefinedToken.cr111_10All_size`,
     `PredefinedToken.cr111_10All_nodup`,
     `PredefinedToken.mem_cr111_10All_iff`,
     `PredefinedToken.ofOracle?_name`,
     `PredefinedToken.ofOracle?_name_lower`,
     `PredefinedToken.name_injective`,
     `PredefinedToken.ofOracle?_unknown_none`,
     `Parser.parsePredefinedTokenWord?_name`,
     `Parser.parsePredefinedTokenWord?_walker`,
     `Parser.parsePredefinedTokenWord?_unknown_none`.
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
     `Game.finalizePredefinedTokenPrinted_incubator_preserves_backFace`.
5. **CR 612 Layer-3 `HasTextChange`, `AstFold`, & `AstTransform` Contracts**:
   - `TokenSpec.applyTextChanges_predefined_empty`,
     `AstTransform.mapTokenSpec_predefined`,
     `AstTransform.mapTokenSpec_predefined_empty`,
     `AstFold.foldTokenSpec_predefined_empty`,
     `ColorSet.applyTextChanges_replaceColorWord_red_blue`,
     `TextChange.applySubtype_replaceCreatureType_goblin_elf`.
6. **Runtime `createKindTokens` Guards & Concrete Battlefield / Layer 1–7 Witnesses**:
   - `Game.createKindTokens_predefined_prohibited_objects_size`,
     `Game.createKindTokens_predefined_zero_objects_size`,
     `Game.createKindTokens_predefined_departed_objects_size`,
     `Game.concrete_cr111_10d_walker_battlefield_witness`,
     `Game.concrete_cr111_10_modified_treasure_battlefield_witness`,
     `Game.concrete_cr111_10_modified_walker_battlefield_witness`,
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

/-! ### 6. Runtime `createKindTokens` Guards & Concrete Battlefield / Layer 1–7 Witnesses -/

namespace Game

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

private def mkBfTokenGame (printed : CardDef) : Game × GameObject :=
  let tok : GameObject := {
    id := ⟨10⟩
    printed := printed
    owner := ⟨0⟩
    controller := some ⟨0⟩
    defaultController := some ⟨0⟩
    zone := .battlefield
    status := { summoningSick := true }
    timestamp := 1
  }
  let g := { cr111_10EmptyGame with
    objects := #[tok]
    nextObjectId := 11
    timestamp := 1 }
  (g, tok)

private theorem mkBfTokenGame_baseCard (printed : CardDef)
    (hroom : printed.isRoomCard = false) :
    (mkBfTokenGame printed).1.baseCard (mkBfTokenGame printed).2 = printed := by
  simp [mkBfTokenGame, cr111_10EmptyGame, Game.baseCard, Game.copiableValues,
    Game.unmaskedCopiableValues, Game.layerSummary,
    Game.isFaceDownMasked, Game.isFaceDownExiled, hroom]

private theorem mkBfTokenGame_name (printed : CardDef)
    (hroom : printed.isRoomCard = false) :
    (mkBfTokenGame printed).1.name (mkBfTokenGame printed).2 = printed.name := by
  unfold Game.name
  change (match (none : Option String) with
    | some nm => nm
    | none =>
      if (mkBfTokenGame printed).2.isLkiSnapshot && (mkBfTokenGame printed).2.zone == .battlefield &&
          !(mkBfTokenGame printed).2.status.faceDown && (mkBfTokenGame printed).2.printed.isSplitCard then
        ((mkBfTokenGame printed).2.printed.roomActiveCardDef
          (mkBfTokenGame printed).2.status.leftDoorUnlocked
          (mkBfTokenGame printed).2.status.rightDoorUnlocked).name
      else ((mkBfTokenGame printed).1.baseCard (mkBfTokenGame printed).2).name) = printed.name
  simp only [mkBfTokenGame_baseCard printed hroom]
  rfl

private theorem mkBfTokenGame_bf_noStat (printed : CardDef)
    (hroom : printed.isRoomCard = false) (hstat : printed.staticAbilities = #[]) :
    ∀ src ∈ (mkBfTokenGame printed).1.battlefield,
      src.status.faceDown = true ∨
        ((mkBfTokenGame printed).1.fastBaseCard
          (mkBfTokenGame printed).1.layerSummary.hasCopy src).staticAbilities = #[] := by
  intro src hsrc
  have hmem : src ∈ (mkBfTokenGame printed).1.objects := by
    unfold Game.battlefield at hsrc
    exact Array.mem_of_mem_filter hsrc
  have heq : src = (mkBfTokenGame printed).2 := by
    simpa [mkBfTokenGame] using hmem
  subst heq
  right
  have hnoCopy : (mkBfTokenGame printed).1.layerSummary.hasCopy = false := rfl
  rw [hnoCopy]
  unfold Game.fastBaseCard
  simp [mkBfTokenGame, hroom, hstat]

private theorem mkBfTokenGame_cmd_noStat (printed : CardDef) :
    ∀ src ∈ (mkBfTokenGame printed).1.zoneObjects .command,
      src.printed.staticAbilities = #[] := by
  intro src hsrc
  unfold Game.zoneObjects at hsrc
  simp [mkBfTokenGame, cr111_10EmptyGame] at hsrc
  rcases hsrc with ⟨rfl, hkind⟩
  cases hkind

private theorem mkBfTokenGame_objectManaValue (printed : CardDef)
    (hroom : printed.isRoomCard = false)
    (hsplit : printed.splitFace = none) (hmc : printed.manaCost = ManaCost.empty)
    (hother : printed.otherFace = none) :
    (mkBfTokenGame printed).1.objectManaValue (mkBfTokenGame printed).2 = 0 := by
  have hne : (Zone.battlefield != Zone.stack) = true := rfl
  unfold Game.objectManaValue Game.nonStackManaValue
  simp [mkBfTokenGame, cr111_10EmptyGame, Game.isFaceDownMasked, Game.isFaceDownExiled,
    Game.isCopyObject, Game.copiableValues, Game.unmaskedCopiableValues, Game.layerSummary,
    hne, hroom, hsplit, hmc, hother, ManaCost.manaValue, ManaCost.empty]

/-- Concrete end-to-end witness (CR 111.10d): a battlefield Walker token
materialized from `finalizePredefinedTokenPrinted .walker #[]` evaluates across
Layers 1–5 as a 2/2 black Zombie creature token named `"Walker"` with MV 0. -/
theorem concrete_cr111_10d_walker_battlefield_witness :
    ∃ printed, finalizePredefinedTokenPrinted .walker #[] = some printed ∧
      let (g, o) := mkBfTokenGame printed
      g.name o = "Walker" ∧
      o.printed.isToken = true ∧
      g.colors o = ColorSet.singleton .black ∧
      printed.types = #[.creature] ∧
      printed.subtypes = #[.zombie] ∧
      printed.power = some (.fixed 2) ∧
      printed.toughness = some (.fixed 2) ∧
      g.objectManaValue o = 0 := by
  have hsplit : walkerToken.splitFace = none := by simp [CardDef.splitFace, walkerToken, creatureToken]
  have hroom : walkerToken.isRoomCard = false := by simp [CardDef.isRoomCard, CardDef.isSplitCard, hsplit]
  have hbc : (mkBfTokenGame walkerToken).1.baseCard (mkBfTokenGame walkerToken).2 = walkerToken :=
    mkBfTokenGame_baseCard walkerToken hroom
  refine ⟨walkerToken, rfl, ?_, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · exact mkBfTokenGame_name walkerToken hroom
  · change (mkBfTokenGame walkerToken).1.colors (mkBfTokenGame walkerToken).2 = ColorSet.singleton .black
    have hcol := Game.colors_colorIndicator_allZones_noL5
      (mkBfTokenGame walkerToken).1 (mkBfTokenGame walkerToken).2 (ColorSet.singleton .black)
      rfl rfl rfl (by rw [hbc]; rfl) (by rw [hbc]; rfl) (by rw [hbc]; exact hsplit)
      (by rw [hbc]; exact hasDevoid_empty) (by rw [hbc]; simp [walkerToken, creatureToken])
      (by rw [hbc]; rfl) rfl
      (mkBfTokenGame_bf_noStat walkerToken hroom rfl)
      (mkBfTokenGame_cmd_noStat walkerToken)
    rw [hcol, hbc]
    rfl
  · exact mkBfTokenGame_objectManaValue walkerToken hroom hsplit rfl rfl

/-- Concrete end-to-end witness (CR 111.10 sentence 3 + CR 111.10a): a Treasure
token modified into a 1/1 red creature in addition to its other types evaluates
across Layers 1–5 as a 1/1 red Artifact Creature — Treasure retaining Treasure's
mana ability. -/
theorem concrete_cr111_10_modified_treasure_battlefield_witness :
    let mods : Array CopyModification :=
      #[.setBasePT 1 1, .setColors (ColorSet.singleton .red), .addTypes #[.creature]]
    ∃ printed, finalizePredefinedTokenPrinted .treasure mods = some printed ∧
      let (g, o) := mkBfTokenGame printed
      g.name o = "Treasure" ∧
      o.printed.isToken = true ∧
      g.colors o = ColorSet.singleton .red ∧
      printed.types = #[.artifact, .creature] ∧
      printed.subtypes = #[.treasure] ∧
      printed.power = some (.fixed 1) ∧
      printed.toughness = some (.fixed 1) ∧
      printed.activatedAbilities = #[ActivatedAbility.manaTapSacrificeAnyColor] := by
  intro mods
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
  have hbc : (mkBfTokenGame c).1.baseCard (mkBfTokenGame c).2 =
      applyCopyModification c (.setColors (ColorSet.singleton .red)) := by
    rw [mkBfTokenGame_baseCard c hroom]
    simp [c, treasureToken, applyCopyModification]
  refine ⟨c, hc, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact mkBfTokenGame_name c hroom
  · change (mkBfTokenGame c).1.colors (mkBfTokenGame c).2 = ColorSet.singleton .red
    exact Game.colors_setColors_copy_noL5
      (mkBfTokenGame c).1 (mkBfTokenGame c).2 c (ColorSet.singleton .red)
      rfl rfl rfl hbc rfl
      (mkBfTokenGame_bf_noStat c hroom rfl)
      (mkBfTokenGame_cmd_noStat c)

/-- Concrete end-to-end witness (CR 111.10 sentence 3 + CR 111.10d): a legendary
colorless 3/3 Walker token with menace evaluates cleanly across Layers 1–5 with
every modification applied while retaining `"Walker"` and `Zombie`. -/
theorem concrete_cr111_10_modified_walker_battlefield_witness :
    let mods : Array CopyModification :=
      #[.addSupertypes #[.legendary], .setBasePT 3 3, .setColors ColorSet.empty,
        .addKeywords #[Keyword.menace]]
    ∃ printed, finalizePredefinedTokenPrinted .walker mods = some printed ∧
      let (g, o) := mkBfTokenGame printed
      g.name o = "Walker" ∧
      o.printed.isToken = true ∧
      printed.supertypes = #[.legendary] ∧
      g.colors o = ColorSet.empty ∧
      printed.types = #[.creature] ∧
      printed.subtypes = #[.zombie] ∧
      printed.power = some (.fixed 3) ∧
      printed.toughness = some (.fixed 3) ∧
      printed.keywords = #[Keyword.menace] := by
  intro mods
  let c : CardDef := {
    walkerToken with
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
  have hbc : (mkBfTokenGame c).1.baseCard (mkBfTokenGame c).2 =
      applyCopyModification c (.setColors ColorSet.empty) := by
    rw [mkBfTokenGame_baseCard c hroom]
    have hne : (Keyword.menace != Keyword.devoid) = true := rfl
    simp [c, walkerToken, creatureToken, applyCopyModification, hne]
  refine ⟨c, hc, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact mkBfTokenGame_name c hroom
  · change (mkBfTokenGame c).1.colors (mkBfTokenGame c).2 = ColorSet.empty
    exact Game.colors_setColors_copy_noL5
      (mkBfTokenGame c).1 (mkBfTokenGame c).2 c ColorSet.empty
      rfl rfl rfl hbc rfl
      (mkBfTokenGame_bf_noStat c hroom rfl)
      (mkBfTokenGame_cmd_noStat c)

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
