import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Actions
import Mtg.Engine.Game.Interpreter.ContStep
import Mtg.Engine.Game.Start
import Mtg.Engine.Proofs.RulesCoreBase
import Mtg.Engine.Proofs.RulesFiveColors

/-!
# CR 105.4 Choosing a Color Formal Proofs (`Mtg.Engine.Proofs.RulesChooseColor`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 105.4**
(6 November 2026 Comprehensive Rules):

> **105. Colors**
> **105.4.** If a player is asked to choose a color, they must choose one of
> the five colors. "Multicolored" is not a color. Neither is "colorless."

Building on [`Proofs/RulesFiveColors.lean`](./RulesFiveColors.lean) (CR 105.1)
and complementing [`Proofs/RulesColorPairs.lean`](./RulesColorPairs.lean)
(CR 105.5), this suite is organized into six sections:

1. **Core CR 105.4 Five-Color Choice Domain, Exclusion Subsets, AST & Layer-3
   Text Changes (`Color.lean`, `Card/ExprTypes.lean`, `Card/AbilityTypes.lean`,
   `Card/ManaSpec.lean`, `Card/ManaTypes.lean`, `Card/AstTransform.lean`)**:
   - `Color.all_find_englishName_iff`, `Color.all_find_englishName_isSome_iff`,
     `Color.all_find_colorless_variants_none`,
     `Color.all_find_multicolored_variants_none`,
     `Color.all_filter_ne_length`, `Color.all_filter_ne_nodup`,
     `Color.mem_all_filter_ne_iff`,
     `Color.all_filter_ne_not_mem_excluded`,
     `StaticReplacementSpec.applyTextChanges_empty_asEntersChoose_color`,
     `StaticReplacementSpec.applyTextChanges_empty_asEntersChoose_colorExcept`,
     `ResolutionChoiceKind.applyTextChanges_color`,
     `ResolutionChoiceKind.applyTextChanges_colorOrColorless`,
     `ColorRef.applyTextChanges_chosenOnSource`,
     `ColorRef.applyTextChanges_fromStep`,
     `ManaPoolPalette.applyTextChanges_chosenColorOnSource`,
     `ManaPoolPalette.applyTextChanges_chosenColorFromStep`,
     `AstTransform.id_mapResolutionChoiceKind_color`,
     `AstTransform.id_mapResolutionChoiceKind_colorOrColorless`,
     `AstTransform.id_mapManaPoolPalette_chosenColorOnSource`,
     `AstTransform.id_mapManaPoolPalette_chosenColorFromStep`,
     `ManaObjectPred.resolveChosenColor_monocolored`,
     `ManaObjectPred.satisfies_monocoloredOfColor_colorless_false`,
     `ManaObjectPred.satisfies_monocoloredOfColor_multicolored_false`,
     `ManaObjectPred.satisfies_monocoloredOfColor_exact`.

2. **Resolution-Time Color Choices (`PlayerOp.choose ... .color`,
   `selectiveObliterationStep`, `OptionChoiceKind.color` with `manaLeft = 0`,
   `ResolutionChoices/Option.lean`, `ResolutionChoices/Defaults.lean`,
   `ResolutionChoices.lean`, `Actions.lean`, CR 105.4 / 101.1)**:
   - Prompt opening:
     `Game.execPlayer_choose_color`, `Game.execPlayer_choose_color_no_living`,
     `Game.execPlayer_choose_colorOrColorless`,
     `Game.stepInterpCont_selectiveObliterationStep_opens_color`,
   - Complete sound-and-complete characterization (`allowColorless = false`):
     `Game.answerChooseOptionBasic_color_ok_iff`,
     `Game.answerChooseOptionBasic_color_other_answer_error`,
     `Game.answerChooseOption_color_ok_implies_five_color`,
     `Game.answerResolutionChoice_color_wrong_player_error`,
     `Game.answerResolutionChoice_color_ok_implies_five_color`,
     `Game.applyActionFor_color_ok_implies_mode_or_name`,
     `Game.applyActionFor_accept_color_error`,
     `Game.applyActionFor_chooseName_color_variants_error`,
     `Game.applyAction_color_ok_implies_five_color`,
     `Game.defaultChoiceAction_color_zero_eq_mode_zero`,
   - CR 101.1 explicit card-text contrast (`allowColorless = true`, e.g.
     *Giver of Runes*):
     `Game.deliverColorlessChoiceResult`,
     `Game.answerChooseOption_colorOrColorless_mode_five_ok`,
     `Game.answerChooseOption_colorOrColorless_decline_ok`,
     `Game.answerChooseOption_colorOrColorless_name_colorless_ok`,
     `Game.answerChooseOption_colorOrColorless_name_multicolored_error`,
     `Game.answerChooseOption_colorOrColorless_mode_ge_six_error`.

3. **Mana-Production Color Choices (`ManaOutput`, `OptionChoiceKind.color` with
   `manaLeft > 0`, `execAddManaLoop`, `execPlayer (.addMana ...)`,
   `applyTriggeredTapForMana`, `ResolutionChoices/Option.lean`, `Actions.lean`,
   CR 105.4 / 106.1 / 605.4a)**:
   - Pure `ManaOutput` color-only enforcement:
     `ManaOutput.withType_oneOf_anyColorMana_colored`,
     `ManaOutput.withType_oneOf_anyColorMana_colorless_none`,
     `ManaOutput.withType_combination_anyColorMana_colored`,
     `ManaOutput.withType_combination_anyColorMana_colorless_none`,
     `ManaOutput.withType_colorAmong_color_only_colorless_none`,
     `ManaOutput.withType_colorAmong_color_only_colored`,
     `ManaOutput.allows_oneOf_anyColorMana_no_colorless`,
     `ManaOutput.allows_combination_anyColorMana_no_colorless`,
     `ManaOutput.producibleTypes_colorAmong_color_only`,
     `ManaOutput.allows_colorAmong_color_only_no_colorless`,
   - Interactive mana-color prompt acceptance & rejection:
     `Game.answerChooseOptionBasic_manaColor_anyColor_mode_valid`,
     `Game.answerChooseOptionBasic_manaColor_anyColor_mode_ge_five_error`,
     `Game.answerChooseOptionBasic_manaColor_anyColor_name_valid`,
     `Game.answerChooseOptionBasic_manaColor_coloredOnly_name_colorless_error`,
     `Game.answerChooseOptionBasic_manaColor_coloredOnly_name_multicolored_error`,
     `Game.answerChooseOptionBasic_manaColor_nonempty_decline_error`,
     `Game.answerChooseOptionBasic_manaColor_coloredOnly_ok_adds_colored`,
     `Game.applyActionFor_chooseMode_manaColor_anyColor_valid`,
     `Game.applyActionFor_chooseMode_manaColor_anyColor_ge_five_error`,
     `Game.applyActionFor_chooseName_manaColor_anyColor_valid`,
     `Game.applyActionFor_chooseName_manaColor_anyColor_colorless_error`,
     `Game.applyActionFor_chooseName_manaColor_anyColor_multicolored_error`,
     `Game.applyActionFor_decline_manaColor_anyColor_error`,
     `Game.defaultChoiceAction_manaColor_nonempty_eq_mode_zero`,
   - Prompt opening from `execAddManaLoop`, `execPlayer (.addMana ...)`, and
     `applyTriggeredTapForMana`:
     `Game.execAddManaLoop_oneOf_anyColor_opens_color_prompt`,
     `Game.execAddManaLoop_combination_anyColor_opens_color_prompt`,
     `Game.execAddManaLoop_colorAmong_color_only_opens_colored_options`,
     `Game.execPlayer_addMana_oneOf_anyColor_opens_color_prompt`,
     `Game.applyTriggeredTapForMana_anyColor_opens_color_prompt`.

4. **As-Enters Color Choices (`AsEntersChoiceKind.color` &
   `AsEntersChoiceKind.colorExcept`, `EtbReplacements.lean`,
   `Layers/ReplacementLoop.lean`, `Decisions.lean`, `Actions.lean`,
   `ProposalReversal/Remap.lean`, `State/ZoneReducers.lean`,
   `Layers/Snapshot.lean`, CR 105.4 / 614.1c / 614.5 / 616.1e / 400.7 /
   708.2a / 734.1)**:
   - Parametric choice lists & collection termination:
     `Game.asEntersColorSpecsFor`, `Game.asEntersColorChoicesFor`,
     `Game.asEntersColorCandidatesFor`, `Game.asEntersColorChoices`,
     `Game.asEntersColorCandidates`, `Game.asEntersColorExceptChoices`,
     `Game.asEntersColorExceptCandidates`,
     `Game.asEntersColorChoices_size`, `Game.asEntersColorExceptChoices_size`,
     `Game.asEntersColorExceptChoices_not_contains_excluded`,
     `Game.collectEtbSelfInteractive_asEntersChoose_color_alreadyChosen_noop`,
     `Game.collectEtbSelfInteractive_asEntersChoose_colorExcept_alreadyChosen_noop`,
   - CR 616.1e commutation, `selectNextReplacementStep` & `runReplacementLoop`:
     `replacementKindTier_asEntersChooseColor`,
     `replacementPairCommutes_asEntersChooseColor_false`,
     `Game.selectNextReplacementStep_colorFor_no_order_needChoice`,
     `Game.selectNextReplacementStep_color_no_order_needChoice`,
     `Game.selectNextReplacementStep_colorExcept_no_order_needChoice`,
     `Game.selectNextReplacementStep_colorFor_with_order_chosen`,
     `Game.runReplacementLoop_color_no_order_needChoice`,
     `Game.runReplacementLoop_color_with_order_applies_color`,
     `Game.runReplacementLoop_colorExcept_no_order_needChoice`,
     `Game.runReplacementLoop_colorExcept_with_order_applies_color`,
   - Player-facing `Pending.chooseReplacement` via `resolveReplacementChoiceId`
     → `chooseReplacement` → `applyActionFor` → `applyAction`:
     `Game.resolveReplacementChoiceId_colorFor_valid`,
     `Game.resolveReplacementChoiceId_colorFor_not_offered_error`,
     `Game.chooseReplacement_colorFor_wrong_player_error`,
     `Game.chooseReplacement_colorFor_not_offered_error`,
     `Game.chooseReplacement_colorFor_valid_ok`,
     `Game.chooseReplacement_colorFor_valid_idle_order`,
     `Game.applyActionFor_chooseMode_asEntersColor_lt_five_ok`,
     `Game.applyActionFor_chooseMode_asEntersColor_ge_five_error`,
     `Game.applyActionFor_decline_asEntersColor_error`,
     `Game.applyActionFor_accept_asEntersColor_error`,
     `Game.applyActionFor_chooseName_asEntersColor_error`,
     `Game.applyActionFor_chooseReplacement_asEntersColor_not_offered_error`,
     `Game.applyAction_chooseMode_asEntersColor_lt_five_ok`,
     `Game.applyAction_chooseMode_asEntersColor_ge_five_error`,
     `Game.applyAction_decline_asEntersColor_error`,
     `Game.applyAction_accept_asEntersColor_error`,
     `Game.applyAction_chooseName_asEntersColor_error`,
     `Game.applyAction_chooseReplacement_asEntersColor_not_offered_error`,
     `Game.applyActionFor_chooseMode_asEntersColor_applies_color`,
     `Game.applyActionFor_chooseMode_asEntersColorExcept_lt_four_ok`,
     `Game.applyActionFor_chooseMode_asEntersColorExcept_ge_four_error`,
     `Game.applyActionFor_chooseReplacement_asEntersColorExcept_excluded_error`,
     `Game.applyActionFor_chooseReplacement_asEntersColorExcept_not_offered_error`,
     `Game.applyActionFor_decline_asEntersColorExcept_error`,
     `Game.applyActionFor_accept_asEntersColorExcept_error`,
     `Game.applyActionFor_chooseName_asEntersColorExcept_error`,
     `Game.applyAction_chooseMode_asEntersColorExcept_lt_four_ok`,
     `Game.applyAction_chooseMode_asEntersColorExcept_ge_four_error`,
     `Game.applyAction_chooseReplacement_asEntersColorExcept_excluded_error`,
     `Game.applyAction_chooseReplacement_asEntersColorExcept_not_offered_error`,
     `Game.applyAction_decline_asEntersColorExcept_error`,
     `Game.applyAction_accept_asEntersColorExcept_error`,
     `Game.applyAction_chooseName_asEntersColorExcept_error`,
     `Game.applyActionFor_chooseMode_asEntersColorExcept_applies_color`,
   - Proposal remapping, zone-change reset, face-down masking & snapshot:
     `remapProposalRepKind_asEntersChooseColor`,
     `materializeMovedObject_battlefield_faceUp_chosenColor`,
     `materializeMovedObject_battlefield_faceDown_chosenColor`,
     `materializeMovedObject_nonBattlefield_chosenColor`,
     `Game.snapshot_chosenColor`.

5. **Downstream Runtime Evaluation & Pre-Game Commander Color Choices
   (`EvalExprCore.lean`, `EvalExpr.lean`, `Layer4.lean`, `Layer5.lean`,
   `CombatQueries.lean`, `Deck.lean`, `Mulligans.lean`, `ProposalResume.lean`,
   `ResolutionChoices/Option.lean`, `State/Changes.lean`, CR 105.4 / 105.2c /
   103.2 / 613.1e / 702.16b / 708.2a / 903.4b)**:
   - Downstream chosen-color evaluation:
     `EvalExpr.evalObjectPredWith_hasColor_chosenOnSource`,
     `EvalExpr.evalObjectPredWith_hasColor_chosenOnSource_colorless_false`,
     `EvalExpr.evalObjectPredWith_hasColor_fromStep`,
     `EvalExpr.evalObjectPredWith_hasColor_fromStep_colorless_false`,
     `Game.evalObjPredL4With_hasColor_chosenOnSource`,
     `Game.evalObjPredL4With_hasColor_chosenOnSource_colorless_false`,
     `Game.matchesProtectionQuality_chosenOnSource`,
     `Game.matchesProtectionQuality_chosenOnSource_colorless_false`,
     `EvalExpr.evalManaPaletteWith_anyColor`,
     `EvalExpr.evalManaPaletteWith_chosenColorOnSource`,
     `EvalExpr.evalManaPaletteWith_chosenColorFromStep`,
     `commanderColorIdentity_chooseCommanderColor_contains`,
   - Pre-game commander color choice (`RulebreakerSpec.chooseCommanderColor` /
     *Clara Oswald*, `OptionChoiceKind.chooseCommanderColor`,
     `ObjectScope.chooseColorCommander`, `PlayerChange.addCommanderColorIdentity`):
     `Game.continueOpeningShufflesFuelWith_done_eq_beginPregameCommanderColors`,
     `Game.continuePregameCommanderColorsWith_empty`,
     `Game.continuePregameCommanderColorsWith_opens_prompt`,
     `Game.answerChooseOptionBasic_chooseCommanderColor_ok_iff`,
     `Game.answerChooseOptionBasic_chooseCommanderColor_mode_lt_five`,
     `Game.answerChooseOptionBasic_chooseCommanderColor_mode_ge_five_error`,
     `Game.answerChooseOptionBasic_chooseCommanderColor_name_colorless_error`,
     `Game.answerChooseOptionBasic_chooseCommanderColor_name_multicolored_error`,
     `Game.answerChooseOptionBasic_chooseCommanderColor_decline_error`,
     `Game.answerChooseOptionBasic_chooseCommanderColor_accept_error`,
     `Game.answerChooseOption_chooseCommanderColor_ok_implies_five_color`,
     `Game.answerResolutionChoice_chooseCommanderColor_wrong_player_error`,
     `Game.answerResolutionChoice_chooseCommanderColor_ok_implies_five_color`,
     `Game.applyActionFor_chooseCommanderColor_ok_implies_five_color`,
     `Game.applyActionFor_decline_chooseCommanderColor_error`,
     `Game.applyActionFor_accept_chooseCommanderColor_error`,
     `Game.applyActionFor_chooseMode_ge_five_chooseCommanderColor_error`,
     `Game.applyActionFor_chooseName_colorless_chooseCommanderColor_error`,
     `Game.applyActionFor_chooseName_multicolored_chooseCommanderColor_error`,
     `Game.applyAction_chooseCommanderColor_ok_implies_five_color`,
     `Game.defaultChoiceAction_chooseCommanderColor_eq_mode_zero`,
     `Player.applyChange_addCommanderColorIdentity_contains`,
     `Player.applyChange_addCommanderColorIdentity_preserves`,
     `Start.materializeSeat_allocates_chooseCommanderColor`,
     `Game.colors_chooseColorCommander_all_zones`,
     `Game.colors_chooseColorCommander_faceDown_colorless`,
     `Game.colors_chooseColorCommander_nonMatching_unaffected`.

6. **Concrete End-to-End Non-Vacuity Witnesses (CR 105.4)**:
   - `Game.concrete_execPlayer_choose_color_witness`,
     `Game.concrete_execPlayer_choose_colorOrColorless_witness`,
     `Game.concrete_execPlayer_addMana_anyColor_witness`,
     `Game.concrete_asEntersChooseColor_chooseMode_witness`,
     `Game.concrete_asEntersChooseColorExcept_chooseMode_witness`,
     `Game.concrete_pregame_chooseCommanderColor_witness`.
-/

namespace Mtg.Engine

/-! ### Private String, Array & List Normalization Helpers -/

private theorem str_toLower_eq_cc (s t : String)
    (h : s.toList.map Char.toLower = t.toList) : s.toLower = t :=
  String.toList_inj.mp (by
    change (s.map Char.toLower).toList = t.toList
    rw [String.toList_map]
    exact h)

private theorem trimAscii_copy_eq_self_of_no_ws_cc (s : String)
    (hno : ∀ c ∈ s.toList, c.isWhitespace = false) :
    s.trimAscii.copy = s := by
  have hstart : s.startsWith Char.isWhitespace = false := by
    rw [String.startsWith_bool_eq_head?]
    cases hl : s.toList with
    | nil => rfl
    | cons c rest =>
      simp [hno c (by rw [hl]; exact List.mem_cons_self)]
  have hend : s.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    cases hl : s.toList.getLast? with
    | none => rfl
    | some c =>
      simp [hno c (List.mem_of_getLast? hl)]
  change (s.toSlice.trimAsciiStart.trimAsciiEnd).copy = s
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice, String.dropWhile_eq_toSlice hstart,
      String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

private theorem trimAscii_toString_eq_self_of_no_ws_cc (s : String)
    (hno : ∀ c ∈ s.toList, c.isWhitespace = false) :
    s.trimAscii.toString = s :=
  trimAscii_copy_eq_self_of_no_ws_cc s hno

private theorem trimAscii_copy_toLower_eq_no_ws_cc (s t : String)
    (hno : ∀ c ∈ s.toList, c.isWhitespace = false)
    (hlow : s.toList.map Char.toLower = t.toList) :
    s.trimAscii.copy.toLower = t := by
  rw [trimAscii_copy_eq_self_of_no_ws_cc s hno]
  exact str_toLower_eq_cc s t hlow

private theorem trimAscii_toString_toLower_eq_no_ws_cc (s t : String)
    (hno : ∀ c ∈ s.toList, c.isWhitespace = false)
    (hlow : s.toList.map Char.toLower = t.toList) :
    s.trimAscii.toString.toLower = t :=
  trimAscii_copy_toLower_eq_no_ws_cc s t hno hlow

private theorem nat_beq_comm_cc (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem anyColorMana_eq_cc :
    anyColorMana = #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green] := rfl

private theorem array_contains_eq_any_cc {α : Type} [BEq α] (arr : Array α) (x : α) :
    arr.contains x = arr.any (x == ·) := rfl

private theorem forIn_range_zero_id_cc {β : Type} (init : β)
    (f : Nat → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) [0:0] init f = pure init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp

private theorem forIn_array_toArray_id_cc {α β : Type} (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) xs.toArray init f = ForIn.forIn (m := Id) xs init f := by
  rw [← Array.forIn_toList]

private theorem forIn_list_nil_id_cc {α β : Type} (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) ([] : List α) init f = pure init := rfl

private theorem forIn_list_cons_id_cc {α β : Type} (x : α) (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) (x :: xs) init f =
      match (f x init).run with
      | .done b => pure b
      | .yield b => ForIn.forIn (m := Id) xs b f := by
  change forIn (x :: xs) init f = _
  rw [List.forIn_cons]
  rfl

private theorem manaType_beq_iff_cc (a b : ManaType) :
    (a == b) = true ↔ a = b := by
  cases a with
  | colored c1 =>
    cases b with
    | colored c2 => cases c1 <;> cases c2 <;> decide
    | colorless => constructor <;> intro h <;> cases h
  | colorless =>
    cases b with
    | colored _ => constructor <;> intro h <;> cases h
    | colorless => constructor <;> intro _ <;> rfl

private theorem array_contains_manaType_iff_cc (arr : Array ManaType) (x : ManaType) :
    arr.contains x = true ↔ x ∈ arr.toList := by
  rw [array_contains_eq_any_cc, Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hbeq⟩
    have heq := (manaType_beq_iff_cc x arr[i]).mp hbeq
    rw [heq]
    exact Array.mem_def.mp (Array.getElem_mem hi)
  · intro hmem
    obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hmem)
    exact ⟨i, hi, (manaType_beq_iff_cc x arr[i]).mpr hget.symm⟩

/-! ### Section 1: Core CR 105.4 Five-Color Choice Domain, Exclusion Subsets, AST & Layer-3 Text Changes -/

namespace Color

/-- CR 105.4: Looking up a lowercase key among `Color.all` succeeds with `some col`
if and only if `key = col.englishName` (one of `"white"`, `"blue"`, `"black"`,
`"red"`, `"green"`). -/
theorem all_find_englishName_iff (key : String) (col : Color) :
    Color.all.find? (fun d => d.englishName.toLower == key) = some col ↔
      key = col.englishName := by
  constructor
  · intro h
    rw [Color.all_eq] at h
    simp only [List.find?_cons, Color.englishName_toLower_eq] at h
    by_cases h1 : (Color.white.englishName == key) = true
    · simp only [h1, Option.some.injEq] at h
      subst h
      exact (beq_iff_eq.mp h1).symm
    · simp only [h1] at h
      by_cases h2 : (Color.blue.englishName == key) = true
      · simp only [h2, Option.some.injEq] at h
        subst h
        exact (beq_iff_eq.mp h2).symm
      · simp only [h2] at h
        by_cases h3 : (Color.black.englishName == key) = true
        · simp only [h3, Option.some.injEq] at h
          subst h
          exact (beq_iff_eq.mp h3).symm
        · simp only [h3] at h
          by_cases h4 : (Color.red.englishName == key) = true
          · simp only [h4, Option.some.injEq] at h
            subst h
            exact (beq_iff_eq.mp h4).symm
          · simp only [h4] at h
            by_cases h5 : (Color.green.englishName == key) = true
            · simp only [h5, Option.some.injEq] at h
              subst h
              exact (beq_iff_eq.mp h5).symm
            · simp [h5] at h
  · rintro rfl
    exact Color.all_find_englishName col

/-- CR 105.4: A normalized string key is accepted as a color choice if and only if
it is one of the five color names. -/
theorem all_find_englishName_isSome_iff (key : String) :
    (Color.all.find? (fun d => d.englishName.toLower == key)).isSome = true ↔
      key = "white" ∨ key = "blue" ∨ key = "black" ∨ key = "red" ∨ key = "green" := by
  constructor
  · intro h
    cases hf : Color.all.find? (fun d => d.englishName.toLower == key) with
    | none => rw [hf] at h; cases h
    | some col =>
      have hk := (all_find_englishName_iff key col).mp hf
      cases col <;> simp [Color.englishName] at hk <;> simp [hk]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact congrArg Option.isSome (Color.all_find_englishName .white)
    · exact congrArg Option.isSome (Color.all_find_englishName .blue)
    · exact congrArg Option.isSome (Color.all_find_englishName .black)
    · exact congrArg Option.isSome (Color.all_find_englishName .red)
    · exact congrArg Option.isSome (Color.all_find_englishName .green)

/-- CR 105.4: `"colorless"` (regardless of ASCII case) is never a color choice. -/
theorem all_find_colorless_variants_none :
    Color.all.find? (fun d => d.englishName.toLower == "colorless".trimAscii.toString.toLower) = none ∧
    Color.all.find? (fun d => d.englishName.toLower == "Colorless".trimAscii.toString.toLower) = none ∧
    Color.all.find? (fun d => d.englishName.toLower == "COLORLESS".trimAscii.toString.toLower) = none := by
  have h1 : "colorless".trimAscii.toString.toLower = "colorless" :=
    trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
  have h2 : "Colorless".trimAscii.toString.toLower = "colorless" :=
    trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
  have h3 : "COLORLESS".trimAscii.toString.toLower = "colorless" :=
    trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
  rw [h1, h2, h3]
  exact ⟨Color.all_find_colorless_none, Color.all_find_colorless_none,
    Color.all_find_colorless_none⟩

/-- CR 105.4: `"multicolored"` (regardless of ASCII case) is never a color choice. -/
theorem all_find_multicolored_variants_none :
    Color.all.find? (fun d => d.englishName.toLower == "multicolored".trimAscii.toString.toLower) = none ∧
    Color.all.find? (fun d => d.englishName.toLower == "Multicolored".trimAscii.toString.toLower) = none ∧
    Color.all.find? (fun d => d.englishName.toLower == "MULTICOLORED".trimAscii.toString.toLower) = none := by
  have h1 : "multicolored".trimAscii.toString.toLower = "multicolored" :=
    trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
  have h2 : "Multicolored".trimAscii.toString.toLower = "multicolored" :=
    trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
  have h3 : "MULTICOLORED".trimAscii.toString.toLower = "multicolored" :=
    trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
  rw [h1, h2, h3]
  exact ⟨Color.all_find_multicolored_none, Color.all_find_multicolored_none,
    Color.all_find_multicolored_none⟩

/-- CR 105.4: Excluding one of the five colors leaves exactly four colors. -/
theorem all_filter_ne_length (excluded : Color) :
    (Color.all.filter (· != excluded)).length = 4 := by
  cases excluded <;> decide

/-- CR 105.4: The four remaining colors after excluding `excluded` are duplicate-free. -/
theorem all_filter_ne_nodup (excluded : Color) :
    (Color.all.filter (· != excluded)).Nodup := by
  cases excluded <;> decide

/-- CR 105.4: A color belongs to `Color.all.filter (· != excluded)` iff it differs
from `excluded`. -/
theorem mem_all_filter_ne_iff (excluded col : Color) :
    col ∈ Color.all.filter (· != excluded) ↔ col ≠ excluded := by
  cases excluded <;> cases col <;> decide

/-- CR 105.4: `excluded` is never a member of `Color.all.filter (· != excluded)`. -/
theorem all_filter_ne_not_mem_excluded (excluded : Color) :
    excluded ∉ Color.all.filter (· != excluded) := by
  rw [mem_all_filter_ne_iff]
  exact fun h => h rfl

end Color

/-! #### AST, Transform & Layer-3 Text-Change Closure for Color Choices -/

/-- CR 105.4 / 612.2: Empty Layer-3 text changes leave
`StaticReplacementSpec.asEntersChoose .color` unchanged. -/
theorem StaticReplacementSpec.applyTextChanges_empty_asEntersChoose_color :
    HasTextChange.applyTextChanges #[] (StaticReplacementSpec.asEntersChoose .color) =
      .asEntersChoose .color := rfl

/-- CR 105.4 / 612.2: Empty Layer-3 text changes leave
`StaticReplacementSpec.asEntersChoose (.colorExcept excluded)` unchanged. -/
theorem StaticReplacementSpec.applyTextChanges_empty_asEntersChoose_colorExcept
    (excluded : Color) :
    HasTextChange.applyTextChanges #[]
      (StaticReplacementSpec.asEntersChoose (.colorExcept excluded)) =
      .asEntersChoose (.colorExcept excluded) := rfl

/-- CR 105.4 / 612.2: Resolution-time `ResolutionChoiceKind.color` is invariant under
all Layer-3 text-changing effects. -/
theorem ResolutionChoiceKind.applyTextChanges_color (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs ResolutionChoiceKind.color = .color := by
  change (if tcs.isEmpty then ResolutionChoiceKind.color else .color) = .color
  cases tcs.isEmpty <;> rfl

/-- CR 105.4 / 612.2: Resolution-time `ResolutionChoiceKind.colorOrColorless` is
invariant under all Layer-3 text-changing effects. -/
theorem ResolutionChoiceKind.applyTextChanges_colorOrColorless (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs ResolutionChoiceKind.colorOrColorless =
      .colorOrColorless := by
  change (if tcs.isEmpty then ResolutionChoiceKind.colorOrColorless else .colorOrColorless) =
    .colorOrColorless
  cases tcs.isEmpty <;> rfl

/-- CR 105.4 / 612.2: `ColorRef.chosenOnSource` is invariant under all Layer-3 text changes. -/
theorem ColorRef.applyTextChanges_chosenOnSource (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs ColorRef.chosenOnSource = .chosenOnSource := by
  change (if tcs.isEmpty then ColorRef.chosenOnSource else .chosenOnSource) = .chosenOnSource
  cases tcs.isEmpty <;> rfl

/-- CR 105.4 / 612.2: `ColorRef.fromStep v` is invariant under all Layer-3 text changes. -/
theorem ColorRef.applyTextChanges_fromStep (tcs : Array TextChange) (v : VarId) :
    HasTextChange.applyTextChanges tcs (ColorRef.fromStep v) = .fromStep v := by
  change (if tcs.isEmpty then ColorRef.fromStep v else .fromStep v) = .fromStep v
  cases tcs.isEmpty <;> rfl

/-- CR 105.4 / 612.2: `ManaPoolPalette.chosenColorOnSource` is invariant under all
Layer-3 text changes. -/
theorem ManaPoolPalette.applyTextChanges_chosenColorOnSource (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs ManaPoolPalette.chosenColorOnSource =
      .chosenColorOnSource := by
  change (if tcs.isEmpty then ManaPoolPalette.chosenColorOnSource else .chosenColorOnSource) =
    .chosenColorOnSource
  cases tcs.isEmpty <;> rfl

/-- CR 105.4 / 612.2: `ManaPoolPalette.chosenColorFromStep v` is invariant under all
Layer-3 text changes. -/
theorem ManaPoolPalette.applyTextChanges_chosenColorFromStep (tcs : Array TextChange) (v : VarId) :
    HasTextChange.applyTextChanges tcs (ManaPoolPalette.chosenColorFromStep v) =
      .chosenColorFromStep v := by
  change (if tcs.isEmpty then ManaPoolPalette.chosenColorFromStep v else .chosenColorFromStep v) =
    .chosenColorFromStep v
  cases tcs.isEmpty <;> rfl

/-- Identity AST transform preserves `ResolutionChoiceKind.color`. -/
theorem AstTransform.id_mapResolutionChoiceKind_color :
    ({} : AstTransform).mapResolutionChoiceKind .color = .color := rfl

/-- Identity AST transform preserves `ResolutionChoiceKind.colorOrColorless`. -/
theorem AstTransform.id_mapResolutionChoiceKind_colorOrColorless :
    ({} : AstTransform).mapResolutionChoiceKind .colorOrColorless = .colorOrColorless := rfl

/-- Identity AST transform preserves `ManaPoolPalette.chosenColorOnSource`. -/
theorem AstTransform.id_mapManaPoolPalette_chosenColorOnSource :
    ({} : AstTransform).mapManaPoolPalette .chosenColorOnSource = .chosenColorOnSource := rfl

/-- Identity AST transform preserves `ManaPoolPalette.chosenColorFromStep v`. -/
theorem AstTransform.id_mapManaPoolPalette_chosenColorFromStep (v : VarId) :
    ({} : AstTransform).mapManaPoolPalette (.chosenColorFromStep v) = .chosenColorFromStep v := rfl

/-- CR 105.4 / 106.6: Resolving `ManaObjectPred.isMonocoloredOfChosenColor` against
a chosen color `some c` yields `ManaObjectPred.isMonocoloredOfColor c`. -/
theorem ManaObjectPred.resolveChosenColor_monocolored (c : Color) :
    ManaObjectPred.isMonocoloredOfChosenColor.resolveChosenColor (some c) =
      .isMonocoloredOfColor c := rfl

/-- CR 105.4 / 105.2c / 106.6: A colorless spell never satisfies
`ManaObjectPred.isMonocoloredOfColor c` for any chosen color `c`. -/
theorem ManaObjectPred.satisfies_monocoloredOfColor_colorless_false
    (c : Color) (types : Array CardType) (supertypes : Array Supertype)
    (subtypes : Array CardSubtype) (isCmd : Bool) (mv : Nat)
    (hasX hasFree hasDev notOwn isFd isMulti : Bool) (cols : ColorSet) :
    (ManaObjectPred.isMonocoloredOfColor c).satisfies types supertypes subtypes isCmd mv
      hasX true hasFree hasDev notOwn isFd isMulti cols = false := rfl

/-- CR 105.4 / 105.2b / 106.6: A multicolored spell never satisfies
`ManaObjectPred.isMonocoloredOfColor c` for any chosen color `c`. -/
theorem ManaObjectPred.satisfies_monocoloredOfColor_multicolored_false
    (c : Color) (types : Array CardType) (supertypes : Array Supertype)
    (subtypes : Array CardSubtype) (isCmd : Bool) (mv : Nat)
    (hasX isColless hasFree hasDev notOwn isFd : Bool) (cols : ColorSet) :
    (ManaObjectPred.isMonocoloredOfColor c).satisfies types supertypes subtypes isCmd mv
      hasX isColless hasFree hasDev notOwn isFd true cols = false := by
  cases isColless <;> rfl

/-- CR 105.4 / 105.2a / 106.6: A non-colorless, non-multicolored spell satisfies
`ManaObjectPred.isMonocoloredOfColor c` iff its color set is `ColorSet.singleton c`. -/
theorem ManaObjectPred.satisfies_monocoloredOfColor_exact
    (c : Color) (types : Array CardType) (supertypes : Array Supertype)
    (subtypes : Array CardSubtype) (isCmd : Bool) (mv : Nat)
    (hasX hasFree hasDev notOwn isFd : Bool) (cols : ColorSet) :
    (ManaObjectPred.isMonocoloredOfColor c).satisfies types supertypes subtypes isCmd mv
      hasX false hasFree hasDev notOwn isFd false cols =
      (cols == ColorSet.singleton c) := rfl

/-! ### Section 2: Resolution-Time Color Choices (`PlayerOp.choose ... .color`, `selectiveObliterationStep`, `OptionChoiceKind.color`) -/

namespace Game

private theorem withFreshTaskScopeM_ok_cc {ε : Type} (g g1 : Game) (f : Game → Except ε Game)
    (h : f { g with taskInsertBase := some g.tasks.size } = .ok g1) :
    g.withFreshTaskScopeM f =
      .ok { g1 with taskInsertBase := g.taskInsertBase.map (remapTaskInsertBase g.tasks g1.tasks) } := by
  unfold withFreshTaskScopeM withFreshTaskScopeReturnM
  simp [h, bind, Except.bind, pure, Except.pure]

private theorem withFreshTaskScopeM_error_cc {ε : Type} (g : Game) (e : ε) (f : Game → Except ε Game)
    (h : f { g with taskInsertBase := some g.tasks.size } = .error e) :
    g.withFreshTaskScopeM f = .error e := by
  unfold withFreshTaskScopeM withFreshTaskScopeReturnM
  simp [h, bind, Except.bind]

private theorem withFreshTaskScopeM_ok_elim_cc {ε : Type} (g g' : Game) (f : Game → Except ε Game)
    (h : g.withFreshTaskScopeM f = .ok g') :
    ∃ g1, f { g with taskInsertBase := some g.tasks.size } = .ok g1 ∧
      g' = { g1 with taskInsertBase := g.taskInsertBase.map (remapTaskInsertBase g.tasks g1.tasks) } := by
  unfold withFreshTaskScopeM withFreshTaskScopeReturnM at h
  cases hf : f { g with taskInsertBase := some g.tasks.size } with
  | error e =>
    simp [hf, bind, Except.bind] at h
  | ok g1 =>
    simp only [hf, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨g1, rfl, h.symm⟩

private theorem change_pending_eq_cc (g : Game) (v : Pending) :
    (g.change (.pending v)).pending = v := rfl

private theorem logMsg_pending_eq_cc (g : Game) (msg : String) :
    (g.logMsg msg).pending = g.pending := rfl

private theorem beginResolutionChoice_pending_cc (g : Game) (p : PlayerId)
    (ch : ResolutionChoice) (msg : String) :
    (g.beginResolutionChoice p ch msg).pending = .resolutionChoice p ch := by
  unfold beginResolutionChoice
  cases msg.isEmpty <;> simp [change_pending_eq_cc, logMsg_pending_eq_cc]

/-- CR 105.4: Executing `PlayerOp.choose whoExpr .color` when a living player
`chooser` resolves from `whoExpr` opens `Pending.resolutionChoice chooser` with
`OptionChoiceKind.color 0 none ...` (`allowColorless = false`). -/
theorem execPlayer_choose_color (g : Game) (ctx : InterpCtx) (whoExpr : PlayerExpr)
    (chooser : PlayerId)
    (hchooser : (EvalExpr.evalPlayer g (interpEnv g ctx) whoExpr).find? g.stillInGame = some chooser) :
    execPlayer g ctx (.choose whoExpr .color) =
      (g.beginResolutionChoice chooser
        (.chooseOption (.color 0 none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green"))
        s!"{g.playerName chooser} chooses a color", none, #[]) := by
  unfold execPlayer execPlayerChoose
  simp only [hchooser]

/-- CR 105.4 / 800.4: Executing `PlayerOp.choose whoExpr .color` when no living
player matches `whoExpr` is a clean no-op that opens no prompt. -/
theorem execPlayer_choose_color_no_living (g : Game) (ctx : InterpCtx) (whoExpr : PlayerExpr)
    (hnone : (EvalExpr.evalPlayer g (interpEnv g ctx) whoExpr).find? g.stillInGame = none) :
    execPlayer g ctx (.choose whoExpr .color) = (g, none, #[]) := by
  unfold execPlayer execPlayerChoose
  simp only [hnone]

/-- CR 105.4 / 101.1: Executing `PlayerOp.choose whoExpr .colorOrColorless`
(explicit card-text override such as *Giver of Runes*) opens
`OptionChoiceKind.color 0` with `allowColorless := true`. -/
theorem execPlayer_choose_colorOrColorless (g : Game) (ctx : InterpCtx) (whoExpr : PlayerExpr)
    (chooser : PlayerId)
    (hchooser : (EvalExpr.evalPlayer g (interpEnv g ctx) whoExpr).find? g.stillInGame = some chooser) :
    execPlayer g ctx (.choose whoExpr .colorOrColorless) =
      (g.beginResolutionChoice chooser
        (.chooseOption (.color 0 none "choose a color (0-4) or decline for colorless" { allowColorless := true }))
        s!"{g.playerName chooser} chooses a color or colorless", none, #[]) := by
  unfold execPlayer execPlayerChoose
  simp only [hchooser]

private theorem beginResolutionChoice_stillInGame_cc (g : Game) (p q : PlayerId)
    (ch : ResolutionChoice) (msg : String) :
    (g.beginResolutionChoice p ch msg).stillInGame q = g.stillInGame q := by
  unfold beginResolutionChoice
  cases g.continuations.isEmpty <;> cases msg.isEmpty <;> rfl

private theorem beginResolutionChoice_activeEffects_cc (g : Game) (p : PlayerId)
    (ch : ResolutionChoice) (msg : String) :
    (g.beginResolutionChoice p ch msg).activeEffects = g.activeEffects := by
  unfold beginResolutionChoice
  cases g.continuations.isEmpty <;> cases msg.isEmpty <;> rfl

private theorem forIn_range_head_done_id_cc {α : Type} (idx stop : Nat) (init : α)
    (f : Nat → α → Id (ForInStep α)) (ret : α)
    (hidx : idx < stop) (hhead : f idx init = pure (.done ret)) :
    (forIn [idx : stop] init f : Id α) = pure ret := by
  have hsz : [idx : stop].size = (stop - idx - 1) + 1 := by
    simp only [Std.Legacy.Range.size]
    omega
  have hrange : List.range' ([idx : stop].start) ([idx : stop].size) ([idx : stop].step) =
      idx :: List.range' (idx + 1) (stop - idx - 1) 1 := by
    rw [hsz]
    rfl
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrange, List.forIn_cons, hhead]
  rfl

/-- CR 105.4: Advancing `.selectiveObliterationStep` when `order[idx]? = some nextP`
and `g.stillInGame nextP = true` opens a strict five-color prompt
(`OptionChoiceKind.color 0 none ...`, `allowColorless = false`) for `nextP`. -/
theorem stepInterpCont_selectiveObliterationStep_opens_color
    (g : Game) (ctx : InterpCtx) (queue : Array Instruction) (pc : Nat)
    (stack : Array InterpCont) (order : Array PlayerId) (idx : Nat)
    (chosen : Array (PlayerId × Color)) (cause : EventCause)
    (delivered? : Option Color) (nextP : PlayerId)
    (hidx : idx < order.size)
    (hget : order[idx]? = some nextP)
    (hlive : g.stillInGame nextP = true) :
    let res := stepInterpCont g ctx queue pc stack
      (.ext (.selectiveObliterationStep order idx chosen cause delivered?))
    res.1.pending = .resolutionChoice nextP
      (.chooseOption (.color 0 none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green")) := by
  have hstep :
      stepInterpCont g ctx queue pc stack
        (.ext (.selectiveObliterationStep order idx chosen cause delivered?)) =
      stepInterpContExt g ctx queue pc stack
        (.selectiveObliterationStep order idx chosen cause delivered?) := rfl
  dsimp only
  rw [hstep]
  unfold stepInterpContExt
  dsimp only
  rw [forIn_range_head_done_id_cc idx order.size (none, ()) _ (some (some (idx, nextP)), ()) hidx
    (by rw [hget]; dsimp only; rw [hlive]; rfl)]
  exact beginResolutionChoice_pending_cc g nextP
    (.chooseOption (.color 0 none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green"))
    s!"{g.playerName nextP} chooses a color"

/-- CR 105.4: Sound and complete characterization of `answerChooseOptionBasic` on a
color-choice prompt (`manaLeft = 0`, `allowColorless = false`): an answer succeeds
with `.ok g'` if and only if it chooses one of the five colors (by WUBRG mode
index `0`..`4` or case/whitespace-normalized English color name), producing
`deliverColorChoiceResult g p col`. -/
theorem answerChooseOptionBasic_color_ok_iff (g g' : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (answer : ChoiceAnswer) :
    g.answerChooseOptionBasic p (.color 0 restriction? prompt addSpec) answer = .ok g' ↔
      ∃ col : Color,
        (answer = .mode col.wubrgIndex ∨
          ∃ s : String, answer = .name s ∧ s.trimAscii.toString.toLower = col.englishName) ∧
        g' = deliverColorChoiceResult g p col := by
  constructor
  · intro h
    unfold answerChooseOptionBasic at h
    simp only [Nat.not_lt_zero, ↓reduceIte] at h
    cases answer with
    | mode idx =>
      simp only [hno, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
      cases hget : Color.all[idx]? with
      | none =>
        simp [hget, throw, throwThe, MonadExceptOf.throw] at h
      | some col =>
        simp only [hget] at h
        have hidx : idx = col.wubrgIndex := (Color.all_getElem?_eq_some_iff idx col).mp hget
        refine ⟨col, Or.inl (congrArg ChoiceAnswer.mode hidx), ?_⟩
        unfold deliverColorChoiceResult
        cases hdel :
            (g.logMsg s!"{g.playerName p} chooses {col.englishName}").deliverStepOutcomeToInterp?
              { chosenColor? := some col, succeeded := true } <;>
          simp only [hdel, pure, Except.pure, Except.ok.injEq] at h ⊢ <;> exact h.symm
    | decline =>
      simp [hno, throw, throwThe, MonadExceptOf.throw] at h
    | name s =>
      simp only [hno, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : Color.all.find? (fun d => d.englishName.toLower == s.trimAscii.toString.toLower) with
      | none =>
        simp only [hf] at h
        cases h
      | some col =>
        simp only [hf] at h
        have hlow : s.trimAscii.toString.toLower = col.englishName :=
          (Color.all_find_englishName_iff _ col).mp hf
        refine ⟨col, Or.inr ⟨s, rfl, hlow⟩, ?_⟩
        unfold deliverColorChoiceResult
        cases hdel :
            (g.logMsg s!"{g.playerName p} chooses {col.englishName}").deliverStepOutcomeToInterp?
              { chosenColor? := some col, succeeded := true } <;>
          simp only [hdel, pure, Except.pure, Except.ok.injEq] at h ⊢ <;> exact h.symm
    | accept =>
      simp [hno, throw, throwThe, MonadExceptOf.throw] at h
    | objects _ =>
      simp [hno, throw, throwThe, MonadExceptOf.throw] at h
    | discard _ =>
      simp [hno, throw, throwThe, MonadExceptOf.throw] at h
  · rintro ⟨col, hkind, rfl⟩
    rcases hkind with rfl | ⟨s, rfl, hlow⟩
    · exact answerChooseOption_color_mode_valid g p none restriction? prompt addSpec hno col
    · unfold answerChooseOptionBasic deliverColorChoiceResult
      have hf : Color.all.find? (fun d => d.englishName.toLower == s.trimAscii.toString.toLower) = some col := by
        rw [hlow]
        exact Color.all_find_englishName col
      simp only [Nat.not_lt_zero, ↓reduceIte, hno, Bool.and_false, Bool.false_eq_true, hf]
      cases hdel :
          (g.logMsg s!"{g.playerName p} chooses {col.englishName}").deliverStepOutcomeToInterp?
            { chosenColor? := some col, succeeded := true } <;> rfl

/-- CR 105.4: Non-mode/non-name `ChoiceAnswer` constructors (`.accept`, `.objects`,
`.discard`, `.decline`) are all rejected on a color-choice prompt
(`allowColorless = false`). -/
theorem answerChooseOptionBasic_color_other_answer_error (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (ids : Array ObjectId) (id : ObjectId) :
    g.answerChooseOptionBasic p (.color 0 restriction? prompt addSpec) .accept =
      .error "Choose a color (mode 0-4 or color name)" ∧
    g.answerChooseOptionBasic p (.color 0 restriction? prompt addSpec) (.objects ids) =
      .error "Choose a color (mode 0-4 or color name)" ∧
    g.answerChooseOptionBasic p (.color 0 restriction? prompt addSpec) (.discard id) =
      .error "Choose a color (mode 0-4 or color name)" ∧
    g.answerChooseOptionBasic p (.color 0 restriction? prompt addSpec) .decline =
      .error "Choose a color (mode 0-4 or color name)" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (unfold answerChooseOptionBasic; simp [hno, throw, throwThe, MonadExceptOf.throw])

/-- CR 105.4: Any accepted `answerChooseOption` answer on a color-choice prompt
(`allowColorless = false`) must select one of the five colors. -/
theorem answerChooseOption_color_ok_implies_five_color (g g' : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (answer : ChoiceAnswer)
    (hok : g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec) answer = .ok g') :
    ∃ col : Color,
      (answer = .mode col.wubrgIndex ∨
        ∃ s : String, answer = .name s ∧ s.trimAscii.toString.toLower = col.englishName) ∧
      g' = deliverColorChoiceResult g p col :=
  (answerChooseOptionBasic_color_ok_iff g g' p restriction? prompt addSpec hno answer).mp hok

/-- CR 105.4: Only the prompted player `q` may answer a pending resolution color choice. -/
theorem answerResolutionChoice_color_wrong_player_error (g : Game) (p q : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (answer : ChoiceAnswer)
    (hpending : g.pending = .resolutionChoice q (.chooseOption (.color 0 restriction? prompt addSpec)))
    (hne : p ≠ q) :
    g.answerResolutionChoice p answer = .error s!"Only {g.playerName q} may choose" := by
  have hpne : (p != q) = true := by
    cases p with | mk a =>
    cases q with | mk b =>
    have hab : a ≠ b := fun h => hne (congrArg PlayerId.mk h)
    change (!(a == b)) = true
    simp [hab]
  unfold answerResolutionChoice
  rw [hpending]
  simp [hpne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- CR 105.4: Any accepted `answerResolutionChoice` answer on a pending color-choice
prompt (`allowColorless = false`) must select one of the five colors (never
colorless or multicolored). -/
theorem answerResolutionChoice_color_ok_implies_five_color (g g' : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (answer : ChoiceAnswer)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec)))
    (hok : g.answerResolutionChoice p answer = .ok g') :
    ∃ col : Color,
      answer = .mode col.wubrgIndex ∨
        ∃ s : String, answer = .name s ∧ s.trimAscii.toString.toLower = col.englishName := by
  unfold answerResolutionChoice at hok
  rw [hpending] at hok
  have hpne : (p != p) = false := by
    cases p with | mk n => change (!(n == n)) = false; simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte] at hok
  obtain ⟨g1, hok1, _⟩ := withFreshTaskScopeM_ok_elim_cc g g' _ hok
  obtain ⟨col, hkind, _⟩ :=
    answerChooseOption_color_ok_implies_five_color _ g1 p _ restriction? prompt addSpec hno answer hok1
  exact ⟨col, hkind⟩

/-- CR 105.4: Accepting (`Action.accept`) a color-choice prompt (`allowColorless = false`)
is rejected through `applyActionFor`. -/
theorem applyActionFor_accept_color_error (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.applyActionFor p .accept = .error "Choose a color (mode 0-4 or color name)" := by
  unfold applyActionFor
  rw [hpending]
  unfold answerResolutionChoice
  rw [hpending]
  have hpne : (p != p) = false := by
    cases p with | mk n => change (!(n == n)) = false; simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte]
  exact withFreshTaskScopeM_error_cc g _ _
    (answerChooseOptionBasic_color_other_answer_error _ p restriction? prompt addSpec hno #[] ⟨0⟩).1

/-- CR 105.4: Case variants of `"colorless"` and `"multicolored"` are all rejected by
`applyActionFor` on a color-choice prompt (`allowColorless = false`). -/
theorem applyActionFor_chooseName_color_variants_error (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.applyActionFor p (.chooseName "Colorless") = .error "Choose a color" ∧
    g.applyActionFor p (.chooseName "COLORLESS") = .error "Choose a color" ∧
    g.applyActionFor p (.chooseName "Multicolored") = .error "Choose a color" ∧
    g.applyActionFor p (.chooseName "MULTICOLORED") = .error "Choose a color" := by
  have mkErr : ∀ s : String,
      Color.all.find? (fun d => d.englishName.toLower == s.trimAscii.toString.toLower) = none →
      g.applyActionFor p (.chooseName s) = .error "Choose a color" := by
    intro s hnone
    unfold applyActionFor
    rw [hpending]
    unfold answerResolutionChoice
    rw [hpending]
    have hpne : (p != p) = false := by
      cases p with | mk n => change (!(n == n)) = false; simp
    simp only [hpne, Bool.false_eq_true, ↓reduceIte]
    exact withFreshTaskScopeM_error_cc g "Choose a color" _
      (answerChooseOption_color_name_rejects_noncolor _ p _ restriction? prompt addSpec hno s hnone)
  have hc := Color.all_find_colorless_variants_none
  have hm := Color.all_find_multicolored_variants_none
  exact ⟨mkErr _ hc.2.1, mkErr _ hc.2.2, mkErr _ hm.2.1, mkErr _ hm.2.2⟩

/-- CR 105.4: On a pending color-choice prompt (`allowColorless = false`), any
`Action.chooseMode` or `Action.chooseName` accepted by `applyActionFor` must select
one of the five colors (by index `0`..`4` or normalized color name). -/
theorem applyActionFor_color_ok_implies_mode_or_name (g g' : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    (∀ idx, g.applyActionFor p (.chooseMode idx) = .ok g' →
      ∃ col : Color, idx = col.wubrgIndex ∧ idx < 5) ∧
    (∀ s, g.applyActionFor p (.chooseName s) = .ok g' →
      ∃ col : Color, s.trimAscii.toString.toLower = col.englishName ∧
        s.trimAscii.toString.toLower ≠ "colorless" ∧
        s.trimAscii.toString.toLower ≠ "multicolored") := by
  constructor
  · intro idx hok
    unfold applyActionFor at hok
    rw [hpending] at hok
    obtain ⟨col, hkind⟩ :=
      answerResolutionChoice_color_ok_implies_five_color g g' p restriction? prompt addSpec hno
        (.mode idx) hpending hok
    rcases hkind with hm | ⟨_, hne, _⟩
    · injection hm with hidx
      refine ⟨col, hidx, ?_⟩
      rw [hidx]
      cases col <;> decide
    · cases hne
  · intro s hok
    unfold applyActionFor at hok
    rw [hpending] at hok
    obtain ⟨col, hkind⟩ :=
      answerResolutionChoice_color_ok_implies_five_color g g' p restriction? prompt addSpec hno
        (.name s) hpending hok
    rcases hkind with hne | ⟨s', hseq, hlow⟩
    · cases hne
    · injection hseq with hs
      subst hs
      exact ⟨col, hlow, by rw [hlow]; exact Color.englishName_ne_colorless col,
        by rw [hlow]; exact Color.englishName_ne_multicolored col⟩

/-- CR 105.4: Through top-level `Game.applyAction`, any `Action.chooseMode` or
`Action.chooseName` accepted on a pending color-choice prompt (`allowColorless = false`)
must select one of the five colors (never `"colorless"`, `"multicolored"`, or `idx ≥ 5`). -/
theorem applyAction_color_ok_implies_five_color (g g' : Game) (caller q : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (hover : g.over = false)
    (hpending : g.pending = .resolutionChoice q (.chooseOption (.color 0 restriction? prompt addSpec)))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    (∀ idx, g.applyAction caller (.chooseMode idx) = .ok g' →
      ∃ col : Color, idx = col.wubrgIndex ∧ idx < 5) ∧
    (∀ s, g.applyAction caller (.chooseName s) = .ok g' →
      ∃ col : Color, s.trimAscii.toString.toLower = col.englishName ∧
        s.trimAscii.toString.toLower ≠ "colorless" ∧
        s.trimAscii.toString.toLower ≠ "multicolored") := by
  have hraw : g.rawActor = some q := by
    unfold rawActor
    simp [hover, hpending, hlive]
  constructor
  · intro idx hok
    unfold applyAction at hok
    simp only [hover, Bool.false_eq_true, ↓reduceIte, hraw, hdec,
      bind, Except.bind] at hok
    exact (applyActionFor_color_ok_implies_mode_or_name g g' q restriction? prompt addSpec hno hpending).1 idx hok
  · intro s hok
    unfold applyAction at hok
    simp only [hover, Bool.false_eq_true, ↓reduceIte, hraw, hdec,
      bind, Except.bind] at hok
    exact (applyActionFor_color_ok_implies_mode_or_name g g' q restriction? prompt addSpec hno hpending).2 s hok

/-- CR 105.4: Default / AI resolution-choice selection (`defaultChoiceAction`) on a
color-choice prompt (`manaLeft = 0`) always selects `.chooseMode 0` (`.white`, one
of the five colors). -/
theorem defaultChoiceAction_color_zero_eq_mode_zero (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (forAgent : Bool) :
    g.defaultChoiceAction p (.chooseOption (.color 0 restriction? prompt addSpec)) forAgent =
      .chooseMode 0 := rfl

/-! #### CR 101.1 Explicit Card-Text Contrast (`allowColorless = true`, e.g. *Giver of Runes*) -/

/-- Post-choice state produced when explicit card text (`allowColorless = true`,
e.g., *Giver of Runes*, CR 101.1) permits choosing colorless, delivering
`chosenColor? := none` (never creating a sixth `Color`). -/
def deliverColorlessChoiceResult (g : Game) (p : PlayerId) : Game :=
  let g1 := g.logMsg s!"{g.playerName p} chooses colorless"
  match g1.deliverStepOutcomeToInterp? { chosenColor? := none, succeeded := true } with
  | some g' => g'.finishResolutionChoice
  | none => g1.finishResolutionChoice

/-- CR 105.4 / 101.1: When explicit card text sets `allowColorless = true`, `.mode 5`
delivers `chosenColor? := none` (colorless is represented as absence of color, not a
sixth color). -/
theorem answerChooseOption_colorOrColorless_mode_five_ok (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hallow : addSpec.allowColorless = true) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec) (.mode 5) =
      .ok (deliverColorlessChoiceResult g p) := by
  unfold answerChooseOption answerChooseOptionBasic deliverColorlessChoiceResult
  simp only [Nat.not_lt_zero, ↓reduceIte, hallow, beq_self_eq_true, Bool.and_true]
  cases hdel :
      (g.logMsg s!"{g.playerName p} chooses colorless").deliverStepOutcomeToInterp?
        { chosenColor? := none, succeeded := true } <;> rfl

/-- CR 105.4 / 101.1: When explicit card text sets `allowColorless = true`, `.decline`
chooses colorless (`chosenColor? := none`). -/
theorem answerChooseOption_colorOrColorless_decline_ok (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hallow : addSpec.allowColorless = true) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec) .decline =
      .ok (deliverColorlessChoiceResult g p) := by
  unfold answerChooseOption answerChooseOptionBasic deliverColorlessChoiceResult
  simp only [Nat.not_lt_zero, ↓reduceIte, hallow]
  cases hdel :
      (g.logMsg s!"{g.playerName p} chooses colorless").deliverStepOutcomeToInterp?
        { chosenColor? := none, succeeded := true } <;> rfl

/-- CR 105.4 / 101.1: When explicit card text sets `allowColorless = true`,
`.name "colorless"` chooses colorless (`chosenColor? := none`). -/
theorem answerChooseOption_colorOrColorless_name_colorless_ok (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hallow : addSpec.allowColorless = true) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec) (.name "colorless") =
      .ok (deliverColorlessChoiceResult g p) := by
  unfold answerChooseOption answerChooseOptionBasic deliverColorlessChoiceResult
  have hlow : "colorless".trimAscii.toString.toLower = "colorless" :=
    trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
  simp only [Nat.not_lt_zero, ↓reduceIte, hallow, hlow, beq_self_eq_true, Bool.and_true]
  cases hdel :
      (g.logMsg s!"{g.playerName p} chooses colorless").deliverStepOutcomeToInterp?
        { chosenColor? := none, succeeded := true } <;> rfl

/-- CR 105.4 / 101.1: Even when explicit card text sets `allowColorless = true`,
`"multicolored"` is STILL rejected because multicolored is never a color. -/
theorem answerChooseOption_colorOrColorless_name_multicolored_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hallow : addSpec.allowColorless = true) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec) (.name "multicolored") =
      .error "Choose a color" := by
  unfold answerChooseOption answerChooseOptionBasic
  have hlow : "multicolored".trimAscii.copy.toLower = "multicolored" :=
    trimAscii_copy_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
  have hne : ("multicolored" == "colorless") = false := by decide
  simp [hallow, hlow, hne, Color.all_find_multicolored_none, throw, throwThe, MonadExceptOf.throw]

/-- CR 105.4 / 101.1: Even when `allowColorless = true`, any mode index `idx ≥ 6`
is rejected. -/
theorem answerChooseOption_colorOrColorless_mode_ge_six_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hallow : addSpec.allowColorless = true) {idx : Nat} (hge : 6 ≤ idx) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec) (.mode idx) =
      .error "Choose white, blue, black, red, green (0-4), or colorless (5 / decline)" := by
  unfold answerChooseOption answerChooseOptionBasic
  have hne5 : (idx == 5) = false := beq_false_of_ne (by omega)
  have hnone : Color.all[idx]? = none := Color.all_getElem?_ge_five_none (by omega)
  simp [hallow, hne5, hnone, throw, throwThe, MonadExceptOf.throw]

end Game

/-! ### Section 3: Mana-Production Color Choices (`ManaOutput`, `OptionChoiceKind.color` with `manaLeft > 0`, `execAddManaLoop`, `execPlayer`) -/

private theorem anyColorMana_contains_colored_cc (c : Color) :
    anyColorMana.contains (.colored c) = true := by
  rw [anyColorMana_eq_cc, array_contains_eq_any_cc, ← Array.any_toList]
  cases c <;> decide

private theorem anyColorMana_contains_colorless_cc :
    anyColorMana.contains .colorless = false := by
  rw [anyColorMana_eq_cc, array_contains_eq_any_cc, ← Array.any_toList]
  decide

private theorem anyColorMana_isEmpty_cc : anyColorMana.isEmpty = false := by
  rw [anyColorMana_eq_cc]; rfl

private theorem anyColorMana_size_cc : anyColorMana.size = 5 := by
  rw [anyColorMana_eq_cc]; rfl

namespace ManaOutput

/-- CR 105.4 / 106.1: `ManaOutput.oneOf anyColorMana n` accepts every colored
`ManaType.colored c` and yields `n` mana of color `c`. -/
theorem withType_oneOf_anyColorMana_colored (n : Nat) (c : Color) :
    (ManaOutput.oneOf anyColorMana n).withType (.colored c) =
      some (Array.replicate n (.colored c)) := by
  unfold withType
  simp [anyColorMana_contains_colored_cc c]

/-- CR 105.4 / 106.1: `ManaOutput.oneOf anyColorMana n` rejects `.colorless`
("mana of any color" never allows choosing colorless). -/
theorem withType_oneOf_anyColorMana_colorless_none (n : Nat) :
    (ManaOutput.oneOf anyColorMana n).withType .colorless = none := by
  unfold withType
  simp [anyColorMana_contains_colorless_cc]

/-- CR 105.4 / 106.1: `ManaOutput.combination anyColorMana n` accepts every colored
`ManaType.colored c`. -/
theorem withType_combination_anyColorMana_colored (n : Nat) (c : Color) :
    (ManaOutput.combination anyColorMana n).withType (.colored c) =
      some (Array.replicate n (.colored c)) := by
  unfold withType
  simp [anyColorMana_contains_colored_cc c]

/-- CR 105.4 / 106.1: `ManaOutput.combination anyColorMana n` rejects `.colorless`. -/
theorem withType_combination_anyColorMana_colorless_none (n : Nat) :
    (ManaOutput.combination anyColorMana n).withType .colorless = none := by
  unfold withType
  simp [anyColorMana_contains_colorless_cc]

/-- CR 105.4 / 106.1: `ManaOutput.colorAmong allowed false` rejects `.colorless`
when queried via `withType`. -/
theorem withType_colorAmong_color_only_colorless_none (allowed : Array ManaType) :
    (ManaOutput.colorAmong allowed false).withType .colorless = none := rfl

/-- CR 105.4 / 106.1: `ManaOutput.colorAmong allowed false` accepts any colored
mana type `.colored c` via `withType` (producing `#[.colored c]` when allowed and
`#[]` when absent per CR 106.1). -/
theorem withType_colorAmong_color_only_colored (allowed : Array ManaType) (c : Color) :
    (ManaOutput.colorAmong allowed false).withType (.colored c) =
      some (if allowed.contains (.colored c) then #[.colored c] else #[]) := rfl

/-- CR 105.4 / 106.1: No mana tuple allowed by `ManaOutput.oneOf anyColorMana n` can
contain `.colorless`. -/
theorem allows_oneOf_anyColorMana_no_colorless (n : Nat) (mana : Array ManaType)
    (h : (ManaOutput.oneOf anyColorMana n).allows mana = true) :
    ManaType.colorless ∉ mana.toList := by
  unfold allows at h
  simp only [Bool.and_eq_true] at h
  intro hmem
  obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hmem)
  have h0 : 0 < mana.size := by omega
  have hget0 : mana[0]? = some mana[0] := Array.getElem?_eq_getElem h0
  rw [hget0] at h
  have h2 := h.2
  simp only [Bool.and_eq_true, Array.all_eq_true] at h2
  have hEq0 : mana[i] == mana[0] := h2.2 i hi
  have hEq : mana[i] = mana[0] := (manaType_beq_iff_cc _ _).mp hEq0
  have h0c : mana[0] = .colorless := hEq.symm.trans hget
  rw [h0c, anyColorMana_contains_colorless_cc] at h2
  exact Bool.noConfusion h2.1

/-- CR 105.4 / 106.1: No mana tuple allowed by `ManaOutput.combination anyColorMana n`
can contain `.colorless`. -/
theorem allows_combination_anyColorMana_no_colorless (n : Nat) (mana : Array ManaType)
    (h : (ManaOutput.combination anyColorMana n).allows mana = true) :
    ManaType.colorless ∉ mana.toList := by
  unfold allows at h
  simp only [Bool.and_eq_true, Array.all_eq_true] at h
  intro hmem
  obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hmem)
  have hc := h.2 i hi
  rw [hget, anyColorMana_contains_colorless_cc] at hc
  exact Bool.noConfusion hc

private theorem foldl_push_unique_colored_only_cc (xs : List ManaType) (acc : Array ManaType)
    (hacc : ∀ t ∈ acc.toList, t ≠ .colorless)
    (hxs : ∀ t ∈ xs, t ≠ .colorless) :
    ∀ t ∈ (xs.foldl (fun a x => if a.contains x then a else a.push x) acc).toList,
      t ≠ .colorless := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · split
      · exact hacc
      · intro t ht
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact hacc t ht
        · exact hxs t List.mem_cons_self
    · intro t ht
      exact hxs t (List.mem_cons_of_mem _ ht)

/-- CR 105.4 / 106.1: Every producible mana type of
`ManaOutput.colorAmong allowed false` ("one mana of any color that ...") is a
colored mana type (never `.colorless`, even if `.colorless ∈ allowed`). -/
theorem producibleTypes_colorAmong_color_only (allowed : Array ManaType)
    (t : ManaType) (ht : t ∈ (ManaOutput.colorAmong allowed false).producibleTypes.toList) :
    t ≠ .colorless := by
  unfold producibleTypes filterAmong at ht
  dsimp only at ht
  simp only [Bool.false_eq_true, ↓reduceIte] at ht
  rw [← Array.foldl_toList] at ht
  refine foldl_push_unique_colored_only_cc _ #[] (fun _ h => by cases h) ?_ t ht
  intro x hx
  rw [Array.toList_filter, List.mem_filter] at hx
  cases x with
  | colored _ => intro h; cases h
  | colorless => cases hx.2

/-- CR 105.4 / 106.1: No mana tuple allowed by `ManaOutput.colorAmong allowed false`
can contain `.colorless`. -/
theorem allows_colorAmong_color_only_no_colorless (allowed mana : Array ManaType)
    (h : (ManaOutput.colorAmong allowed false).allows mana = true) :
    ManaType.colorless ∉ mana.toList := by
  unfold allows filterAmong at h
  dsimp only at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h
  intro hmem
  rcases h with hemp | h1
  · have hsz : mana.size = 0 := by simp only [Array.isEmpty, decide_eq_true_eq] at hemp; exact hemp
    obtain ⟨i, hi, _⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hmem)
    omega
  · simp only [Bool.and_eq_true, Array.all_eq_true] at h1
    obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hmem)
    have hc := h1.2 i hi
    rw [hget, array_contains_manaType_iff_cc, Array.toList_filter, List.mem_filter] at hc
    cases hc.2

end ManaOutput

namespace Game

private theorem anyColorMana_getElem?_wubrgIndex_cc (c : Color) :
    anyColorMana[c.wubrgIndex]? = some (.colored c) := by
  rw [anyColorMana_eq_cc]
  cases c <;> rfl

private theorem anyColorMana_getElem?_ge_five_none_cc {idx : Nat} (hge : 5 ≤ idx) :
    anyColorMana[idx]? = none := by
  have hsz := anyColorMana_size_cc
  exact Array.getElem?_eq_none (by omega)

/-- CR 105.4 / 106.1: On an interactive mana-color prompt (`manaLeft > 0`) with
`addSpec.options = anyColorMana`, choosing any WUBRG mode index `0`..`4` succeeds. -/
theorem answerChooseOptionBasic_manaColor_anyColor_mode_valid (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hopts : addSpec.options = anyColorMana) (c : Color) :
    (g.answerChooseOptionBasic p (.color manaLeft restriction? prompt addSpec)
      (.mode c.wubrgIndex)).isOk = true := by
  unfold answerChooseOptionBasic
  have hneDecl : (ChoiceAnswer.mode c.wubrgIndex == .decline) = false := rfl
  have hget : addSpec.options[c.wubrgIndex]? = some (.colored c) := by
    rw [hopts]; exact anyColorMana_getElem?_wubrgIndex_cc c
  simp only [hpos, ↓reduceIte, hneDecl, Bool.false_and, Bool.false_eq_true, hget, pure, Except.pure]
  by_cases hgt : 1 < manaLeft <;> simp [hgt, Except.isOk, Except.toBool]

/-- CR 105.4 / 106.1: On an interactive mana-color prompt (`manaLeft > 0`) with
`addSpec.options = anyColorMana`, any mode index `idx ≥ 5` is rejected. -/
theorem answerChooseOptionBasic_manaColor_anyColor_mode_ge_five_error (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hopts : addSpec.options = anyColorMana)
    {idx : Nat} (hge : 5 ≤ idx) :
    g.answerChooseOptionBasic p (.color manaLeft restriction? prompt addSpec) (.mode idx) =
      .error s!"Choose a color for the mana ({prompt})" := by
  unfold answerChooseOptionBasic
  have hneDecl : (ChoiceAnswer.mode idx == .decline) = false := rfl
  have hnone : addSpec.options[idx]? = none := by
    rw [hopts]; exact anyColorMana_getElem?_ge_five_none_cc hge
  simp [hpos, hneDecl, hnone, throw, throwThe, MonadExceptOf.throw]

/-- CR 105.4 / 106.1: On an interactive mana-color prompt (`manaLeft > 0`) with
`addSpec.options = anyColorMana`, naming any of the five colors succeeds. -/
theorem answerChooseOptionBasic_manaColor_anyColor_name_valid (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hopts : addSpec.options = anyColorMana) (c : Color) :
    (g.answerChooseOptionBasic p (.color manaLeft restriction? prompt addSpec)
      (.name c.englishName)).isOk = true := by
  unfold answerChooseOptionBasic
  have hneDecl : (ChoiceAnswer.name c.englishName == .decline) = false := rfl
  have hnorm : c.englishName.trimAscii.toString.toLower = c.englishName := by
    cases c <;> exact trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
  simp only [hpos, ↓reduceIte, hneDecl, Bool.false_and, Bool.false_eq_true, pure, Except.pure]
  split
  · by_cases hgt : 1 < manaLeft <;> simp [hgt, Except.isOk, Except.toBool]
  · rename_i _ hnone
    exfalso
    cases hfind : addSpec.options.find? _ with
    | some mt => exact hnone mt hfind
    | none =>
      rw [Array.find?_eq_none] at hfind
      have hmem : ManaType.colored c ∈ addSpec.options := by
        rw [hopts]
        exact Array.mem_def.mpr (by rw [anyColorMana_eq_cc]; cases c <;> simp)
      have hbad := hfind (.colored c) hmem
      dsimp only at hbad
      rw [Color.englishName_toLower_eq, hnorm] at hbad
      simp at hbad

/-- CR 105.4 / 106.1: On any colored-only interactive mana-color prompt (`manaLeft > 0`,
`∀ t ∈ addSpec.options, t ≠ .colorless`), naming `"colorless"` is rejected. -/
theorem answerChooseOptionBasic_manaColor_coloredOnly_name_colorless_error (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec)
    (hnoC : ∀ t ∈ addSpec.options.toList, t ≠ .colorless) :
    g.answerChooseOptionBasic p (.color manaLeft restriction? prompt addSpec) (.name "colorless") =
      .error s!"Choose a color for the mana ({prompt})" := by
  unfold answerChooseOptionBasic
  have hneDecl : (ChoiceAnswer.name "colorless" == .decline) = false := rfl
  have hnorm : "colorless".trimAscii.toString.toLower = "colorless" :=
    trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
  simp only [hpos, ↓reduceIte, hneDecl, Bool.false_and, Bool.false_eq_true]
  split
  · rename_i mt hfind
    exfalso
    obtain ⟨hpred, idx, hi, hget, _⟩ := Array.find?_eq_some_iff_getElem.mp hfind
    have hmem : mt ∈ addSpec.options.toList := by
      rw [← hget]; exact Array.mem_def.mp (Array.getElem_mem hi)
    cases mt with
    | colorless => exact hnoC .colorless hmem rfl
    | colored c =>
      dsimp only at hpred
      rw [Color.englishName_toLower_eq, hnorm] at hpred
      cases c <;> cases hpred
  · rfl

/-- CR 105.4 / 106.1: On any interactive mana-color prompt (`manaLeft > 0`), naming
`"multicolored"` is rejected. -/
theorem answerChooseOptionBasic_manaColor_coloredOnly_name_multicolored_error (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) :
    g.answerChooseOptionBasic p (.color manaLeft restriction? prompt addSpec) (.name "multicolored") =
      .error s!"Choose a color for the mana ({prompt})" := by
  unfold answerChooseOptionBasic
  have hneDecl : (ChoiceAnswer.name "multicolored" == .decline) = false := rfl
  have hnorm : "multicolored".trimAscii.toString.toLower = "multicolored" :=
    trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
  simp only [hpos, ↓reduceIte, hneDecl, Bool.false_and, Bool.false_eq_true]
  split
  · rename_i mt hfind
    exfalso
    obtain ⟨hpred, _, _, _, _⟩ := Array.find?_eq_some_iff_getElem.mp hfind
    cases mt with
    | colorless =>
      dsimp only at hpred
      rw [hnorm] at hpred
      cases hpred
    | colored c =>
      dsimp only at hpred
      rw [Color.englishName_toLower_eq, hnorm] at hpred
      cases c <;> cases hpred
  · rfl

/-- CR 105.4 / 106.1: Declining a non-empty interactive mana-color prompt
(`manaLeft > 0`, `!addSpec.options.isEmpty`) is rejected. -/
theorem answerChooseOptionBasic_manaColor_nonempty_decline_error (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hne : addSpec.options.isEmpty = false) :
    g.answerChooseOptionBasic p (.color manaLeft restriction? prompt addSpec) .decline =
      .error s!"Choose a color for the mana ({prompt})" := by
  unfold answerChooseOptionBasic
  have hdecl : (ChoiceAnswer.decline == .decline) = true := rfl
  simp [hpos, hdecl, hne, throw, throwThe, MonadExceptOf.throw]

/-- CR 105.4 / 106.1: Whenever `answerChooseOptionBasic` succeeds on a non-empty,
colored-only interactive mana-color prompt (`manaLeft > 0`), the answer MUST select
a colored mana type `.colored c ∈ addSpec.options` (never `.colorless` or
`"multicolored"`). -/
theorem answerChooseOptionBasic_manaColor_coloredOnly_ok_adds_colored (g g' : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec)
    (hne : addSpec.options.isEmpty = false)
    (hnoC : ∀ t ∈ addSpec.options.toList, t ≠ .colorless)
    (answer : ChoiceAnswer)
    (hok : g.answerChooseOptionBasic p (.color manaLeft restriction? prompt addSpec) answer = .ok g') :
    ∃ c : Color, ManaType.colored c ∈ addSpec.options.toList ∧
      ((∃ idx, answer = .mode idx ∧ addSpec.options[idx]? = some (.colored c)) ∨
        (∃ s, answer = .name s ∧ s.trimAscii.toString.toLower = c.englishName)) := by
  unfold answerChooseOptionBasic at hok
  simp only [hpos, ↓reduceIte] at hok
  cases answer with
  | mode idx =>
    have hneD : (ChoiceAnswer.mode idx == .decline) = false := rfl
    simp only [hneD, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hok
    cases hget : addSpec.options[idx]? with
    | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at hok
    | some mt =>
      have hmem : mt ∈ addSpec.options.toList := by
        rw [Array.getElem?_eq_some_iff] at hget
        rcases hget with ⟨hi, rfl⟩
        exact Array.mem_def.mp (Array.getElem_mem hi)
      cases mt with
      | colorless => exact absurd rfl (hnoC .colorless hmem)
      | colored c => exact ⟨c, hmem, Or.inl ⟨idx, rfl, hget⟩⟩
  | name s =>
    have hneD : (ChoiceAnswer.name s == .decline) = false := rfl
    simp only [hneD, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hok
    split at hok
    · rename_i mt hfind
      have hspec := Array.find?_eq_some_iff_getElem.mp hfind
      rcases hspec with ⟨hpred, idx, hi, hgetEq, _⟩
      have hmem : mt ∈ addSpec.options.toList := by
        rw [← hgetEq]
        exact Array.mem_def.mp (Array.getElem_mem hi)
      cases mt with
      | colorless => exact absurd rfl (hnoC .colorless hmem)
      | colored c =>
        dsimp only at hpred
        rw [Color.englishName_toLower_eq] at hpred
        have hlow : s.trimAscii.toString.toLower = c.englishName := (beq_iff_eq.mp hpred).symm
        exact ⟨c, hmem, Or.inr ⟨s, rfl, hlow⟩⟩
    · cases hok
  | decline =>
    have hD : (ChoiceAnswer.decline == .decline) = true := rfl
    simp [hD, hne, throw, throwThe, MonadExceptOf.throw] at hok
  | accept =>
    have hneD : (ChoiceAnswer.accept == .decline) = false := rfl
    simp [hneD, throw, throwThe, MonadExceptOf.throw] at hok
  | objects ids =>
    have hneD : (ChoiceAnswer.objects ids == .decline) = false := rfl
    simp [hneD, throw, throwThe, MonadExceptOf.throw] at hok
  | discard id =>
    have hneD : (ChoiceAnswer.discard id == .decline) = false := rfl
    simp [hneD, throw, throwThe, MonadExceptOf.throw] at hok

private theorem answerResolutionChoice_manaColor_reduce_cc (g : Game) (p : PlayerId)
    (manaLeft : Nat) (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (answer : ChoiceAnswer)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color manaLeft restriction? prompt addSpec))) :
    g.answerResolutionChoice p answer =
      g.withFreshTaskScopeM (fun g0 =>
        let g1 := g0.change (.pending .none)
        g1.answerChooseOptionBasic p (.color manaLeft restriction? prompt addSpec) answer) := by
  unfold answerResolutionChoice
  rw [hpending]
  have hpne : (p != p) = false := by
    cases p with | mk n => change (!(n == n)) = false; simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- CR 105.4 / 106.1: `applyActionFor` accepts each of the five colors' WUBRG mode
indices (`0`..`4`) on an interactive `"any color"` mana-production prompt. -/
theorem applyActionFor_chooseMode_manaColor_anyColor_valid (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hopts : addSpec.options = anyColorMana) (c : Color)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color manaLeft restriction? prompt addSpec))) :
    (g.applyActionFor p (.chooseMode c.wubrgIndex)).isOk = true := by
  unfold applyActionFor
  dsimp only
  rw [hpending]
  dsimp only
  rw [answerResolutionChoice_manaColor_reduce_cc g p manaLeft restriction? prompt addSpec
    (.mode c.wubrgIndex) hpending]
  have hok := answerChooseOptionBasic_manaColor_anyColor_mode_valid
    (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none))
    p manaLeft hpos restriction? prompt addSpec hopts c
  cases hr :
      (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none)).answerChooseOptionBasic
        p (.color manaLeft restriction? prompt addSpec) (.mode c.wubrgIndex) with
  | error e => rw [hr] at hok; cases hok
  | ok g1 =>
    rw [withFreshTaskScopeM_ok_cc g g1 _ hr]
    rfl

/-- CR 105.4 / 106.1: `applyActionFor` rejects mode index `idx ≥ 5` on an interactive
`"any color"` mana-production prompt. -/
theorem applyActionFor_chooseMode_manaColor_anyColor_ge_five_error (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hopts : addSpec.options = anyColorMana)
    {idx : Nat} (hge : 5 ≤ idx)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color manaLeft restriction? prompt addSpec))) :
    g.applyActionFor p (.chooseMode idx) =
      .error s!"Choose a color for the mana ({prompt})" := by
  unfold applyActionFor
  dsimp only
  rw [hpending]
  dsimp only
  rw [answerResolutionChoice_manaColor_reduce_cc g p manaLeft restriction? prompt addSpec
    (.mode idx) hpending]
  exact withFreshTaskScopeM_error_cc g _ _
    (answerChooseOptionBasic_manaColor_anyColor_mode_ge_five_error _ p manaLeft hpos
      restriction? prompt addSpec hopts hge)

/-- CR 105.4 / 106.1: `applyActionFor` accepts each of the five English color names
on an interactive `"any color"` mana-production prompt. -/
theorem applyActionFor_chooseName_manaColor_anyColor_valid (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hopts : addSpec.options = anyColorMana) (c : Color)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color manaLeft restriction? prompt addSpec))) :
    (g.applyActionFor p (.chooseName c.englishName)).isOk = true := by
  unfold applyActionFor
  dsimp only
  rw [hpending]
  dsimp only
  rw [answerResolutionChoice_manaColor_reduce_cc g p manaLeft restriction? prompt addSpec
    (.name c.englishName) hpending]
  have hok := answerChooseOptionBasic_manaColor_anyColor_name_valid
    (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none))
    p manaLeft hpos restriction? prompt addSpec hopts c
  cases hr :
      (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none)).answerChooseOptionBasic
        p (.color manaLeft restriction? prompt addSpec) (.name c.englishName) with
  | error e => rw [hr] at hok; cases hok
  | ok g1 =>
    rw [withFreshTaskScopeM_ok_cc g g1 _ hr]
    rfl

/-- CR 105.4 / 106.1: `applyActionFor` rejects `"colorless"` on an interactive
`"any color"` mana-production prompt. -/
theorem applyActionFor_chooseName_manaColor_anyColor_colorless_error (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hopts : addSpec.options = anyColorMana)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color manaLeft restriction? prompt addSpec))) :
    g.applyActionFor p (.chooseName "colorless") =
      .error s!"Choose a color for the mana ({prompt})" := by
  unfold applyActionFor
  dsimp only
  rw [hpending]
  dsimp only
  rw [answerResolutionChoice_manaColor_reduce_cc g p manaLeft restriction? prompt addSpec
    (.name "colorless") hpending]
  have hnoC : ∀ t ∈ addSpec.options.toList, t ≠ .colorless := by
    rw [hopts]
    intro t ht
    have hmem : t ∈ (Color.all.map ManaType.colored) := ht
    rw [List.mem_map] at hmem
    rcases hmem with ⟨_, _, rfl⟩
    intro h; cases h
  exact withFreshTaskScopeM_error_cc g _ _
    (answerChooseOptionBasic_manaColor_coloredOnly_name_colorless_error _ p manaLeft hpos
      restriction? prompt addSpec hnoC)

/-- CR 105.4 / 106.1: `applyActionFor` rejects `"multicolored"` on an interactive
`"any color"` mana-production prompt. -/
theorem applyActionFor_chooseName_manaColor_anyColor_multicolored_error (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color manaLeft restriction? prompt addSpec))) :
    g.applyActionFor p (.chooseName "multicolored") =
      .error s!"Choose a color for the mana ({prompt})" := by
  unfold applyActionFor
  dsimp only
  rw [hpending]
  dsimp only
  rw [answerResolutionChoice_manaColor_reduce_cc g p manaLeft restriction? prompt addSpec
    (.name "multicolored") hpending]
  exact withFreshTaskScopeM_error_cc g _ _
    (answerChooseOptionBasic_manaColor_coloredOnly_name_multicolored_error _ p manaLeft hpos
      restriction? prompt addSpec)

/-- CR 105.4 / 106.1: `applyActionFor` rejects `.decline` on an interactive
`"any color"` mana-production prompt. -/
theorem applyActionFor_decline_manaColor_anyColor_error (g : Game) (p : PlayerId)
    (manaLeft : Nat) (hpos : 0 < manaLeft)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hopts : addSpec.options = anyColorMana)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color manaLeft restriction? prompt addSpec))) :
    g.applyActionFor p .decline =
      .error s!"Choose a color for the mana ({prompt})" := by
  unfold applyActionFor
  dsimp only
  rw [hpending]
  dsimp only
  rw [answerResolutionChoice_manaColor_reduce_cc g p manaLeft restriction? prompt addSpec
    .decline hpending]
  have hne : addSpec.options.isEmpty = false := by rw [hopts]; exact anyColorMana_isEmpty_cc
  exact withFreshTaskScopeM_error_cc g _ _
    (answerChooseOptionBasic_manaColor_nonempty_decline_error _ p manaLeft hpos
      restriction? prompt addSpec hne)

/-- CR 105.4 / 106.1: Default / AI choice on a non-empty interactive mana-color prompt
is `.chooseMode 0` (choosing the first offered color). -/
theorem defaultChoiceAction_manaColor_nonempty_eq_mode_zero (g : Game) (p : PlayerId)
    (manaLeft : Nat) (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hne : addSpec.options.isEmpty = false) (forAgent : Bool) :
    g.defaultChoiceAction p (.chooseOption (.color manaLeft restriction? prompt addSpec)) forAgent =
      .chooseMode 0 := by
  unfold defaultChoiceAction defaultChooseOptionAction
  simp [hne]

private theorem dedup_anyColorMana_cc :
    anyColorMana.foldl (fun (acc : Array ManaType) t => if acc.contains t then acc else acc.push t) #[] =
      anyColorMana := by
  rw [anyColorMana_eq_cc, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil,
    array_contains_eq_any_cc, ← Array.any_toList]
  decide

/-- CR 105.4 / 106.1: `execAddManaLoop` on a living player `p` with
`ManaOutput.oneOf anyColorMana n` (`n > 0`) opens `Pending.resolutionChoice p` with
`OptionChoiceKind.color 1` and `addSpec.options = anyColorMana`. -/
theorem execAddManaLoop_oneOf_anyColor_opens_color_prompt (g : Game) (ctx : InterpCtx)
    (p : PlayerId) (n : Nat) (mp : ManaProductionSpec) (cause : EventCause)
    (hlive : g.stillInGame p = true) (hn : 0 < n) :
    let res := execAddManaLoop g ctx #[p] (.oneOf anyColorMana n) mp cause
    ∃ rest prompt addSpec logMsg,
      res.1 = g.beginResolutionChoice p (.chooseOption (.color 1 rest prompt addSpec)) logMsg ∧
      res.1.pending = .resolutionChoice p (.chooseOption (.color 1 rest prompt addSpec)) ∧
      addSpec.options = anyColorMana ∧
      addSpec.perPick = n := by
  dsimp only
  unfold execAddManaLoop
  have hrange : List.range' ([0:(#[p] : Array PlayerId).size].start)
      ([0:(#[p] : Array PlayerId).size].size) ([0:(#[p] : Array PlayerId).size].step) = [0] := by
    simp [Std.Legacy.Range.size]
  have hneEmpty := anyColorMana_isEmpty_cc
  have hneOne : anyColorMana.size ≠ 1 := by rw [anyColorMana_size_cc]; omega
  have hget0 : (#[p] : Array PlayerId)[0]? = some p := by simp
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrange, List.forIn_cons]
  simp only [hget0, hlive, ↓reduceIte, dedup_anyColorMana_cc, hn, hneEmpty,
    Bool.not_false, Bool.and_true, hneOne, ↓reduceDIte]
  refine ⟨_, _, _, _, rfl, beginResolutionChoice_pending_cc g p _ _, rfl, rfl⟩

/-- CR 105.4 / 106.1: `execAddManaLoop` on a living player `p` with
`ManaOutput.combination anyColorMana n` (`n > 0`) opens `Pending.resolutionChoice p`
with `OptionChoiceKind.color n` and `addSpec.options = anyColorMana`. -/
theorem execAddManaLoop_combination_anyColor_opens_color_prompt (g : Game) (ctx : InterpCtx)
    (p : PlayerId) (n : Nat) (mp : ManaProductionSpec) (cause : EventCause)
    (hlive : g.stillInGame p = true) (hn : 0 < n) :
    let res := execAddManaLoop g ctx #[p] (.combination anyColorMana n) mp cause
    ∃ rest prompt addSpec,
      res.1.pending = .resolutionChoice p (.chooseOption (.color n rest prompt addSpec)) ∧
      addSpec.options = anyColorMana ∧
      addSpec.perPick = 1 := by
  dsimp only
  unfold execAddManaLoop
  have hrange : List.range' ([0:(#[p] : Array PlayerId).size].start)
      ([0:(#[p] : Array PlayerId).size].size) ([0:(#[p] : Array PlayerId).size].step) = [0] := by
    simp [Std.Legacy.Range.size]
  have hneEmpty := anyColorMana_isEmpty_cc
  have hneOne : anyColorMana.size ≠ 1 := by rw [anyColorMana_size_cc]; omega
  have hget0 : (#[p] : Array PlayerId)[0]? = some p := by simp
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrange, List.forIn_cons]
  simp only [hget0, hlive, ↓reduceIte, dedup_anyColorMana_cc, hn, hneEmpty,
    Bool.not_false, Bool.and_true, hneOne, ↓reduceDIte]
  refine ⟨_, _, _, beginResolutionChoice_pending_cc g p _ _, rfl, rfl⟩

/-- CR 105.4 / 106.1: `execAddManaLoop` on a living player `p` with
`ManaOutput.colorAmong allowed false` (when at least 2 colors are producible) opens
`Pending.resolutionChoice p (.chooseOption (.color 1 ...))` whose `addSpec.options`
contains ONLY colored mana types (never `.colorless`). -/
theorem execAddManaLoop_colorAmong_color_only_opens_colored_options (g : Game) (ctx : InterpCtx)
    (p : PlayerId) (allowed : Array ManaType) (mp : ManaProductionSpec) (cause : EventCause)
    (hlive : g.stillInGame p = true)
    (hge2 : 2 ≤ (ManaOutput.colorAmong allowed false).producibleTypes.size) :
    let res := execAddManaLoop g ctx #[p] (.colorAmong allowed false) mp cause
    ∃ rest prompt addSpec,
      res.1.pending = .resolutionChoice p (.chooseOption (.color 1 rest prompt addSpec)) ∧
      addSpec.options.isEmpty = false ∧
      (∀ t ∈ addSpec.options.toList, t ≠ .colorless) := by
  dsimp only
  unfold execAddManaLoop
  have hrange : List.range' ([0:(#[p] : Array PlayerId).size].start)
      ([0:(#[p] : Array PlayerId).size].size) ([0:(#[p] : Array PlayerId).size].step) = [0] := by
    simp [Std.Legacy.Range.size]
  have hneEmpty : (ManaOutput.colorAmong allowed false).producibleTypes.isEmpty = false := by
    simp only [Array.isEmpty, decide_eq_false_iff_not]; omega
  have hneOne : (ManaOutput.colorAmong allowed false).producibleTypes.size ≠ 1 := by omega
  have hget0 : (#[p] : Array PlayerId)[0]? = some p := by simp
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrange, List.forIn_cons]
  simp only [hget0, hlive, ↓reduceIte, hneEmpty, Bool.not_false, hneOne, ↓reduceDIte]
  refine ⟨_, _, _, beginResolutionChoice_pending_cc g p _ _, hneEmpty,
    fun t ht => ManaOutput.producibleTypes_colorAmong_color_only allowed t ht⟩

/-- CR 105.4 / 106.1: Executing `PlayerOp.addMana whoExpr mp` with
`mp.spec = .oneOf .anyColor amtExpr` on a single living player opens an interactive
five-color choice prompt with `addSpec.options = anyColorMana`. -/
theorem execPlayer_addMana_oneOf_anyColor_opens_color_prompt (g : Game) (ctx : InterpCtx)
    (whoExpr : PlayerExpr) (mp : ManaProductionSpec) (amtExpr : ValueExpr)
    (p : PlayerId) (n : Nat)
    (hspec : mp.spec = .oneOf .anyColor amtExpr)
    (hwho : EvalExpr.evalPlayer g (interpEnv g ctx) whoExpr = #[p])
    (hlive : g.stillInGame p = true)
    (hamt : (EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat = n)
    (hn : 0 < n) :
    let res := execPlayer g ctx (.addMana whoExpr mp)
    ∃ rest prompt addSpec logMsg,
      res.1 = g.beginResolutionChoice p (.chooseOption (.color 1 rest prompt addSpec)) logMsg ∧
      res.1.pending = .resolutionChoice p (.chooseOption (.color 1 rest prompt addSpec)) ∧
      addSpec.options = anyColorMana ∧
      addSpec.perPick = n := by
  have hout : g.evalManaSpec (interpEnv g ctx) mp.spec = .oneOf anyColorMana n := by
    rw [hspec]
    unfold evalManaSpec EvalExpr.evalManaSpec EvalExpr.evalManaSpecWith EvalExpr.evalManaPaletteWith
    dsimp only
    have hval : (EvalExpr.evalValueWith EvalExpr.fullOps g (interpEnv g ctx) amtExpr).toNat = n := hamt
    rw [hval]
  have hpids : apnapLivingPlayers g (EvalExpr.evalPlayer g (interpEnv g ctx) whoExpr) = #[p] := by
    rw [hwho]
    unfold apnapLivingPlayers
    have hfilt : (#[p] : Array PlayerId).filter g.stillInGame = #[p] := by
      rw [← Array.toList_inj, Array.toList_filter]
      simp [hlive]
    rw [hfilt]
    rfl
  dsimp only
  unfold execPlayer
  dsimp only
  rw [hout, hpids]
  exact execAddManaLoop_oneOf_anyColor_opens_color_prompt g ctx p n mp (interpCause g ctx) hlive hn

/-- CR 105.4 / 605.4a: When a triggered mana ability (`applyTriggeredTapForMana`)
produces `n > 0` mana of any color (`opts = anyColorMana`) for a living controller
with `g.pending = .none`, it opens `Pending.resolutionChoice trigCtrl` with
`OptionChoiceKind.color 1` and `addSpec.options = anyColorMana`. -/
theorem applyTriggeredTapForMana_anyColor_opens_color_prompt (g : Game)
    (p trigCtrl : PlayerId) (srcSnap : EventObject) (baseMana : Array ManaType)
    (trigSrcId : Option ObjectId) (n : Nat) (mp : ManaProductionSpec)
    (hover : g.over = false)
    (hlive : g.stillInGame p = true)
    (hbase : baseMana.isEmpty = false)
    (hpending : g.pending = .none)
    (htrigLive : g.stillInGame trigCtrl = true)
    (hn : 0 < n)
    (hentries : g.triggeredTapForManaEntries p srcSnap baseMana =
      #[(trigCtrl, trigSrcId, anyColorMana, n, mp)]) :
    let g' := g.applyTriggeredTapForMana p srcSnap baseMana .none
    ∃ rest prompt addSpec,
      g'.pending = .resolutionChoice trigCtrl (.chooseOption (.color 1 rest prompt addSpec)) ∧
      addSpec.options = anyColorMana ∧
      addSpec.perPick = n := by
  unfold applyTriggeredTapForMana
  have hneEmpty := anyColorMana_isEmpty_cc
  have hgt1 : 1 < anyColorMana.size := by rw [anyColorMana_size_cc]; omega
  have hpendBeq : (Pending.none == Pending.none) = true := rfl
  simp only [hover, hlive, hbase, hentries, Bool.not_true, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil,
    htrigLive, hneEmpty, hn, hgt1, hpending, hpendBeq, Bool.and_true]
  exact ⟨_, _, _, beginResolutionChoice_pending_cc g trigCtrl _ _, rfl, rfl⟩

/-! ### Section 4: As-Enters Color Choices (`AsEntersChoiceKind.color` & `AsEntersChoiceKind.colorExcept`) -/

/-- Parametric `ReplacementSpec` array for choosing one color from `cols` as `oid` enters. -/
def asEntersColorSpecsFor (cols : List Color) (oid : ObjectId) (ctrl : PlayerId) :
    Array ReplacementSpec :=
  (cols.map (mkAsEntersColorSpec oid ctrl)).toArray

/-- Parametric `ReplacementId` array offered on `Pending.chooseReplacement` for
choosing one color from `cols` as `oid` enters. -/
def asEntersColorChoicesFor (cols : List Color) (oid : ObjectId) (ctrl : PlayerId) :
    Array ReplacementId :=
  (cols.map fun col =>
    { kind := .asEntersChooseColor col, object := some oid, player := some ctrl }).toArray

/-- Parametric `ReplacementCandidate` array for choosing one color from `cols` as `oid` enters. -/
def asEntersColorCandidatesFor (cols : List Color) (oid : ObjectId) (ctrl : PlayerId) :
    Array ReplacementCandidate :=
  (asEntersColorSpecsFor cols oid ctrl).map fun s => (ReplacementOrPrevention.replacement s).toCandidate

/-- The five `ReplacementId`s offered for `"As this permanent enters, choose a color"`. -/
def asEntersColorChoices (oid : ObjectId) (ctrl : PlayerId) : Array ReplacementId :=
  asEntersColorChoicesFor Color.all oid ctrl

/-- The five `ReplacementCandidate`s collected for `"As this permanent enters, choose a color"`. -/
def asEntersColorCandidates (oid : ObjectId) (ctrl : PlayerId) : Array ReplacementCandidate :=
  asEntersColorCandidatesFor Color.all oid ctrl

/-- The four `ReplacementId`s offered for `"As this permanent enters, choose a color other than [excluded]"`. -/
def asEntersColorExceptChoices (oid : ObjectId) (ctrl : PlayerId) (excluded : Color) :
    Array ReplacementId :=
  asEntersColorChoicesFor (Color.all.filter (· != excluded)) oid ctrl

/-- The four `ReplacementCandidate`s collected for `"As this permanent enters, choose a color other than [excluded]"`. -/
def asEntersColorExceptCandidates (oid : ObjectId) (ctrl : PlayerId) (excluded : Color) :
    Array ReplacementCandidate :=
  asEntersColorCandidatesFor (Color.all.filter (· != excluded)) oid ctrl

private theorem color_replId_beq_self_cc (c : Color) (oid : ObjectId) (ctrl : PlayerId) :
    (({ kind := .asEntersChooseColor c, object := some oid, player := some ctrl } : ReplacementId) ==
     { kind := .asEntersChooseColor c, object := some oid, player := some ctrl }) = true := by
  cases oid with | mk n =>
  cases ctrl with | mk m =>
  have hk : (ReplacementEffectKind.asEntersChooseColor c ==
      ReplacementEffectKind.asEntersChooseColor c) = true := by
    cases c <;> decide
  have ho : ((some (ObjectId.mk n) : Option ObjectId) == some ⟨n⟩) = true := by
    change (n == n) = true; simp
  have hp : ((some (PlayerId.mk m) : Option PlayerId) == some ⟨m⟩) = true := by
    change (m == m) = true; simp
  change ((ReplacementEffectKind.asEntersChooseColor c ==
      ReplacementEffectKind.asEntersChooseColor c) &&
    ((some (ObjectId.mk n) == some ⟨n⟩) && (((none : Option ObjectId) == none) &&
    ((some (PlayerId.mk m) == some ⟨m⟩) && (((none : Option CounterKind) == none) &&
    (((none : Option EffectId) == none) && (0 == 0))))))) = true
  rw [hk, ho, hp]; rfl

private theorem color_replId_beq_ne_cc (a b : Color) (oid : ObjectId) (ctrl : PlayerId)
    (hne : a ≠ b) :
    (({ kind := .asEntersChooseColor a, object := some oid, player := some ctrl } : ReplacementId) ==
     { kind := .asEntersChooseColor b, object := some oid, player := some ctrl }) = false := by
  have hk : (ReplacementEffectKind.asEntersChooseColor a ==
      ReplacementEffectKind.asEntersChooseColor b) = false := by
    cases a <;> cases b <;> first | exact absurd rfl hne | decide
  change ((ReplacementEffectKind.asEntersChooseColor a ==
      ReplacementEffectKind.asEntersChooseColor b) && _) = false
  rw [hk]; rfl

private theorem color_replId_beq_symm_kind_cc (c : Color) (bk : ReplacementEffectKind) :
    (ReplacementEffectKind.asEntersChooseColor c == bk) =
      (bk == ReplacementEffectKind.asEntersChooseColor c) := by
  cases bk with
  | asEntersChooseColor d => cases c <;> cases d <;> decide
  | _ => rfl

private theorem color_replId_beq_symm_cc (c : Color) (oid : ObjectId) (ctrl : PlayerId)
    (b : ReplacementId) :
    (({ kind := .asEntersChooseColor c, object := some oid, player := some ctrl } : ReplacementId) == b) =
    (b == { kind := .asEntersChooseColor c, object := some oid, player := some ctrl }) := by
  cases b with | mk bk bo bg bp bck be bai =>
  change (ReplacementEffectKind.asEntersChooseColor c == bk &&
    ((some oid == bo) && (((none : Option ObjectId) == bg) &&
    ((some ctrl == bp) && (((none : Option CounterKind) == bck) &&
    (((none : Option EffectId) == be) && (0 == bai))))))) =
    (bk == ReplacementEffectKind.asEntersChooseColor c &&
    ((bo == some oid) && ((bg == (none : Option ObjectId)) &&
    ((bp == some ctrl) && ((bck == (none : Option CounterKind)) &&
    ((be == (none : Option EffectId)) && (bai == 0)))))))
  rw [color_replId_beq_symm_kind_cc]
  have ho : ((some oid : Option ObjectId) == bo) = (bo == some oid) := by
    cases oid with | mk n =>
    cases bo with
    | none => rfl
    | some x => cases x with | mk m => exact nat_beq_comm_cc n m
  have hg : ((none : Option ObjectId) == bg) = (bg == none) := by cases bg <;> rfl
  have hp : ((some ctrl : Option PlayerId) == bp) = (bp == some ctrl) := by
    cases ctrl with | mk n =>
    cases bp with
    | none => rfl
    | some x => cases x with | mk m => exact nat_beq_comm_cc n m
  have hck : ((none : Option CounterKind) == bck) = (bck == none) := by cases bck <;> rfl
  have he : ((none : Option EffectId) == be) = (be == none) := by cases be <;> rfl
  have hai : ((0 : Nat) == bai) = (bai == 0) := nat_beq_comm_cc 0 bai
  rw [ho, hg, hp, hck, he, hai]

private theorem replId_beq_color_false_of_ne_kind_cc (k : ReplacementEffectKind)
    (o g0 : Option ObjectId) (p : Option PlayerId) (ck : Option CounterKind)
    (e : Option EffectId) (ai : Nat) (c : Color) (oid : ObjectId) (ctrl : PlayerId)
    (hk : (k == .asEntersChooseColor c) = false) :
    (({ kind := k, object := o, grantor := g0, player := p, counterKind := ck,
        effectId := e, abilityIdx := ai } : ReplacementId) ==
      { kind := .asEntersChooseColor c, object := some oid, player := some ctrl }) = false := by
  change ((k == .asEntersChooseColor c) && _) = false
  rw [hk]; rfl

private theorem asEntersColorChoicesFor_size_cc (cols : List Color) (oid : ObjectId) (ctrl : PlayerId) :
    (asEntersColorChoicesFor cols oid ctrl).size = cols.length := by
  unfold asEntersColorChoicesFor
  simp

private theorem asEntersColorCandidatesFor_size_cc (cols : List Color) (oid : ObjectId) (ctrl : PlayerId) :
    (asEntersColorCandidatesFor cols oid ctrl).size = cols.length := by
  unfold asEntersColorCandidatesFor asEntersColorSpecsFor
  simp

private theorem asEntersColorChoicesFor_any_false_cc (cols : List Color) (oid : ObjectId)
    (ctrl : PlayerId) (f : ReplacementId → Bool)
    (hf : ∀ c ∈ cols, f { kind := .asEntersChooseColor c, object := some oid, player := some ctrl } = false) :
    (asEntersColorChoicesFor cols oid ctrl).any f = false := by
  unfold asEntersColorChoicesFor
  rw [← Array.any_toList, List.toList_toArray, List.any_map, List.any_eq_false]
  intro c hc
  exact (Bool.eq_false_iff.mp (hf c hc))

/-- CR 105.4: There are exactly five choices offered for `"As this permanent enters, choose a color"`. -/
theorem asEntersColorChoices_size (oid : ObjectId) (ctrl : PlayerId) :
    (asEntersColorChoices oid ctrl).size = 5 := by
  unfold asEntersColorChoices
  rw [asEntersColorChoicesFor_size_cc]
  exact Color.all_length

/-- CR 105.4: There are exactly four choices offered for
`"As this permanent enters, choose a color other than [excluded]"`. -/
theorem asEntersColorExceptChoices_size (oid : ObjectId) (ctrl : PlayerId) (excluded : Color) :
    (asEntersColorExceptChoices oid ctrl excluded).size = 4 := by
  unfold asEntersColorExceptChoices
  rw [asEntersColorChoicesFor_size_cc]
  exact Color.all_filter_ne_length excluded

/-- CR 105.4: The excluded color is never among `asEntersColorExceptChoices`. -/
theorem asEntersColorExceptChoices_not_contains_excluded (oid : ObjectId) (ctrl : PlayerId)
    (excluded : Color) :
    (asEntersColorExceptChoices oid ctrl excluded).contains
      { kind := .asEntersChooseColor excluded, object := some oid, player := some ctrl } = false := by
  rw [array_contains_eq_any_cc]
  apply asEntersColorChoicesFor_any_false_cc
  intro c hc
  have hne : excluded ≠ c := Ne.symm ((Color.mem_all_filter_ne_iff excluded c).mp hc)
  exact color_replId_beq_ne_cc excluded c oid ctrl hne

private theorem asEntersColorChoicesFor_contains_getElem_cc (cols : List Color) (oid : ObjectId)
    (ctrl : PlayerId) (idx : Nat) (hlt : idx < cols.length) :
    (asEntersColorChoicesFor cols oid ctrl).contains
      { kind := .asEntersChooseColor (cols[idx]'hlt), object := some oid, player := some ctrl } = true := by
  rw [array_contains_eq_any_cc, Array.any_eq_true]
  refine ⟨idx, by simpa [asEntersColorChoicesFor_size_cc] using hlt, ?_⟩
  simp only [asEntersColorChoicesFor, List.getElem_toArray, List.getElem_map]
  exact color_replId_beq_self_cc _ oid ctrl

/-- CR 105.4 / 614.5: Once `cur.status.chosenColor = some col`,
`collectEtbSelfInteractive` for `.asEntersChoose .color` emits no further color
choices (terminating the as-enters replacement loop). -/
theorem collectEtbSelfInteractive_asEntersChoose_color_alreadyChosen_noop
    (g board : Game) (cur curBf : GameObject) (ctrl : PlayerId)
    (curApplied curOrder : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (specs : Array ReplacementSpec) (col : Color)
    (hface : cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hbuddy : (board.currentKeywords curBf).contains (.simple (.playtest .buddyList)) = false)
    (hamp : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isAmplify).amplifyValues curBf = #[])
    (hchosen : cur.status.chosenColor = some col) :
    collectEtbSelfInteractive g board cur curBf ctrl #[.asEntersChoose .color] curApplied curOrder
      preBfOk originStackId? coEnteringIds specs = specs := by
  unfold collectEtbSelfInteractive
  simp only [hface, hnotBattle, hdev1, hdev2, hdev3, hriot, hunleash, hbuddy, hamp, hchosen,
    Option.isNone_some, Bool.false_and, Bool.and_false, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, Array.map_empty, Array.append_empty,
    forIn_array_toArray_id_cc, forIn_list_cons_id_cc, forIn_list_nil_id_cc, forIn_range_zero_id_cc,
    pure_bind, Id.run_pure]
  simp only [ite_self, Id.run_pure]

/-- CR 105.4 / 614.5: Once `cur.status.chosenColor = some col`,
`collectEtbSelfInteractive` for `.asEntersChoose (.colorExcept excluded)` emits no
further color choices. -/
theorem collectEtbSelfInteractive_asEntersChoose_colorExcept_alreadyChosen_noop
    (g board : Game) (cur curBf : GameObject) (ctrl : PlayerId)
    (curApplied curOrder : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (specs : Array ReplacementSpec) (excluded col : Color)
    (hface : cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hbuddy : (board.currentKeywords curBf).contains (.simple (.playtest .buddyList)) = false)
    (hamp : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isAmplify).amplifyValues curBf = #[])
    (hchosen : cur.status.chosenColor = some col) :
    collectEtbSelfInteractive g board cur curBf ctrl #[.asEntersChoose (.colorExcept excluded)] curApplied curOrder
      preBfOk originStackId? coEnteringIds specs = specs := by
  unfold collectEtbSelfInteractive
  simp only [hface, hnotBattle, hdev1, hdev2, hdev3, hriot, hunleash, hbuddy, hamp, hchosen,
    Option.isNone_some, Bool.false_and, Bool.and_false, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, Array.map_empty, Array.append_empty,
    forIn_array_toArray_id_cc, forIn_list_cons_id_cc, forIn_list_nil_id_cc, forIn_range_zero_id_cc,
    pure_bind, Id.run_pure]
  simp only [ite_self, Id.run_pure]

end Game

/-- CR 105.4 / 616.1e: Every `.asEntersChooseColor` replacement lies in tier `.other`. -/
theorem replacementKindTier_asEntersChooseColor (oid : ObjectId) (col : Color) :
    (ReplacementKind.asEntersChooseColor oid col).tier = .other := rfl

/-- CR 105.4 / 616.1e: Distinct `.asEntersChooseColor` candidates do not commute
(`replacementPairCommutes = false`), forcing an interactive player choice rather
than automatic application. -/
theorem replacementPairCommutes_asEntersChooseColor_false (oid : ObjectId) (ctrl : PlayerId)
    (c1 c2 : Color) :
    Game.replacementPairCommutes
      (.replacement (Game.mkAsEntersColorSpec oid ctrl c1))
      (.replacement (Game.mkAsEntersColorSpec oid ctrl c2)) = false := rfl

namespace Game

private theorem foldl_min_other_cc (oid : ObjectId) (ctrl : PlayerId) (xs : List Color) :
    (xs.map (fun col => (ReplacementOrPrevention.replacement (mkAsEntersColorSpec oid ctrl col)).toCandidate)).foldl
      (fun m (c : ReplacementCandidate) => min m c.tier.rank) ReplacementTier.other.rank =
      ReplacementTier.other.rank := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hstep : min ReplacementTier.other.rank
        ((ReplacementOrPrevention.replacement (mkAsEntersColorSpec oid ctrl c)).toCandidate).tier.rank =
        ReplacementTier.other.rank := rfl
    rw [hstep]
    exact ih

private theorem selectNextReplacementStep_colorFor_eq_pool_cc (g : Game)
    (cols : List Color) (oid : ObjectId) (ctrl : PlayerId) (order : Array ReplacementId)
    (hpos : 0 < cols.length) (hlive : g.stillInGame ctrl = true) :
    g.selectNextReplacementStep (asEntersColorCandidatesFor cols oid ctrl) #[] order =
      selectReplacementFromPool (asEntersColorCandidatesFor cols oid ctrl) ctrl order := by
  have htoList : (asEntersColorCandidatesFor cols oid ctrl).toList =
      cols.map (fun col => (ReplacementOrPrevention.replacement (mkAsEntersColorSpec oid ctrl col)).toCandidate) := by
    unfold asEntersColorCandidatesFor asEntersColorSpecsFor
    rw [Array.toList_map, List.toList_toArray, List.map_map]
    rfl
  have hfilter :
      (asEntersColorCandidatesFor cols oid ctrl).filter (fun c => !(#[] : Array ReplacementId).contains c.id) =
        asEntersColorCandidatesFor cols oid ctrl := by
    rw [← Array.toList_inj, Array.toList_filter, List.filter_eq_self]
    intro _ _
    rw [array_contains_eq_any_cc, ← Array.any_toList]
    rfl
  have hmin :
      (asEntersColorCandidatesFor cols oid ctrl).foldl
        (fun m (c : ReplacementCandidate) => min m c.tier.rank) 100 =
        ReplacementTier.other.rank := by
    rw [← Array.foldl_toList, htoList]
    cases cols with
    | nil => cases hpos
    | cons c0 rest =>
      simp only [List.map_cons, List.foldl_cons]
      have h0 : min 100 ((ReplacementOrPrevention.replacement (mkAsEntersColorSpec oid ctrl c0)).toCandidate).tier.rank =
          ReplacementTier.other.rank := rfl
      rw [h0]
      exact foldl_min_other_cc oid ctrl rest
  have htier :
      (asEntersColorCandidatesFor cols oid ctrl).filter
        (fun c => c.tier.rank == ReplacementTier.other.rank) =
        asEntersColorCandidatesFor cols oid ctrl := by
    rw [← Array.toList_inj, Array.toList_filter, htoList, List.filter_eq_self]
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨col, _, rfl⟩
    rfl
  have hszPos : 0 < (asEntersColorCandidatesFor cols oid ctrl).size := by
    rw [asEntersColorCandidatesFor_size_cc]; exact hpos
  have hnotEmpty : (asEntersColorCandidatesFor cols oid ctrl).isEmpty = false := by
    simp only [Array.isEmpty, asEntersColorCandidatesFor_size_cc, decide_eq_false_iff_not]
    omega
  have heffCtrl : ∀ c ∈ (asEntersColorCandidatesFor cols oid ctrl).toList, c.affectedPlayer = ctrl := by
    intro c hc
    rw [htoList, List.mem_map] at hc
    rcases hc with ⟨col, _, rfl⟩
    rfl
  have hctrlBeq : (ctrl == ctrl) = true := by
    cases ctrl with | mk n => change (n == n) = true; simp
  unfold selectNextReplacementStep
  simp only [hfilter, hmin, htier]
  cases hch : g.apnapPlayers.find? (fun p =>
      (asEntersColorCandidatesFor cols oid ctrl).any fun c =>
        (if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer) == p) with
  | none =>
    have h0 : ((asEntersColorCandidatesFor cols oid ctrl)[0]'hszPos).affectedPlayer = ctrl :=
      heffCtrl _ (Array.mem_def.mp (Array.getElem_mem hszPos))
    simp only [hszPos, ↓reduceDIte, h0, hlive, ↓reduceIte, Option.getD_none]
  | some p =>
    have hfound := Array.find?_eq_some_iff_getElem.mp hch
    have hany := hfound.1
    rw [Array.any_eq_true] at hany
    rcases hany with ⟨i, hi, hmatch⟩
    have hci : ((asEntersColorCandidatesFor cols oid ctrl)[i]'hi).affectedPlayer = ctrl :=
      heffCtrl _ (Array.mem_def.mp (Array.getElem_mem hi))
    rw [hci, hlive] at hmatch
    simp only [↓reduceIte] at hmatch
    have hpEq : ctrl = p := by
      cases ctrl with | mk n1 =>
      cases p with | mk n2 =>
      change (n1 == n2) = true at hmatch
      exact congrArg PlayerId.mk (beq_iff_eq.mp hmatch)
    subst hpEq
    have hpool :
        (asEntersColorCandidatesFor cols oid ctrl).filter (fun c =>
          (if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer) == ctrl) =
        asEntersColorCandidatesFor cols oid ctrl := by
      rw [← Array.toList_inj, Array.toList_filter, List.filter_eq_self]
      intro c hc
      rw [heffCtrl c hc, hlive]
      simpa using hctrlBeq
    simp only [hszPos, ↓reduceDIte, Option.getD_some, hpool]

/-- CR 105.4 / 616.1e: For any duplicate-free list `cols` of at least two colors
(covering both the 5 colors of `.asEntersChoose .color` and the 4 colors of
`.asEntersChoose (.colorExcept excluded)`), `selectNextReplacementStep` with empty
`order` opens `.needChoice ctrl (asEntersColorChoicesFor cols oid ctrl) #[]`. -/
theorem selectNextReplacementStep_colorFor_no_order_needChoice (g : Game)
    (cols : List Color) (oid : ObjectId) (ctrl : PlayerId)
    (hge2 : 2 ≤ cols.length) (hnodup : cols.Nodup) (hlive : g.stillInGame ctrl = true) :
    g.selectNextReplacementStep (asEntersColorCandidatesFor cols oid ctrl) #[] #[] =
      .needChoice ctrl (asEntersColorChoicesFor cols oid ctrl) #[] := by
  rw [selectNextReplacementStep_colorFor_eq_pool_cc g cols oid ctrl #[] (by omega) hlive]
  have htoList : (asEntersColorCandidatesFor cols oid ctrl).toList =
      cols.map (fun col => (ReplacementOrPrevention.replacement (mkAsEntersColorSpec oid ctrl col)).toCandidate) := by
    unfold asEntersColorCandidatesFor asEntersColorSpecsFor
    rw [Array.toList_map, List.toList_toArray, List.map_map]
    rfl
  have hlt0 : 0 < (asEntersColorCandidatesFor cols oid ctrl).size := by
    rw [asEntersColorCandidatesFor_size_cc]; omega
  have hlt1 : 1 < (asEntersColorCandidatesFor cols oid ctrl).size := by
    rw [asEntersColorCandidatesFor_size_cc]; omega
  have h0lt : 0 < cols.length := by omega
  have h1lt : 1 < cols.length := by omega
  have hc01Ne : cols[0]'h0lt ≠ cols[1]'h1lt :=
    (List.pairwise_iff_getElem.mp hnodup) 0 1 h0lt h1lt (by decide)
  have he0 : (asEntersColorCandidatesFor cols oid ctrl)[0]'hlt0 =
      (ReplacementOrPrevention.replacement (mkAsEntersColorSpec oid ctrl (cols[0]'h0lt))).toCandidate := by
    unfold asEntersColorCandidatesFor asEntersColorSpecsFor; simp
  have he1 : (asEntersColorCandidatesFor cols oid ctrl)[1]'hlt1 =
      (ReplacementOrPrevention.replacement (mkAsEntersColorSpec oid ctrl (cols[1]'h1lt))).toCandidate := by
    unfold asEntersColorCandidatesFor asEntersColorSpecsFor; simp
  unfold selectReplacementFromPool
  have hord : (#[] : Array ReplacementId).findSome?
      (fun prefId => (asEntersColorCandidatesFor cols oid ctrl).find? fun c =>
        c.id == prefId || (prefId.counterKind.isNone && c.id.counterKind.isSome && { c.id with counterKind := none } == prefId)) = none := rfl
  have hnonPrompts :
      (asEntersColorCandidatesFor cols oid ctrl).filter (fun c =>
        !(c.id.kind == .asEntersChooseCreatureTypePrompt ||
          c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
          c.id.kind == .asEntersChooseCardNamePrompt ||
          c.id.kind == .asEntersChooseAnyCardNamePrompt ||
          c.id.kind == .asEntersPayLifePrompt)) =
      asEntersColorCandidatesFor cols oid ctrl := by
    rw [← Array.toList_inj, Array.toList_filter, htoList, List.filter_eq_self]
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨_, _, rfl⟩
    rfl
  have hnotOpen :
      (asEntersColorCandidatesFor cols oid ctrl).any (fun c =>
        c.id.kind == .asEntersChooseCreatureTypePrompt ||
        c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
        c.id.kind == .asEntersChooseCardNamePrompt ||
        c.id.kind == .asEntersChooseAnyCardNamePrompt ||
        c.id.kind == .asEntersPayLifePrompt) = false := by
    rw [← Array.any_toList, htoList, List.any_map, List.any_eq_false]
    intro _ _
    dsimp only [Function.comp_apply, ReplacementOrPrevention.toCandidate, mkAsEntersColorSpec]
    exact Bool.false_ne_true
  have hnoComm :
      (asEntersColorCandidatesFor cols oid ctrl).find? (fun d =>
        (asEntersColorCandidatesFor cols oid ctrl).all (fun e =>
          d.id == e.id ||
          (!(e.id.kind == .asEntersChooseCreatureTypePrompt ||
             e.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
             e.id.kind == .asEntersChooseCardNamePrompt ||
             e.id.kind == .asEntersChooseAnyCardNamePrompt ||
             e.id.kind == .asEntersPayLifePrompt) &&
           replacementPairCommutes d.spec e.spec))) = none := by
    rw [Array.find?_eq_none]
    intro d hd
    rw [Array.all_eq_true]
    intro hall
    have hdL : d ∈ (asEntersColorCandidatesFor cols oid ctrl).toList := Array.mem_def.mp hd
    rw [htoList, List.mem_map] at hdL
    rcases hdL with ⟨dCol, _, rfl⟩
    by_cases hEq0 : dCol = cols[0]'h0lt
    · have h1 := hall 1 hlt1
      rw [he1] at h1
      rw [hEq0] at h1
      have hneq := color_replId_beq_ne_cc (cols[0]'h0lt) (cols[1]'h1lt) oid ctrl hc01Ne
      simp [hneq, ReplacementOrPrevention.toCandidate, mkAsEntersColorSpec,
        replacementPairCommutes, classifyReplKind, replClassCommutes] at h1
    · have h0' := hall 0 hlt0
      rw [he0] at h0'
      have hneq := color_replId_beq_ne_cc dCol (cols[0]'h0lt) oid ctrl hEq0
      simp [hneq, ReplacementOrPrevention.toCandidate, mkAsEntersColorSpec,
        replacementPairCommutes, classifyReplKind, replClassCommutes] at h0'
  have hnotPoolComm : poolAllCommute (asEntersColorCandidatesFor cols oid ctrl) = false := by
    have hcomm01 :
        replacementPairCommutes
          ((asEntersColorCandidatesFor cols oid ctrl)[0]'hlt0).spec
          ((asEntersColorCandidatesFor cols oid ctrl)[1]'hlt1).spec = false := by
      rw [he0, he1]; rfl
    obtain ⟨k, hk⟩ : ∃ k, (asEntersColorCandidatesFor cols oid ctrl).size = k + 2 :=
      ⟨(asEntersColorCandidatesFor cols oid ctrl).size - 2, by omega⟩
    unfold poolAllCommute
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    have hr0 : List.range' ([0:(asEntersColorCandidatesFor cols oid ctrl).size].start)
        ([0:(asEntersColorCandidatesFor cols oid ctrl).size].size)
        ([0:(asEntersColorCandidatesFor cols oid ctrl).size].step) =
        0 :: List.range' 1 (k + 1) 1 := by simp [Std.Legacy.Range.size, hk, List.range']
    have hr1 : List.range' ([1:(asEntersColorCandidatesFor cols oid ctrl).size].start)
        ([1:(asEntersColorCandidatesFor cols oid ctrl).size].size)
        ([1:(asEntersColorCandidatesFor cols oid ctrl).size].step) =
        1 :: List.range' 2 k 1 := by simp [Std.Legacy.Range.size, hk, List.range']
    simp only [hr0, List.forIn'_cons, bind, pure, Id.run]
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    simp only [hr1, List.forIn'_cons, bind, pure]
    have hnc' : replacementPairCommutes
        ((asEntersColorCandidatesFor cols oid ctrl)[0]'(by omega)).spec
        ((asEntersColorCandidatesFor cols oid ctrl)[1]'(by omega)).spec = false := hcomm01
    simp [hnc']
  have hsz : decide ((asEntersColorCandidatesFor cols oid ctrl).size ≤ 1) = false := by
    rw [asEntersColorCandidatesFor_size_cc]; exact decide_eq_false (by omega)
  have hmapId : (asEntersColorCandidatesFor cols oid ctrl).map (·.id) =
      asEntersColorChoicesFor cols oid ctrl := by
    unfold asEntersColorCandidatesFor asEntersColorSpecsFor asEntersColorChoicesFor
    rw [← Array.toList_inj, Array.toList_map, Array.toList_map, List.toList_toArray,
      List.toList_toArray, List.map_map, List.map_map]
    rfl
  simp only [hord, hnonPrompts, hnoComm, hnotOpen, hnotPoolComm, hsz, hmapId,
    Bool.not_false, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- CR 105.4 / 616.1e: With empty `order`, `selectNextReplacementStep` on the five
collected color candidates opens `.needChoice ctrl (asEntersColorChoices oid ctrl) #[]`. -/
theorem selectNextReplacementStep_color_no_order_needChoice (g : Game)
    (oid : ObjectId) (ctrl : PlayerId) (hlive : g.stillInGame ctrl = true) :
    g.selectNextReplacementStep (asEntersColorCandidates oid ctrl) #[] #[] =
      .needChoice ctrl (asEntersColorChoices oid ctrl) #[] :=
  selectNextReplacementStep_colorFor_no_order_needChoice g Color.all oid ctrl
    (by decide) Color.all_nodup hlive

/-- CR 105.4 / 616.1e: With empty `order`, `selectNextReplacementStep` on the four
non-excluded color candidates opens
`.needChoice ctrl (asEntersColorExceptChoices oid ctrl excluded) #[]`. -/
theorem selectNextReplacementStep_colorExcept_no_order_needChoice (g : Game)
    (oid : ObjectId) (ctrl : PlayerId) (excluded : Color) (hlive : g.stillInGame ctrl = true) :
    g.selectNextReplacementStep (asEntersColorExceptCandidates oid ctrl excluded) #[] #[] =
      .needChoice ctrl (asEntersColorExceptChoices oid ctrl excluded) #[] :=
  selectNextReplacementStep_colorFor_no_order_needChoice g (Color.all.filter (· != excluded))
    oid ctrl (by rw [Color.all_filter_ne_length]; omega) (Color.all_filter_ne_nodup excluded) hlive

/-- CR 105.4 / 616.1e: When `order = #[chosenId]` carries the `idx`-th offered color
from duplicate-free `cols`, `selectNextReplacementStep` selects that exact color
candidate and consumes `chosenId` from `order`. -/
theorem selectNextReplacementStep_colorFor_with_order_chosen (g : Game)
    (cols : List Color) (oid : ObjectId) (ctrl : PlayerId) (idx : Nat)
    (hlt : idx < cols.length) (hnodup : cols.Nodup) (hlive : g.stillInGame ctrl = true) :
    let hltC : idx < (asEntersColorCandidatesFor cols oid ctrl).size := by
      simpa [asEntersColorCandidatesFor_size_cc] using hlt
    let chosenCand := (asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC
    g.selectNextReplacementStep (asEntersColorCandidatesFor cols oid ctrl) #[] #[chosenCand.id] =
      .chosen chosenCand #[] := by
  dsimp only
  rw [selectNextReplacementStep_colorFor_eq_pool_cc g cols oid ctrl _ (by omega) hlive]
  have hltC : idx < (asEntersColorCandidatesFor cols oid ctrl).size := by
    simpa [asEntersColorCandidatesFor_size_cc] using hlt
  have hcandEq : ∀ (i : Nat) (hi : i < cols.length),
      (asEntersColorCandidatesFor cols oid ctrl)[i]'(by simpa [asEntersColorCandidatesFor_size_cc] using hi) =
        (ReplacementOrPrevention.replacement (mkAsEntersColorSpec oid ctrl (cols[i]'hi))).toCandidate := by
    intro i hi
    unfold asEntersColorCandidatesFor asEntersColorSpecsFor
    simp
  have hselfBeq :
      (((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC).id ==
       ((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC).id) = true := by
    rw [hcandEq idx hlt]
    exact color_replId_beq_self_cc _ oid ctrl
  have hfindCand :
      (asEntersColorCandidatesFor cols oid ctrl).find? (fun c =>
        c.id == ((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC).id ||
        ((((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC).id.counterKind.isNone &&
          c.id.counterKind.isSome) &&
          { c.id with counterKind := none } == ((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC).id)) =
      some ((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC) := by
    rw [Array.find?_eq_some_iff_getElem]
    refine ⟨by simp [hselfBeq], idx, hltC, rfl, ?_⟩
    intro j hji
    have hjL : j < cols.length := by omega
    rw [hcandEq j hjL, hcandEq idx hlt]
    have hneCol : cols[j]'hjL ≠ cols[idx]'hlt :=
      (List.pairwise_iff_getElem.mp hnodup) j idx hjL hlt hji
    have hbf := color_replId_beq_ne_cc _ _ oid ctrl hneCol
    simp [ReplacementOrPrevention.toCandidate, mkAsEntersColorSpec, hbf]
  unfold selectReplacementFromPool
  have hfindSome :
      (#[((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC).id]).findSome?
        (fun prefId => (asEntersColorCandidatesFor cols oid ctrl).find? fun c =>
          c.id == prefId || (prefId.counterKind.isNone && c.id.counterKind.isSome && { c.id with counterKind := none } == prefId)) =
      some ((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC) := by
    rw [← Array.findSome?_toList]
    simp [hfindCand]
  have hfindIdx :
      (#[((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC).id]).findIdx?
        (fun prefId =>
          ((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC).id == prefId ||
          (prefId.counterKind.isNone &&
           ((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC).id.counterKind.isSome &&
           { ((asEntersColorCandidatesFor cols oid ctrl)[idx]'hltC).id with counterKind := none } == prefId)) =
      some 0 := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    exact ⟨by simp, by simp [hselfBeq], fun j hj => by omega⟩
  simp only [hfindSome]
  split
  · rename_i i' hi'
    rw [hfindIdx] at hi'
    cases hi'
    simp
  · rename_i hnone
    rw [hfindIdx] at hnone
    cases hnone

/-- CR 105.4 / 614.1c / 616.1e: Running `runReplacementLoop` on
`collectEtbSelfInteractive` + `applyEtbCandidateChoice` for `"As this permanent enters,
choose a color"` with empty `order` pauses with
`choice? = some (ctrl, asEntersColorChoices st0.cur.id ctrl)`. -/
theorem runReplacementLoop_color_no_order_needChoice
    (g board : Game) (st0 : EtbLoopState) (curBf : GameObject) (ctrl : PlayerId)
    (preBfOk : GameObject → Bool) (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (hlive : g.stillInGame ctrl = true)
    (hface : st0.cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hunchosen : st0.cur.status.chosenColor = none) :
    let res := g.runReplacementLoop st0
      (fun st curApplied curOrder =>
        (st, (collectEtbSelfInteractive g board st.cur curBf ctrl #[.asEntersChoose .color]
          curApplied curOrder preBfOk originStackId? coEnteringIds #[]).map fun s =>
            ((ReplacementOrPrevention.replacement s).toCandidate, s)))
      (fun st _ spec => applyEtbCandidateChoice st spec.kind)
      (applied := #[]) (order := #[])
    res.choice? = some (ctrl, asEntersColorChoices st0.cur.id ctrl) := by
  unfold runReplacementLoop runReplacementLoopGo
  dsimp only
  rw [collectEtbSelfInteractive_asEntersChoose_color g board st0.cur curBf ctrl #[]
    preBfOk originStackId? coEnteringIds #[] hface hnotBattle hdev1 hdev2 hdev3 hriot hunleash hunchosen,
    Array.empty_append]
  have hmap :
      (((Color.all.map (mkAsEntersColorSpec st0.cur.id ctrl)).toArray).map fun s =>
        ((ReplacementOrPrevention.replacement s).toCandidate, s)).map Prod.fst =
      asEntersColorCandidates st0.cur.id ctrl := by
    unfold asEntersColorCandidates asEntersColorCandidatesFor asEntersColorSpecsFor
    rw [Array.map_map]
    rfl
  rw [hmap, selectNextReplacementStep_color_no_order_needChoice g st0.cur.id ctrl hlive]

/-- CR 105.4 / 614.1c / 616.1e: Running `runReplacementLoop` on
`collectEtbSelfInteractive` + `applyEtbCandidateChoice` for `"As this permanent enters,
choose a color"` with `order = #[chosenId]` (`idx < 5`) applies the `idx`-th color
`col = Color.all[idx]`, clears `choice?`, and sets `chosenColor = some col`. -/
theorem runReplacementLoop_color_with_order_applies_color
    (g board : Game) (st0 : EtbLoopState) (curBf : GameObject) (ctrl : PlayerId)
    (preBfOk : GameObject → Bool) (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (idx : Nat) (hlt : idx < 5)
    (hlive : g.stillInGame ctrl = true)
    (hface : st0.cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hbuddy : (board.currentKeywords curBf).contains (.simple (.playtest .buddyList)) = false)
    (hamp : (mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isAmplify).amplifyValues curBf = #[])
    (hunchosen : st0.cur.status.chosenColor = none) :
    let col := Color.all[idx]'(by simpa [Color.all_length] using hlt)
    let chosenId : ReplacementId :=
      { kind := .asEntersChooseColor col, object := some st0.cur.id, player := some ctrl }
    let res := g.runReplacementLoop st0
      (fun st curApplied curOrder =>
        (st, (collectEtbSelfInteractive g board st.cur curBf ctrl #[.asEntersChoose .color]
          curApplied curOrder preBfOk originStackId? coEnteringIds #[]).map fun s =>
            ((ReplacementOrPrevention.replacement s).toCandidate, s)))
      (fun st _ spec => applyEtbCandidateChoice st spec.kind)
      (applied := #[]) (order := #[chosenId])
    res.choice? = none ∧
    res.state.cur.status.chosenColor = some col := by
  have hltL : idx < Color.all.length := by simpa [Color.all_length] using hlt
  have hltC : idx < (asEntersColorCandidatesFor Color.all st0.cur.id ctrl).size := by
    simpa [asEntersColorCandidatesFor_size_cc] using hltL
  have hltS : idx < (asEntersColorSpecsFor Color.all st0.cur.id ctrl).size := by
    simpa [asEntersColorSpecsFor] using hltL
  have hcandId :
      ((asEntersColorCandidatesFor Color.all st0.cur.id ctrl)[idx]'hltC).id =
        { kind := .asEntersChooseColor (Color.all[idx]'hltL), object := some st0.cur.id, player := some ctrl } := by
    unfold asEntersColorCandidatesFor asEntersColorSpecsFor
    simp [ReplacementOrPrevention.toCandidate, mkAsEntersColorSpec]
  have hspecEq :
      (asEntersColorSpecsFor Color.all st0.cur.id ctrl)[idx]'hltS =
        mkAsEntersColorSpec st0.cur.id ctrl (Color.all[idx]'hltL) := by
    simp only [asEntersColorSpecsFor, List.getElem_toArray, List.getElem_map]
  have hfindPair :
      ((asEntersColorSpecsFor Color.all st0.cur.id ctrl).map fun s =>
        ((ReplacementOrPrevention.replacement s).toCandidate, s)).find?
          (fun (c, _) => c.id == ((asEntersColorCandidatesFor Color.all st0.cur.id ctrl)[idx]'hltC).id) =
      some ((asEntersColorCandidatesFor Color.all st0.cur.id ctrl)[idx]'hltC,
            (asEntersColorSpecsFor Color.all st0.cur.id ctrl)[idx]'hltS) := by
    rw [Array.find?_eq_some_iff_getElem]
    refine ⟨?_, idx, by simpa [asEntersColorSpecsFor] using hltL, ?_, ?_⟩
    · simp only [hcandId]
      exact color_replId_beq_self_cc _ st0.cur.id ctrl
    · simp only [asEntersColorCandidatesFor, Array.getElem_map]
    · intro j hji
      have hjL : j < Color.all.length := by omega
      have hneCol : Color.all[j]'hjL ≠ Color.all[idx]'hltL :=
        (List.pairwise_iff_getElem.mp Color.all_nodup) j idx hjL hltL hji
      simp only [Array.getElem_map, asEntersColorSpecsFor, List.getElem_toArray, List.getElem_map,
        hcandId, ReplacementOrPrevention.toCandidate, mkAsEntersColorSpec]
      rw [color_replId_beq_ne_cc _ _ st0.cur.id ctrl hneCol]
      rfl
  have hmap :
      ((asEntersColorSpecsFor Color.all st0.cur.id ctrl).map fun s =>
        ((ReplacementOrPrevention.replacement s).toCandidate, s)).map Prod.fst =
      asEntersColorCandidatesFor Color.all st0.cur.id ctrl := by
    unfold asEntersColorCandidatesFor
    rw [Array.map_map]
    rfl
  dsimp only
  unfold runReplacementLoop
  rw [runReplacementLoopGo]
  dsimp only
  rw [collectEtbSelfInteractive_asEntersChoose_color g board st0.cur curBf ctrl
    #[{ kind := .asEntersChooseColor (Color.all[idx]'hltL), object := some st0.cur.id, player := some ctrl }]
    preBfOk originStackId? coEnteringIds #[] hface hnotBattle hdev1 hdev2 hdev3 hriot hunleash hunchosen,
    Array.empty_append]
  rw [show (Color.all.map (mkAsEntersColorSpec st0.cur.id ctrl)).toArray =
      asEntersColorSpecsFor Color.all st0.cur.id ctrl from rfl]
  rw [hmap, ← hcandId]
  rw [selectNextReplacementStep_colorFor_with_order_chosen g Color.all st0.cur.id ctrl idx hltL Color.all_nodup hlive]
  dsimp only
  rw [hfindPair]
  dsimp only
  rw [hspecEq]
  dsimp only [mkAsEntersColorSpec]
  have hstep2 : ∀ app : Array ReplacementId,
      collectEtbSelfInteractive g board
        (applyEtbCandidateChoice st0 (.asEntersChooseColor st0.cur.id (Color.all[idx]'hltL))).1.cur
        curBf ctrl #[.asEntersChoose .color] app #[] preBfOk originStackId? coEnteringIds #[] = #[] :=
    fun app => collectEtbSelfInteractive_asEntersChoose_color_alreadyChosen_noop g board _ curBf ctrl
      app #[] preBfOk originStackId? coEnteringIds #[] (Color.all[idx]'hltL)
      hface hnotBattle hdev1 hdev2 hdev3 hriot hunleash hbuddy hamp rfl
  have hselEmpty : ∀ (app : Array ReplacementId),
      g.selectNextReplacementStep (#[] : Array ReplacementCandidate) app #[] = .none := by
    intro app; unfold selectNextReplacementStep; simp
  simp only [show (applyEtbCandidateChoice st0 (.asEntersChooseColor st0.cur.id (Color.all[idx]'hltL))).2.2 = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [runReplacementLoopGo]
  dsimp only
  rw [hstep2, Array.map_empty, Array.map_empty, hselEmpty]
  exact ⟨rfl, rfl⟩

/-- CR 105.4 / 614.1c / 616.1e: Running `runReplacementLoop` on
`collectEtbSelfInteractive` + `applyEtbCandidateChoice` for `"As this permanent enters,
choose a color other than [excluded]"` with empty `order` pauses with
`choice? = some (ctrl, asEntersColorExceptChoices st0.cur.id ctrl excluded)`. -/
theorem runReplacementLoop_colorExcept_no_order_needChoice
    (g board : Game) (st0 : EtbLoopState) (curBf : GameObject) (ctrl : PlayerId)
    (excluded : Color)
    (preBfOk : GameObject → Bool) (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (hlive : g.stillInGame ctrl = true)
    (hface : st0.cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hunchosen : st0.cur.status.chosenColor = none) :
    let res := g.runReplacementLoop st0
      (fun st curApplied curOrder =>
        (st, (collectEtbSelfInteractive g board st.cur curBf ctrl #[.asEntersChoose (.colorExcept excluded)]
          curApplied curOrder preBfOk originStackId? coEnteringIds #[]).map fun s =>
            ((ReplacementOrPrevention.replacement s).toCandidate, s)))
      (fun st _ spec => applyEtbCandidateChoice st spec.kind)
      (applied := #[]) (order := #[])
    res.choice? = some (ctrl, asEntersColorExceptChoices st0.cur.id ctrl excluded) := by
  unfold runReplacementLoop runReplacementLoopGo
  dsimp only
  rw [collectEtbSelfInteractive_asEntersChoose_colorExcept g board st0.cur curBf ctrl #[]
    preBfOk originStackId? coEnteringIds #[] excluded hface hnotBattle hdev1 hdev2 hdev3 hriot hunleash hunchosen,
    Array.empty_append]
  have hmap :
      ((((Color.all.filter (· != excluded)).map (mkAsEntersColorSpec st0.cur.id ctrl)).toArray).map fun s =>
        ((ReplacementOrPrevention.replacement s).toCandidate, s)).map Prod.fst =
      asEntersColorExceptCandidates st0.cur.id ctrl excluded := by
    unfold asEntersColorExceptCandidates asEntersColorCandidatesFor asEntersColorSpecsFor
    rw [Array.map_map]
    rfl
  rw [hmap, selectNextReplacementStep_colorExcept_no_order_needChoice g st0.cur.id ctrl excluded hlive]

/-- CR 105.4 / 614.1c / 616.1e: Running `runReplacementLoop` on
`collectEtbSelfInteractive` + `applyEtbCandidateChoice` for `"As this permanent enters,
choose a color other than [excluded]"` with `order = #[chosenId]` (`idx < 4`) applies
the `idx`-th non-excluded color `col`, clears `choice?`, and sets
`chosenColor = some col` with `col ≠ excluded`. -/
theorem runReplacementLoop_colorExcept_with_order_applies_color
    (g board : Game) (st0 : EtbLoopState) (curBf : GameObject) (ctrl : PlayerId)
    (excluded : Color)
    (preBfOk : GameObject → Bool) (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (idx : Nat) (hlt : idx < 4)
    (hlive : g.stillInGame ctrl = true)
    (hface : st0.cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hbuddy : (board.currentKeywords curBf).contains (.simple (.playtest .buddyList)) = false)
    (hamp : (mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isAmplify).amplifyValues curBf = #[])
    (hunchosen : st0.cur.status.chosenColor = none) :
    let cols := Color.all.filter (· != excluded)
    let col := cols[idx]'(by simp only [cols, Color.all_filter_ne_length]; exact hlt)
    let chosenId : ReplacementId :=
      { kind := .asEntersChooseColor col, object := some st0.cur.id, player := some ctrl }
    let res := g.runReplacementLoop st0
      (fun st curApplied curOrder =>
        (st, (collectEtbSelfInteractive g board st.cur curBf ctrl #[.asEntersChoose (.colorExcept excluded)]
          curApplied curOrder preBfOk originStackId? coEnteringIds #[]).map fun s =>
            ((ReplacementOrPrevention.replacement s).toCandidate, s)))
      (fun st _ spec => applyEtbCandidateChoice st spec.kind)
      (applied := #[]) (order := #[chosenId])
    res.choice? = none ∧
    res.state.cur.status.chosenColor = some col ∧
    col ≠ excluded := by
  let cols := Color.all.filter (· != excluded)
  have hltL : idx < cols.length := by simpa [cols, Color.all_filter_ne_length] using hlt
  have hnodup : cols.Nodup := Color.all_filter_ne_nodup excluded
  have hneExcl : cols[idx]'hltL ≠ excluded :=
    (Color.mem_all_filter_ne_iff excluded (cols[idx]'hltL)).mp (List.getElem_mem hltL)
  have hltC : idx < (asEntersColorCandidatesFor cols st0.cur.id ctrl).size := by
    simpa [asEntersColorCandidatesFor_size_cc] using hltL
  have hltS : idx < (asEntersColorSpecsFor cols st0.cur.id ctrl).size := by
    simpa [asEntersColorSpecsFor] using hltL
  have hcandId :
      ((asEntersColorCandidatesFor cols st0.cur.id ctrl)[idx]'hltC).id =
        { kind := .asEntersChooseColor (cols[idx]'hltL), object := some st0.cur.id, player := some ctrl } := by
    unfold asEntersColorCandidatesFor asEntersColorSpecsFor
    simp [ReplacementOrPrevention.toCandidate, mkAsEntersColorSpec]
  have hspecEq :
      (asEntersColorSpecsFor cols st0.cur.id ctrl)[idx]'hltS =
        mkAsEntersColorSpec st0.cur.id ctrl (cols[idx]'hltL) := by
    simp only [asEntersColorSpecsFor, List.getElem_toArray, List.getElem_map]
  have hfindPair :
      ((asEntersColorSpecsFor cols st0.cur.id ctrl).map fun s =>
        ((ReplacementOrPrevention.replacement s).toCandidate, s)).find?
          (fun (c, _) => c.id == ((asEntersColorCandidatesFor cols st0.cur.id ctrl)[idx]'hltC).id) =
      some ((asEntersColorCandidatesFor cols st0.cur.id ctrl)[idx]'hltC,
            (asEntersColorSpecsFor cols st0.cur.id ctrl)[idx]'hltS) := by
    rw [Array.find?_eq_some_iff_getElem]
    refine ⟨?_, idx, by simpa [asEntersColorSpecsFor] using hltL, ?_, ?_⟩
    · simp only [hcandId]
      exact color_replId_beq_self_cc _ st0.cur.id ctrl
    · simp only [asEntersColorCandidatesFor, Array.getElem_map]
    · intro j hji
      have hjL : j < cols.length := by omega
      have hneCol : cols[j]'hjL ≠ cols[idx]'hltL :=
        (List.pairwise_iff_getElem.mp hnodup) j idx hjL hltL hji
      simp only [Array.getElem_map, asEntersColorSpecsFor, List.getElem_toArray, List.getElem_map,
        hcandId, ReplacementOrPrevention.toCandidate, mkAsEntersColorSpec]
      rw [color_replId_beq_ne_cc _ _ st0.cur.id ctrl hneCol]
      rfl
  have hmap :
      ((asEntersColorSpecsFor cols st0.cur.id ctrl).map fun s =>
        ((ReplacementOrPrevention.replacement s).toCandidate, s)).map Prod.fst =
      asEntersColorCandidatesFor cols st0.cur.id ctrl := by
    unfold asEntersColorCandidatesFor
    rw [Array.map_map]
    rfl
  dsimp only
  unfold runReplacementLoop
  rw [runReplacementLoopGo]
  dsimp only
  rw [collectEtbSelfInteractive_asEntersChoose_colorExcept g board st0.cur curBf ctrl
    #[{ kind := .asEntersChooseColor (cols[idx]'hltL), object := some st0.cur.id, player := some ctrl }]
    preBfOk originStackId? coEnteringIds #[] excluded hface hnotBattle hdev1 hdev2 hdev3 hriot hunleash hunchosen,
    Array.empty_append]
  rw [show ((Color.all.filter (· != excluded)).map (mkAsEntersColorSpec st0.cur.id ctrl)).toArray =
      asEntersColorSpecsFor cols st0.cur.id ctrl from rfl]
  rw [hmap, ← hcandId]
  rw [selectNextReplacementStep_colorFor_with_order_chosen g cols st0.cur.id ctrl idx hltL hnodup hlive]
  dsimp only
  rw [hfindPair]
  dsimp only
  rw [hspecEq]
  dsimp only [mkAsEntersColorSpec]
  have hstep2 : ∀ app : Array ReplacementId,
      collectEtbSelfInteractive g board
        (applyEtbCandidateChoice st0 (.asEntersChooseColor st0.cur.id (cols[idx]'hltL))).1.cur
        curBf ctrl #[.asEntersChoose (.colorExcept excluded)] app #[] preBfOk originStackId? coEnteringIds #[] = #[] :=
    fun app => collectEtbSelfInteractive_asEntersChoose_colorExcept_alreadyChosen_noop g board _ curBf ctrl
      app #[] preBfOk originStackId? coEnteringIds #[] excluded (cols[idx]'hltL)
      hface hnotBattle hdev1 hdev2 hdev3 hriot hunleash hbuddy hamp rfl
  have hselEmpty : ∀ (app : Array ReplacementId),
      g.selectNextReplacementStep (#[] : Array ReplacementCandidate) app #[] = .none := by
    intro app; unfold selectNextReplacementStep; simp
  simp only [show (applyEtbCandidateChoice st0 (.asEntersChooseColor st0.cur.id (cols[idx]'hltL))).2.2 = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [runReplacementLoopGo]
  dsimp only
  rw [hstep2, Array.map_empty, Array.map_empty, hselEmpty]
  exact ⟨rfl, rfl, hneExcl⟩

/-! #### Player-Facing `Pending.chooseReplacement` Handling for As-Enters Color Choices -/

/-- CR 105.4 / 616.1e: For any `idx < cols.length`, `resolveReplacementChoiceId`
accepts the `idx`-th offered color from `asEntersColorChoicesFor cols oid q`. -/
theorem resolveReplacementChoiceId_colorFor_valid (g : Game) (cols : List Color)
    (oid : ObjectId) (q : PlayerId) (idx : Nat) (hlt : idx < cols.length) :
    let id : ReplacementId :=
      { kind := .asEntersChooseColor (cols[idx]'hlt), object := some oid, player := some q }
    resolveReplacementChoiceId g (asEntersColorChoicesFor cols oid q) id = .ok id := by
  dsimp only
  have hcont := asEntersColorChoicesFor_contains_getElem_cc cols oid q idx hlt
  unfold resolveReplacementChoiceId
  simp [hcont, bind, Except.bind, pure, Except.pure]

/-- CR 105.4 / 616.1e: Any `ReplacementId` not among `asEntersColorChoicesFor cols oid q`
is rejected by `resolveReplacementChoiceId`. -/
theorem resolveReplacementChoiceId_colorFor_not_offered_error (g : Game) (cols : List Color)
    (oid : ObjectId) (q : PlayerId) (badId : ReplacementId)
    (hnot : (asEntersColorChoicesFor cols oid q).contains badId = false) :
    (resolveReplacementChoiceId g (asEntersColorChoicesFor cols oid q) badId).isOk = false := by
  have hnoPrompt1 : ∀ o g0 p ck e ai,
      (asEntersColorChoicesFor cols oid q).contains
        { kind := .asEntersChooseCreatureTypePrompt, object := o, grantor := g0, player := p,
          counterKind := ck, effectId := e, abilityIdx := ai } = false := by
    intro o g0 p ck e ai
    rw [array_contains_eq_any_cc]
    apply asEntersColorChoicesFor_any_false_cc
    intro c _
    exact replId_beq_color_false_of_ne_kind_cc _ o g0 p ck e ai c oid q rfl
  have hnoPrompt2 : ∀ o g0 p ck e ai,
      (asEntersColorChoicesFor cols oid q).contains
        { kind := .asEntersChooseCardNamePrompt, object := o, grantor := g0, player := p,
          counterKind := ck, effectId := e, abilityIdx := ai } = false := by
    intro o g0 p ck e ai
    rw [array_contains_eq_any_cc]
    apply asEntersColorChoicesFor_any_false_cc
    intro c _
    exact replId_beq_color_false_of_ne_kind_cc _ o g0 p ck e ai c oid q rfl
  have hnoPrompt3 : ∀ o g0 p ck e ai,
      (asEntersColorChoicesFor cols oid q).contains
        { kind := .asEntersChooseAnyCardNamePrompt, object := o, grantor := g0, player := p,
          counterKind := ck, effectId := e, abilityIdx := ai } = false := by
    intro o g0 p ck e ai
    rw [array_contains_eq_any_cc]
    apply asEntersColorChoicesFor_any_false_cc
    intro c _
    exact replId_beq_color_false_of_ne_kind_cc _ o g0 p ck e ai c oid q rfl
  have hnoPrompt4 : ∀ o g0 p ck e ai,
      (asEntersColorChoicesFor cols oid q).contains
        { kind := .asEntersPayLifePrompt, object := o, grantor := g0, player := p,
          counterKind := ck, effectId := e, abilityIdx := ai } = false := by
    intro o g0 p ck e ai
    rw [array_contains_eq_any_cc]
    apply asEntersColorChoicesFor_any_false_cc
    intro c _
    exact replId_beq_color_false_of_ne_kind_cc _ o g0 p ck e ai c oid q rfl
  have hnoPrompt1p : ∀ o g0 p ck e ai,
      (asEntersColorChoicesFor cols oid q).contains
        { kind := .asEntersChoosePlaneswalkerTypePrompt, object := o, grantor := g0, player := p,
          counterKind := ck, effectId := e, abilityIdx := ai } = false := by
    intro o g0 p ck e ai
    rw [array_contains_eq_any_cc]
    apply asEntersColorChoicesFor_any_false_cc
    intro c _
    exact replId_beq_color_false_of_ne_kind_cc _ o g0 p ck e ai c oid q rfl
  have hnoFind :
      (asEntersColorChoicesFor cols oid q).find? (fun c => { c with counterKind := none } == badId) = none := by
    rw [Array.find?_eq_none]
    intro c hc
    have hnotAny : (asEntersColorChoicesFor cols oid q).any (badId == ·) = false := by
      simpa [array_contains_eq_any_cc] using hnot
    have hcL : c ∈ (asEntersColorChoicesFor cols oid q).toList := Array.mem_def.mp hc
    unfold asEntersColorChoicesFor at hcL
    rw [List.toList_toArray, List.mem_map] at hcL
    rcases hcL with ⟨col, _, rfl⟩
    have hnotCol : (badId == { kind := .asEntersChooseColor col, object := some oid, player := some q }) = false := by
      have hall := Array.any_eq_false.mp hnotAny
      obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hc
      simpa [hget] using hall i hi
    have hsymm := color_replId_beq_symm_cc col oid q badId
    simpa [hsymm] using hnotCol
  unfold resolveReplacementChoiceId
  cases hk : badId.kind with
  | asEntersChooseCreatureTypePrompt | asEntersChoosePlaneswalkerTypePrompt | asEntersChooseCardNamePrompt | asEntersChooseAnyCardNamePrompt | asEntersPayLifePrompt =>
    simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  | asEntersPayLife _ =>
    simp [hnoPrompt4, hnot, hnoFind, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  | asEntersChooseCreatureType sub =>
    cases hct : sub.isCreatureType <;>
      simp [hct, hnoPrompt1, hnot, hnoFind, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  | asEntersChoosePlaneswalkerType sub =>
    cases hpt : sub.isPlaneswalkerType <;>
      simp [hpt, hnoPrompt1p, hnot, hnoFind, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  | asEntersChooseCardName nm =>
    cases hcn : g.isNonlandCardName nm <;>
      simp [hcn, hnoPrompt2, hnoPrompt3, hnot, hnoFind, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  | _ =>
    simp [hnot, hnoFind, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

/-- CR 105.4 / 616.1e: If `p` does not decide for `q`, `Game.chooseReplacement` rejects
an as-enters color choice. -/
theorem chooseReplacement_colorFor_wrong_player_error (g : Game) (cols : List Color)
    (p q : PlayerId) (oid : ObjectId) (id : ReplacementId)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoicesFor cols oid q))
    (hnotDec : g.decidesFor p q = false) :
    g.chooseReplacement p id = .error s!"Only {g.playerName q} may choose a replacement effect" := by
  unfold chooseReplacement
  rw [hpending]
  simp [hnotDec, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- CR 105.4 / 616.1e: On a pending as-enters color replacement choice,
`Game.chooseReplacement` rejects any `ReplacementId` not among the offered colors. -/
theorem chooseReplacement_colorFor_not_offered_error (g : Game) (cols : List Color)
    (p q : PlayerId) (oid : ObjectId) (badId : ReplacementId)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoicesFor cols oid q))
    (hnot : (asEntersColorChoicesFor cols oid q).contains badId = false) :
    (g.chooseReplacement p badId).isOk = false := by
  unfold chooseReplacement
  rw [hpending]
  cases hdec : g.decidesFor p q with
  | false =>
    simp [hdec, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  | true =>
    have herr := resolveReplacementChoiceId_colorFor_not_offered_error g cols oid q badId hnot
    cases hres : resolveReplacementChoiceId g (asEntersColorChoicesFor cols oid q) badId with
    | error e =>
      simp [hdec, hres, bind, Except.bind, Except.isOk, Except.toBool]
    | ok eid =>
      rw [hres] at herr
      exact Bool.noConfusion herr

/-- CR 105.4 / 616.1e: On a pending as-enters color replacement choice,
`Game.chooseReplacement` accepts every offered color `cols[idx]` when `g.decidesFor p q = true`. -/
theorem chooseReplacement_colorFor_valid_ok (g : Game) (cols : List Color)
    (p q : PlayerId) (oid : ObjectId) (idx : Nat) (hlt : idx < cols.length)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoicesFor cols oid q))
    (hdec : g.decidesFor p q = true) :
    let chosenId : ReplacementId :=
      { kind := .asEntersChooseColor (cols[idx]'hlt), object := some oid, player := some q }
    (g.chooseReplacement p chosenId).isOk = true := by
  dsimp only
  have hres := resolveReplacementChoiceId_colorFor_valid g cols oid q idx hlt
  dsimp only at hres
  have hcost : applyReplacementChoiceCost g q (asEntersColorChoicesFor cols oid q)
      { kind := .asEntersChooseColor (cols[idx]'hlt), object := some oid, player := some q } = .ok g := rfl
  unfold chooseReplacement
  rw [hpending]
  simp only [hdec, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, Option.getD_some, hcost,
    bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]

private theorem changes_replacementOrder_pending_cc (g : Game) (order : Array ReplacementId) :
    g.changes #[.replacementOrder order, .pending .none] =
      (g.change (.replacementOrder order)).change (.pending .none) := by
  unfold changes
  rw [← Array.foldl_toList]
  rfl

private theorem runUntilIdleOrPrompt_empty_tasks_eq_cc (g : Game)
    (hover : g.over = false)
    (hpending : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hprop : g.proposedSpell = none)
    (htasks : g.tasks = #[])
    (hconts : g.continuations = #[])
    (hstops : g.taskStopDepths = #[])
    (hbase : g.taskInsertBase = none)
    (hpfe : g.pendingPfeCheck = #[]) :
    g.runUntilIdleOrPrompt 0 = g := by
  have hgBase : ({ g with taskInsertBase := none } : Game) = g := by
    cases g with
    | mk core sup base stops ckpts evs =>
      simp only at hbase
      subst hbase
      rfl
  have hstep : ∀ drain,
      stepTrampolineOnceWith (g.pushStopDepth 0) drain = (g.pushStopDepth 0, true) := by
    intro drain
    have hOverPush : (g.pushStopDepth 0).over = false := hover
    unfold stepTrampolineOnceWith
    simp only [hOverPush, Bool.false_eq_true, ↓reduceIte]
    unfold pushStopDepth activeStopDepth
    simp [htasks, hstops]
  unfold runUntilIdleOrPrompt
  dsimp only
  rw [hgBase]
  rw [show runTrampolineLoopFuelWith (g.pushStopDepth 0) _ 24 = (g.pushStopDepth 0, true) by
    unfold runTrampolineLoopFuelWith
    rw [hstep]
    rfl]
  simp only [↓reduceIte]
  unfold finishRunUntilIdleOrPromptWith pushStopDepth popStopDepth activeStopDepth
  simp only [htasks, hstops, Array.back?_empty, Option.getD_none, Array.size_empty,
    Nat.min_zero, Nat.max_self, Array.pop_push]
  split
  · cases g with
    | mk core sup base stops ckpts evs =>
      simp only at hbase hstops
      subst hbase; subst hstops
      rfl
  · have hpopAll : g.popEmptyContinuationFrames = g := by
      unfold popEmptyContinuationFrames
      simp [hconts, popEmptyContinuationFramesAux]
    have hgEq : ({ g with taskInsertBase := none, taskStopDepths := #[] } : Game) = g := by
      cases g with
      | mk core sup base stops ckpts evs =>
        simp only at hbase hstops
        subst hbase; subst hstops
        rfl
    have hbaseMap : (Option.map (remapTaskInsertBase #[] #[]) g.taskInsertBase : Option Nat) = none := by
      rw [hbase]; rfl
    have hpendBeq : (Pending.none == Pending.none) = true := rfl
    have hrandBeq : (AfterRandom.none == AfterRandom.none) = true := rfl
    simp only [hbaseMap, hgEq, hover, hpending, hrand, hpendBeq, hrandBeq, hpopAll,
      Bool.not_false, Bool.and_true, ↓reduceIte]
    rw [hprop]
    simp only [Option.any_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    unfold flushPendingPfeCheck
    simp [hpfe]

private theorem completeActiveResolutions_idle_eq_cc (g : Game)
    (hover : g.over = false)
    (hconts : g.continuations = #[])
    (hstack : g.stack = #[]) :
    g.completeActiveResolutions = g := by
  unfold completeActiveResolutions
  split
  · rfl
  · simp [hconts, hover, promptTriggerTargetsIfNeeded_of_stack_empty g hstack]

private theorem logMsg_idle_fields_cc (g : Game) (msg : String) :
    let g' := g.logMsg msg
    g'.replacementOrder = g.replacementOrder ∧
    g'.tasks = g.tasks ∧
    g'.continuations = g.continuations ∧
    g'.stack = g.stack ∧
    g'.over = g.over ∧
    g'.afterRandom = g.afterRandom ∧
    g'.proposedSpell = g.proposedSpell ∧
    g'.pendingMayCastFromExile = g.pendingMayCastFromExile ∧
    g'.pendingFreeCopies = g.pendingFreeCopies ∧
    g'.taskStopDepths = g.taskStopDepths ∧
    g'.taskInsertBase = g.taskInsertBase ∧
    g'.pendingPfeCheck = g.pendingPfeCheck :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem change_replOrd_idle_fields_cc (g : Game) (ord : Array ReplacementId) :
    let g' := g.change (.replacementOrder ord)
    g'.replacementOrder = ord ∧
    g'.tasks = g.tasks ∧
    g'.continuations = g.continuations ∧
    g'.stack = g.stack ∧
    g'.over = g.over ∧
    g'.afterRandom = g.afterRandom ∧
    g'.proposedSpell = g.proposedSpell ∧
    g'.pendingMayCastFromExile = g.pendingMayCastFromExile ∧
    g'.pendingFreeCopies = g.pendingFreeCopies ∧
    g'.taskStopDepths = g.taskStopDepths ∧
    g'.taskInsertBase = g.taskInsertBase ∧
    g'.pendingPfeCheck = g.pendingPfeCheck :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem change_pending_idle_fields_cc (g : Game) (pend : Pending) :
    let g' := g.change (.pending pend)
    g'.pending = pend ∧
    g'.replacementOrder = g.replacementOrder ∧
    g'.tasks = g.tasks ∧
    g'.continuations = g.continuations ∧
    g'.stack = g.stack ∧
    g'.over = g.over ∧
    g'.afterRandom = g.afterRandom ∧
    g'.proposedSpell = g.proposedSpell ∧
    g'.pendingMayCastFromExile = g.pendingMayCastFromExile ∧
    g'.pendingFreeCopies = g.pendingFreeCopies ∧
    g'.taskStopDepths = g.taskStopDepths ∧
    g'.taskInsertBase = g.taskInsertBase ∧
    g'.pendingPfeCheck = g.pendingPfeCheck :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 105.4 / 616.1e: On an idle pending as-enters color replacement choice with
empty `replacementOrder`, `Game.chooseReplacement` succeeds with `.ok gAfter`,
clears `pending`, and installs `gAfter.replacementOrder = #[chosenId]`. -/
theorem chooseReplacement_colorFor_valid_idle_order (g : Game) (cols : List Color)
    (p q : PlayerId) (oid : ObjectId) (idx : Nat) (hlt : idx < cols.length)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoicesFor cols oid q))
    (hdec : g.decidesFor p q = true)
    (hord : g.replacementOrder = #[])
    (htasks : g.tasks = #[])
    (hconts : g.continuations = #[])
    (hstack : g.stack = #[])
    (hover : g.over = false)
    (hrand : g.afterRandom = .none)
    (hprop : g.proposedSpell = none)
    (hexile : g.pendingMayCastFromExile = none)
    (hfree : g.pendingFreeCopies = none)
    (hstops : g.taskStopDepths = #[])
    (hbase : g.taskInsertBase = none)
    (hpfe : g.pendingPfeCheck = #[]) :
    let col := cols[idx]'hlt
    let chosenId : ReplacementId :=
      { kind := .asEntersChooseColor col, object := some oid, player := some q }
    ∃ gAfter,
      g.chooseReplacement p chosenId = .ok gAfter ∧
      gAfter.pending = .none ∧
      gAfter.replacementOrder = #[chosenId] := by
  dsimp only
  have hres := resolveReplacementChoiceId_colorFor_valid g cols oid q idx hlt
  dsimp only at hres
  let col := cols[idx]'hlt
  let chosenId : ReplacementId :=
    { kind := .asEntersChooseColor col, object := some oid, player := some q }
  have hcost : applyReplacementChoiceCost g q (asEntersColorChoicesFor cols oid q) chosenId = .ok g := rfl
  let msg := s!"{g.playerName q} chooses {col.englishName}"
  have hlogEq : logReplacementChoiceSelection g q chosenId = g.logMsg msg := rfl
  have hf0 := logMsg_idle_fields_cc g msg
  have hf1 := change_replOrd_idle_fields_cc (g.logMsg msg) #[chosenId]
  have hf2 := change_pending_idle_fields_cc ((g.logMsg msg).change (.replacementOrder #[chosenId])) .none
  generalize hgLog : g.logMsg msg = gLog at hlogEq hf0 hf1 hf2 ⊢
  generalize hgMid : gLog.change (.replacementOrder #[chosenId]) = gMid at hf1 hf2 ⊢
  generalize hg1 : gMid.change (.pending .none) = g1 at hf2 ⊢
  rcases hf0 with ⟨f0ord, f0t, f0c, f0s, f0o, f0r, f0p, f0e, f0f, f0st, f0b, f0pf⟩
  rcases hf1 with ⟨f1ord, f1t, f1c, f1s, f1o, f1r, f1p, f1e, f1f, f1st, f1b, f1pf⟩
  rcases hf2 with ⟨f2pend, f2ord, f2t, f2c, f2s, f2o, f2r, f2p, f2e, f2f, f2st, f2b, f2pf⟩
  have hg1Pend : g1.pending = .none := f2pend
  have hg1Ord : g1.replacementOrder = #[chosenId] := f2ord.trans f1ord
  have hg1Tasks : g1.tasks = #[] := (f2t.trans (f1t.trans f0t)).trans htasks
  have hg1Conts : g1.continuations = #[] := (f2c.trans (f1c.trans f0c)).trans hconts
  have hg1Stack : g1.stack = #[] := (f2s.trans (f1s.trans f0s)).trans hstack
  have hg1Over : g1.over = false := (f2o.trans (f1o.trans f0o)).trans hover
  have hg1Rand : g1.afterRandom = .none := (f2r.trans (f1r.trans f0r)).trans hrand
  have hg1Prop : g1.proposedSpell = none := (f2p.trans (f1p.trans f0p)).trans hprop
  have hg1Ex : g1.pendingMayCastFromExile = none := (f2e.trans (f1e.trans f0e)).trans hexile
  have hg1Fr : g1.pendingFreeCopies = none := (f2f.trans (f1f.trans f0f)).trans hfree
  have hg1Stops : g1.taskStopDepths = #[] := (f2st.trans (f1st.trans f0st)).trans hstops
  have hg1Base : g1.taskInsertBase = none := (f2b.trans (f1b.trans f0b)).trans hbase
  have hg1Pfe : g1.pendingPfeCheck = #[] := (f2pf.trans (f1pf.trans f0pf)).trans hpfe
  have hbaseOrd : (gLog.replacementOrder.filter (· != chosenId)).push chosenId = #[chosenId] := by
    rw [f0ord, hord]; rfl
  refine ⟨g1, ?_, hg1Pend, hg1Ord⟩
  unfold chooseReplacement
  rw [hpending]
  dsimp only [chosenId, col] at hcost hlogEq hbaseOrd hgMid ⊢
  simp only [hdec, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, Option.getD_some, hcost,
    bind, Except.bind, pure, Except.pure]
  have hpop : g1.popEmptyTopContinuationFrames = g1 := by
    unfold popEmptyTopContinuationFrames
    simp only [hg1Conts, Array.size_empty]
    rfl
  have hrun : g1.runUntilIdleOrPrompt 0 = g1 :=
    runUntilIdleOrPrompt_empty_tasks_eq_cc g1 hg1Over hg1Pend hg1Rand hg1Prop hg1Tasks hg1Conts
      hg1Stops hg1Base hg1Pfe
  have hcomp : g1.completeActiveResolutions = g1 :=
    completeActiveResolutions_idle_eq_cc g1 hg1Over hg1Conts hg1Stack
  have hpendBeq : (Pending.none == Pending.none) = true := rfl
  have hrandBeq : (AfterRandom.none == AfterRandom.none) = true := rfl
  rw [hlogEq, hbaseOrd, changes_replacementOrder_pending_cc, hgMid, hg1, hpop, hrun]
  simp only [hg1Over, hg1Pend, hg1Rand, hg1Prop, hg1Ex, hg1Fr, hcomp, hpendBeq, hrandBeq,
    Option.isSome_none, Bool.or_self, Bool.and_false, Bool.false_eq_true,
    Bool.and_true, Bool.false_or, ↓reduceIte]

private theorem applyActionFor_chooseMode_colorFor_lt_cc (g : Game) (cols : List Color)
    (p q : PlayerId) (oid : ObjectId) (idx : Nat) (hlt : idx < cols.length)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoicesFor cols oid q)) :
    g.applyActionFor p (.chooseMode idx) =
      g.chooseReplacement p
        { kind := .asEntersChooseColor (cols[idx]'hlt), object := some oid, player := some q } := by
  have hget : (asEntersColorChoicesFor cols oid q)[idx]? =
      some { kind := .asEntersChooseColor (cols[idx]'hlt), object := some oid, player := some q } := by
    rw [Array.getElem?_eq_getElem (by simpa [asEntersColorChoicesFor_size_cc] using hlt)]
    simp only [asEntersColorChoicesFor, List.getElem_toArray, List.getElem_map]
  unfold applyActionFor
  rw [hpending]
  dsimp only
  split
  · rename_i hodd
    exfalso
    rw [Array.any_eq_true] at hodd
    rcases hodd with ⟨i, hi, hm⟩
    simp only [asEntersColorChoicesFor, List.getElem_toArray, List.getElem_map] at hm
    cases hm
  · rw [hget]

private theorem applyActionFor_chooseMode_colorFor_ge_error_cc (g : Game) (cols : List Color)
    (p q : PlayerId) (oid : ObjectId) (idx : Nat) (hge : cols.length ≤ idx)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoicesFor cols oid q)) :
    g.applyActionFor p (.chooseMode idx) = .error "No such choice" := by
  have hnone : (asEntersColorChoicesFor cols oid q)[idx]? = none :=
    Array.getElem?_eq_none (by rw [asEntersColorChoicesFor_size_cc]; exact hge)
  unfold applyActionFor
  rw [hpending]
  dsimp only
  split
  · rename_i hodd
    exfalso
    rw [Array.any_eq_true] at hodd
    rcases hodd with ⟨i, hi, hm⟩
    simp only [asEntersColorChoicesFor, List.getElem_toArray, List.getElem_map] at hm
    cases hm
  · rw [hnone]; rfl

private theorem applyActionFor_decline_colorFor_error_cc (g : Game) (cols : List Color)
    (p q : PlayerId) (oid : ObjectId)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoicesFor cols oid q)) :
    g.applyActionFor p .decline = .error "Not time to decline" := by
  unfold applyActionFor
  rw [hpending]
  dsimp only
  split
  · rename_i id hfind
    exfalso
    rcases Array.find?_eq_some_iff_getElem.mp hfind with ⟨hpred, i, hi, hidEq, _⟩
    rw [← hidEq] at hpred
    simp only [asEntersColorChoicesFor, List.getElem_toArray, List.getElem_map] at hpred
    cases hpred
  · unfold decline
    rw [hpending]
    rfl

private theorem applyActionFor_accept_colorFor_error_cc (g : Game) (cols : List Color)
    (p q : PlayerId) (oid : ObjectId)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoicesFor cols oid q)) :
    g.applyActionFor p .accept = .error "Nothing to accept now" := by
  unfold applyActionFor
  rw [hpending]
  dsimp only
  split
  · rename_i id hfind
    exfalso
    rcases Array.find?_eq_some_iff_getElem.mp hfind with ⟨hpred, i, hi, hidEq, _⟩
    rw [← hidEq] at hpred
    simp only [asEntersColorChoicesFor, List.getElem_toArray, List.getElem_map] at hpred
    cases hpred
  · rfl

private theorem applyActionFor_chooseName_colorFor_error_cc (g : Game) (cols : List Color)
    (p q : PlayerId) (oid : ObjectId) (nm : String)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoicesFor cols oid q)) :
    g.applyActionFor p (.chooseName nm) = .error "Nothing to choose now" := by
  unfold applyActionFor
  rw [hpending]
  dsimp only
  split
  · rename_i promptId hfind
    exfalso
    rcases Array.find?_eq_some_iff_getElem.mp hfind with ⟨hpred, i, hi, hidEq, _⟩
    rw [← hidEq] at hpred
    simp only [asEntersColorChoicesFor, List.getElem_toArray, List.getElem_map] at hpred
    cases hpred
  · unfold answerResolutionChoice
    rw [hpending]
    rfl

private theorem rawActor_chooseReplacement_cc (g : Game) (q : PlayerId)
    (choices : Array ReplacementId)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q choices)
    (hlive : g.stillInGame q = true) :
    g.rawActor = some q := by
  unfold rawActor
  simp [hover, hpending, hlive]

private theorem applyAction_chooseReplacement_reduce_cc (g : Game) (caller q : PlayerId)
    (choices : Array ReplacementId) (a : Action)
    (hnonSpecial : a ≠ .concede ∧ (∀ ids, a ≠ .supplyOrder ids) ∧ (∀ i, a ≠ .supplyIndex i))
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q choices)
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller a = g.applyActionFor q a := by
  have hraw := rawActor_chooseReplacement_cc g q choices hover hpending hlive
  cases a with
  | concede => exact absurd rfl hnonSpecial.1
  | supplyOrder ids => exact absurd rfl (hnonSpecial.2.1 ids)
  | supplyIndex i => exact absurd rfl (hnonSpecial.2.2 i)
  | _ =>
    unfold applyAction
    simp [hover, hraw, hdec, bind, Except.bind, pure, Except.pure]

/-- CR 105.4 / 616.1e: On a pending 5-color as-enters replacement choice,
`Action.chooseMode idx` succeeds for every `idx < 5` (selecting one of the five
colors in WUBRG order). -/
theorem applyActionFor_chooseMode_asEntersColor_lt_five_ok (g : Game) (p q : PlayerId)
    (oid : ObjectId) (idx : Nat) (hlt : idx < 5)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q))
    (hdec : g.decidesFor p q = true) :
    (g.applyActionFor p (.chooseMode idx)).isOk = true := by
  have hltL : idx < Color.all.length := by simpa [Color.all_length] using hlt
  rw [applyActionFor_chooseMode_colorFor_lt_cc g Color.all p q oid idx hltL hpending]
  exact chooseReplacement_colorFor_valid_ok g Color.all p q oid idx hltL hpending hdec

/-- CR 105.4 / 616.1e: On a pending 5-color as-enters replacement choice,
`Action.chooseMode idx` for any `idx ≥ 5` is rejected (`"No such choice"`). -/
theorem applyActionFor_chooseMode_asEntersColor_ge_five_error (g : Game) (p q : PlayerId)
    (oid : ObjectId) (idx : Nat) (hge : 5 ≤ idx)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q)) :
    g.applyActionFor p (.chooseMode idx) = .error "No such choice" :=
  applyActionFor_chooseMode_colorFor_ge_error_cc g Color.all p q oid idx
    (by rw [Color.all_length]; exact hge) hpending

/-- CR 105.4 / 616.1e: Declining a pending 5-color as-enters replacement choice is rejected. -/
theorem applyActionFor_decline_asEntersColor_error (g : Game) (p q : PlayerId) (oid : ObjectId)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q)) :
    g.applyActionFor p .decline = .error "Not time to decline" :=
  applyActionFor_decline_colorFor_error_cc g Color.all p q oid hpending

/-- CR 105.4 / 616.1e: Accepting without choosing a color is rejected on a pending
5-color as-enters replacement choice. -/
theorem applyActionFor_accept_asEntersColor_error (g : Game) (p q : PlayerId) (oid : ObjectId)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q)) :
    g.applyActionFor p .accept = .error "Nothing to accept now" :=
  applyActionFor_accept_colorFor_error_cc g Color.all p q oid hpending

/-- CR 105.4 / 616.1e: Submitting `Action.chooseName nm` (e.g. `"colorless"` or
`"multicolored"`) on a pending 5-color as-enters replacement choice is rejected. -/
theorem applyActionFor_chooseName_asEntersColor_error (g : Game) (p q : PlayerId)
    (oid : ObjectId) (nm : String)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q)) :
    g.applyActionFor p (.chooseName nm) = .error "Nothing to choose now" :=
  applyActionFor_chooseName_colorFor_error_cc g Color.all p q oid nm hpending

/-- CR 105.4 / 616.1e: Submitting any non-offered `ReplacementId` on a pending
5-color as-enters replacement choice is rejected. -/
theorem applyActionFor_chooseReplacement_asEntersColor_not_offered_error (g : Game)
    (p q : PlayerId) (oid : ObjectId) (badId : ReplacementId)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q))
    (hnot : (asEntersColorChoices oid q).contains badId = false) :
    (g.applyActionFor p (.chooseReplacement badId)).isOk = false :=
  chooseReplacement_colorFor_not_offered_error g Color.all p q oid badId hpending hnot

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, `Action.chooseMode idx`
succeeds for every `idx < 5` on a pending 5-color as-enters replacement choice. -/
theorem applyAction_chooseMode_asEntersColor_lt_five_ok (g : Game) (caller q : PlayerId)
    (oid : ObjectId) (idx : Nat) (hlt : idx < 5)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true)
    (hselfDec : g.decidesFor q q = true) :
    (g.applyAction caller (.chooseMode idx)).isOk = true := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ (.chooseMode idx)
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_chooseMode_asEntersColor_lt_five_ok g q q oid idx hlt hpending hselfDec

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, `Action.chooseMode idx`
for `idx ≥ 5` is rejected on a pending 5-color as-enters replacement choice. -/
theorem applyAction_chooseMode_asEntersColor_ge_five_error (g : Game) (caller q : PlayerId)
    (oid : ObjectId) (idx : Nat) (hge : 5 ≤ idx)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller (.chooseMode idx) = .error "No such choice" := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ (.chooseMode idx)
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_chooseMode_asEntersColor_ge_five_error g q q oid idx hge hpending

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, `.decline` is rejected
on a pending 5-color as-enters replacement choice. -/
theorem applyAction_decline_asEntersColor_error (g : Game) (caller q : PlayerId)
    (oid : ObjectId)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller .decline = .error "Not time to decline" := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ .decline
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_decline_asEntersColor_error g q q oid hpending

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, `.accept` is rejected
on a pending 5-color as-enters replacement choice. -/
theorem applyAction_accept_asEntersColor_error (g : Game) (caller q : PlayerId)
    (oid : ObjectId)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller .accept = .error "Nothing to accept now" := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ .accept
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_accept_asEntersColor_error g q q oid hpending

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, `Action.chooseName nm`
is rejected on a pending 5-color as-enters replacement choice. -/
theorem applyAction_chooseName_asEntersColor_error (g : Game) (caller q : PlayerId)
    (oid : ObjectId) (nm : String)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller (.chooseName nm) = .error "Nothing to choose now" := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ (.chooseName nm)
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_chooseName_asEntersColor_error g q q oid nm hpending

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, any non-offered
`ReplacementId` is rejected on a pending 5-color as-enters replacement choice. -/
theorem applyAction_chooseReplacement_asEntersColor_not_offered_error (g : Game)
    (caller q : PlayerId) (oid : ObjectId) (badId : ReplacementId)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices oid q))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true)
    (hnot : (asEntersColorChoices oid q).contains badId = false) :
    (g.applyAction caller (.chooseReplacement badId)).isOk = false := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ (.chooseReplacement badId)
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_chooseReplacement_asEntersColor_not_offered_error g q q oid badId hpending hnot

/-- CR 105.4 / 614.1c / 616.1e: End-to-end connection from `Action.chooseMode idx`
(`idx < 5`) on `Pending.chooseReplacement` through `applyActionFor` /
`chooseReplacement` into `runReplacementLoop` (`collectEtbSelfInteractive` +
`applyEtbCandidateChoice`): records `chosenColor = some Color.all[idx]` and clears
`choice?`. -/
theorem applyActionFor_chooseMode_asEntersColor_applies_color
    (g board : Game) (p q : PlayerId) (st0 : EtbLoopState) (curBf : GameObject)
    (preBfOk : GameObject → Bool) (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (idx : Nat) (hlt : idx < 5)
    (hpending : g.pending = .chooseReplacement q (asEntersColorChoices st0.cur.id q))
    (hdec : g.decidesFor p q = true)
    (hlive : g.stillInGame q = true)
    (hord : g.replacementOrder = #[])
    (htasks : g.tasks = #[])
    (hconts : g.continuations = #[])
    (hstack : g.stack = #[])
    (hover : g.over = false)
    (hrand : g.afterRandom = .none)
    (hprop : g.proposedSpell = none)
    (hexile : g.pendingMayCastFromExile = none)
    (hfree : g.pendingFreeCopies = none)
    (hstops : g.taskStopDepths = #[])
    (hbase : g.taskInsertBase = none)
    (hpfe : g.pendingPfeCheck = #[])
    (hface : st0.cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hbuddy : (board.currentKeywords curBf).contains (.simple (.playtest .buddyList)) = false)
    (hamp : (mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isAmplify).amplifyValues curBf = #[])
    (hunchosen : st0.cur.status.chosenColor = none) :
    let col := Color.all[idx]'(by simpa [Color.all_length] using hlt)
    ∃ gAfter,
      g.applyActionFor p (.chooseMode idx) = .ok gAfter ∧
      gAfter.pending = .none ∧
      let res := g.runReplacementLoop st0
        (fun st curApplied curOrder =>
          (st, (collectEtbSelfInteractive g board st.cur curBf q #[.asEntersChoose .color]
            curApplied curOrder preBfOk originStackId? coEnteringIds #[]).map fun s =>
              ((ReplacementOrPrevention.replacement s).toCandidate, s)))
        (fun st _ spec => applyEtbCandidateChoice st spec.kind)
        (applied := #[]) (order := gAfter.replacementOrder)
      res.choice? = none ∧
      res.state.cur.status.chosenColor = some col := by
  have hltL : idx < Color.all.length := by simpa [Color.all_length] using hlt
  dsimp only
  rw [applyActionFor_chooseMode_colorFor_lt_cc g Color.all p q st0.cur.id idx hltL hpending]
  rcases chooseReplacement_colorFor_valid_idle_order g Color.all p q st0.cur.id idx hltL hpending
      hdec hord htasks hconts hstack hover hrand hprop hexile hfree hstops hbase hpfe with
    ⟨gAfter, hok, hpend', hord'⟩
  refine ⟨gAfter, hok, hpend', ?_⟩
  rw [hord']
  exact runReplacementLoop_color_with_order_applies_color g board st0 curBf q
    preBfOk originStackId? coEnteringIds idx hlt hlive hface hnotBattle hdev1 hdev2 hdev3
    hriot hunleash hbuddy hamp hunchosen

/-- CR 105.4 / 616.1e: On a pending 4-color `colorExcept excluded` replacement choice,
`Action.chooseMode idx` succeeds for every `idx < 4` and selects a color `col ≠ excluded`. -/
theorem applyActionFor_chooseMode_asEntersColorExcept_lt_four_ok (g : Game) (p q : PlayerId)
    (oid : ObjectId) (excluded : Color) (idx : Nat) (hlt : idx < 4)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded))
    (hdec : g.decidesFor p q = true) :
    let cols := Color.all.filter (· != excluded)
    let col := cols[idx]'(by simp only [cols, Color.all_filter_ne_length]; exact hlt)
    (g.applyActionFor p (.chooseMode idx)).isOk = true ∧ col ≠ excluded := by
  have hltL : idx < (Color.all.filter (· != excluded)).length := by
    simpa [Color.all_filter_ne_length] using hlt
  dsimp only
  rw [applyActionFor_chooseMode_colorFor_lt_cc g (Color.all.filter (· != excluded)) p q oid idx hltL hpending]
  exact ⟨chooseReplacement_colorFor_valid_ok g (Color.all.filter (· != excluded)) p q oid idx hltL hpending hdec,
    (Color.mem_all_filter_ne_iff excluded _).mp (List.getElem_mem hltL)⟩

/-- CR 105.4 / 616.1e: On a pending 4-color `colorExcept excluded` replacement choice,
`Action.chooseMode idx` for `idx ≥ 4` is rejected. -/
theorem applyActionFor_chooseMode_asEntersColorExcept_ge_four_error (g : Game) (p q : PlayerId)
    (oid : ObjectId) (excluded : Color) (idx : Nat) (hge : 4 ≤ idx)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded)) :
    g.applyActionFor p (.chooseMode idx) = .error "No such choice" :=
  applyActionFor_chooseMode_colorFor_ge_error_cc g (Color.all.filter (· != excluded)) p q oid idx
    (by rw [Color.all_filter_ne_length]; exact hge) hpending

/-- CR 105.4 / 616.1e: On a pending 4-color `colorExcept excluded` replacement choice,
directly submitting `Action.chooseReplacement` for `excluded` is rejected. -/
theorem applyActionFor_chooseReplacement_asEntersColorExcept_excluded_error (g : Game)
    (p q : PlayerId) (oid : ObjectId) (excluded : Color)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded)) :
    (g.applyActionFor p (.chooseReplacement
      { kind := .asEntersChooseColor excluded, object := some oid, player := some q })).isOk = false :=
  chooseReplacement_colorFor_not_offered_error g (Color.all.filter (· != excluded)) p q oid _
    hpending (asEntersColorExceptChoices_not_contains_excluded oid q excluded)

/-- CR 105.4 / 616.1e: On a pending 4-color `colorExcept excluded` replacement choice,
directly submitting any non-offered `ReplacementId` is rejected. -/
theorem applyActionFor_chooseReplacement_asEntersColorExcept_not_offered_error (g : Game)
    (p q : PlayerId) (oid : ObjectId) (excluded : Color) (badId : ReplacementId)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded))
    (hnot : (asEntersColorExceptChoices oid q excluded).contains badId = false) :
    (g.applyActionFor p (.chooseReplacement badId)).isOk = false :=
  chooseReplacement_colorFor_not_offered_error g (Color.all.filter (· != excluded)) p q oid badId
    hpending hnot

/-- CR 105.4 / 616.1e: Declining a pending `colorExcept excluded` replacement choice is rejected. -/
theorem applyActionFor_decline_asEntersColorExcept_error (g : Game) (p q : PlayerId)
    (oid : ObjectId) (excluded : Color)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded)) :
    g.applyActionFor p .decline = .error "Not time to decline" :=
  applyActionFor_decline_colorFor_error_cc g (Color.all.filter (· != excluded)) p q oid hpending

/-- CR 105.4 / 616.1e: Accepting (`Action.accept`) a pending `colorExcept excluded`
replacement choice is rejected. -/
theorem applyActionFor_accept_asEntersColorExcept_error (g : Game) (p q : PlayerId)
    (oid : ObjectId) (excluded : Color)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded)) :
    g.applyActionFor p .accept = .error "Nothing to accept now" :=
  applyActionFor_accept_colorFor_error_cc g (Color.all.filter (· != excluded)) p q oid hpending

/-- CR 105.4 / 616.1e: Submitting `Action.chooseName nm` (e.g. `"colorless"` or
`"multicolored"`) on a pending `colorExcept excluded` replacement choice is rejected. -/
theorem applyActionFor_chooseName_asEntersColorExcept_error (g : Game) (p q : PlayerId)
    (oid : ObjectId) (excluded : Color) (nm : String)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded)) :
    g.applyActionFor p (.chooseName nm) = .error "Nothing to choose now" :=
  applyActionFor_chooseName_colorFor_error_cc g (Color.all.filter (· != excluded)) p q oid nm hpending

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, `Action.chooseMode idx`
for `idx < 4` succeeds on a pending `colorExcept excluded` choice. -/
theorem applyAction_chooseMode_asEntersColorExcept_lt_four_ok (g : Game) (caller q : PlayerId)
    (oid : ObjectId) (excluded : Color) (idx : Nat) (hlt : idx < 4)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true)
    (hselfDec : g.decidesFor q q = true) :
    let cols := Color.all.filter (· != excluded)
    let col := cols[idx]'(by simp only [cols, Color.all_filter_ne_length]; exact hlt)
    (g.applyAction caller (.chooseMode idx)).isOk = true ∧ col ≠ excluded := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ (.chooseMode idx)
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_chooseMode_asEntersColorExcept_lt_four_ok g q q oid excluded idx hlt hpending hselfDec

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, `Action.chooseMode idx`
for `idx ≥ 4` is rejected on a pending `colorExcept excluded` choice. -/
theorem applyAction_chooseMode_asEntersColorExcept_ge_four_error (g : Game) (caller q : PlayerId)
    (oid : ObjectId) (excluded : Color) (idx : Nat) (hge : 4 ≤ idx)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller (.chooseMode idx) = .error "No such choice" := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ (.chooseMode idx)
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_chooseMode_asEntersColorExcept_ge_four_error g q q oid excluded idx hge hpending

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, directly submitting
`excluded` on a pending `colorExcept excluded` choice is rejected. -/
theorem applyAction_chooseReplacement_asEntersColorExcept_excluded_error (g : Game)
    (caller q : PlayerId) (oid : ObjectId) (excluded : Color)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    (g.applyAction caller (.chooseReplacement
      { kind := .asEntersChooseColor excluded, object := some oid, player := some q })).isOk = false := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ (.chooseReplacement _)
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_chooseReplacement_asEntersColorExcept_excluded_error g q q oid excluded hpending

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, any non-offered
`ReplacementId` is rejected on a pending `colorExcept excluded` choice. -/
theorem applyAction_chooseReplacement_asEntersColorExcept_not_offered_error (g : Game)
    (caller q : PlayerId) (oid : ObjectId) (excluded : Color) (badId : ReplacementId)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true)
    (hnot : (asEntersColorExceptChoices oid q excluded).contains badId = false) :
    (g.applyAction caller (.chooseReplacement badId)).isOk = false := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ (.chooseReplacement badId)
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_chooseReplacement_asEntersColorExcept_not_offered_error g q q oid excluded badId hpending hnot

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, `.decline` is rejected
on a pending `colorExcept excluded` replacement choice. -/
theorem applyAction_decline_asEntersColorExcept_error (g : Game) (caller q : PlayerId)
    (oid : ObjectId) (excluded : Color)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller .decline = .error "Not time to decline" := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ .decline
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_decline_asEntersColorExcept_error g q q oid excluded hpending

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, `.accept` is rejected
on a pending `colorExcept excluded` replacement choice. -/
theorem applyAction_accept_asEntersColorExcept_error (g : Game) (caller q : PlayerId)
    (oid : ObjectId) (excluded : Color)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller .accept = .error "Nothing to accept now" := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ .accept
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_accept_asEntersColorExcept_error g q q oid excluded hpending

/-- CR 105.4 / 616.1e: Through top-level `Game.applyAction`, `Action.chooseName nm`
is rejected on a pending `colorExcept excluded` replacement choice. -/
theorem applyAction_chooseName_asEntersColorExcept_error (g : Game) (caller q : PlayerId)
    (oid : ObjectId) (excluded : Color) (nm : String)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices oid q excluded))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller (.chooseName nm) = .error "Nothing to choose now" := by
  rw [applyAction_chooseReplacement_reduce_cc g caller q _ (.chooseName nm)
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
    hover hpending hlive hdec]
  exact applyActionFor_chooseName_asEntersColorExcept_error g q q oid excluded nm hpending

/-- CR 105.4 / 614.1c / 616.1e: End-to-end connection from `Action.chooseMode idx`
(`idx < 4`) on `Pending.chooseReplacement` for `colorExcept excluded` into
`runReplacementLoop`: records `chosenColor = some col` with `col ≠ excluded`. -/
theorem applyActionFor_chooseMode_asEntersColorExcept_applies_color
    (g board : Game) (p q : PlayerId) (st0 : EtbLoopState) (curBf : GameObject)
    (excluded : Color)
    (preBfOk : GameObject → Bool) (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (idx : Nat) (hlt : idx < 4)
    (hpending : g.pending = .chooseReplacement q (asEntersColorExceptChoices st0.cur.id q excluded))
    (hdec : g.decidesFor p q = true)
    (hlive : g.stillInGame q = true)
    (hord : g.replacementOrder = #[])
    (htasks : g.tasks = #[])
    (hconts : g.continuations = #[])
    (hstack : g.stack = #[])
    (hover : g.over = false)
    (hrand : g.afterRandom = .none)
    (hprop : g.proposedSpell = none)
    (hexile : g.pendingMayCastFromExile = none)
    (hfree : g.pendingFreeCopies = none)
    (hstops : g.taskStopDepths = #[])
    (hbase : g.taskInsertBase = none)
    (hpfe : g.pendingPfeCheck = #[])
    (hface : st0.cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hbuddy : (board.currentKeywords curBf).contains (.simple (.playtest .buddyList)) = false)
    (hamp : (mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isAmplify).amplifyValues curBf = #[])
    (hunchosen : st0.cur.status.chosenColor = none) :
    let cols := Color.all.filter (· != excluded)
    let col := cols[idx]'(by simp only [cols, Color.all_filter_ne_length]; exact hlt)
    ∃ gAfter,
      g.applyActionFor p (.chooseMode idx) = .ok gAfter ∧
      gAfter.pending = .none ∧
      let res := g.runReplacementLoop st0
        (fun st curApplied curOrder =>
          (st, (collectEtbSelfInteractive g board st.cur curBf q #[.asEntersChoose (.colorExcept excluded)]
            curApplied curOrder preBfOk originStackId? coEnteringIds #[]).map fun s =>
              ((ReplacementOrPrevention.replacement s).toCandidate, s)))
        (fun st _ spec => applyEtbCandidateChoice st spec.kind)
        (applied := #[]) (order := gAfter.replacementOrder)
      res.choice? = none ∧
      res.state.cur.status.chosenColor = some col ∧
      col ≠ excluded := by
  have hltL : idx < (Color.all.filter (· != excluded)).length := by
    simpa [Color.all_filter_ne_length] using hlt
  dsimp only
  rw [applyActionFor_chooseMode_colorFor_lt_cc g (Color.all.filter (· != excluded)) p q st0.cur.id idx hltL hpending]
  rcases chooseReplacement_colorFor_valid_idle_order g (Color.all.filter (· != excluded)) p q
      st0.cur.id idx hltL hpending hdec hord htasks hconts hstack hover hrand hprop hexile hfree
      hstops hbase hpfe with ⟨gAfter, hok, hpend', hord'⟩
  refine ⟨gAfter, hok, hpend', ?_⟩
  rw [hord']
  exact runReplacementLoop_colorExcept_with_order_applies_color g board st0 curBf q excluded
    preBfOk originStackId? coEnteringIds idx hlt hlive hface hnotBattle hdev1 hdev2 hdev3
    hriot hunleash hbuddy hamp hunchosen

end Game

/-! #### Proposal Remapping, Zone-Change Reset, Face-Down Masking & Snapshot Preservation -/

/-- CR 105.4 / 734.1: Proposal-reversal remapping preserves the chosen `Color` while
remapping `oid`. -/
theorem remapProposalRepKind_asEntersChooseColor (ro : ObjectId → ObjectId)
    (oid : ObjectId) (col : Color) :
    Game.remapProposalRepKind ro (.asEntersChooseColor oid col) =
      .asEntersChooseColor (ro oid) col := rfl

private theorem materialize_status_chosenColor_cc (baseStatus : Status) (bag : CounterBag) :
    (if bag.isEmpty then baseStatus else baseStatus.withCounterBag bag).chosenColor =
      baseStatus.chosenColor := by
  cases bag.isEmpty <;> rfl

/-- CR 105.4 / 614.1c: Entering the battlefield face up preserves `after.chosenColor`. -/
theorem materializeMovedObject_battlefield_faceUp_chosenColor
    (before after : EventObject) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject)
    (hface : after.faceDown = false) :
    (Game.materializeMovedObject before after .battlefield entersWith evIdx? newId ts printed existing?).status.chosenColor =
      after.chosenColor := by
  unfold Game.materializeMovedObject
  dsimp only
  rw [materialize_status_chosenColor_cc]
  have hb : (Zone.battlefield == Zone.battlefield) = true := rfl
  simp only [Zone.toOwnerZone_battlefield, hb, Bool.true_or, Bool.true_and, hface, Bool.not_false, ↓reduceIte]

/-- CR 105.4 / 708.2a: Entering the battlefield face down masks `chosenColor` to `none`. -/
theorem materializeMovedObject_battlefield_faceDown_chosenColor
    (before after : EventObject) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject)
    (hface : after.faceDown = true) :
    (Game.materializeMovedObject before after .battlefield entersWith evIdx? newId ts printed existing?).status.chosenColor =
      none := by
  unfold Game.materializeMovedObject
  dsimp only
  rw [materialize_status_chosenColor_cc]
  have hb : (Zone.battlefield == Zone.battlefield) = true := rfl
  simp only [Zone.toOwnerZone_battlefield, hb, Bool.true_or, Bool.true_and, hface, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- CR 105.4 / 400.7: Moving an object to any non-battlefield zone resets
`status.chosenColor` to `none`. -/
theorem materializeMovedObject_nonBattlefield_chosenColor
    (before after : EventObject) (toZone : Zone) (entersWith : CounterBag)
    (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat) (printed : CardDef)
    (existing? : Option GameObject) (hne : toZone ≠ .battlefield) :
    (Game.materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.chosenColor =
      none := by
  unfold Game.materializeMovedObject
  dsimp only
  rw [materialize_status_chosenColor_cc]
  cases toZone with
  | battlefield => exact absurd rfl hne
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ => rfl

/-- CR 105.4 / 113.7a: `Game.snapshot` faithfully records `o.status.chosenColor`. -/
theorem Game.snapshot_chosenColor (g : Game) (o : GameObject) :
    (g.snapshot o).chosenColor = o.status.chosenColor := rfl

/-! ### Section 5: Downstream Runtime Evaluation of Chosen Colors -/

namespace EvalExpr

/-- CR 105.4: `ObjectPred.hasColor .chosenOnSource` evaluates to
`(viewColorsWith ops (boardState g env) v).contains col` when the source has
`chosenColor = some col` (and `false` when `none`). -/
theorem evalObjectPredWith_hasColor_chosenOnSource
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (v : ObjectView)
    (hoist : HoistedPredCtx) (fuel : Nat) (hfuel : 0 < fuel) :
    evalObjectPredFuel ops g env v (.hasColor .chosenOnSource) hoist fuel =
      match (sourceViewWith? ops g env).bind viewChosenColor? with
      | some c => (viewColorsWith ops (boardState g env) v).contains c
      | none => false := by
  cases fuel with
  | zero => omega
  | succ f' =>
    rw [evalObjectPredFuel.eq_def]
    dsimp only
    unfold evalObjectPredLeaf
    rfl

/-- CR 105.4 / 105.2c: A colorless object NEVER matches
`ObjectPred.hasColor .chosenOnSource`, regardless of which color was chosen. -/
theorem evalObjectPredWith_hasColor_chosenOnSource_colorless_false
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (v : ObjectView)
    (hoist : HoistedPredCtx) (fuel : Nat) (hfuel : 0 < fuel)
    (hcolless : (viewColorsWith ops (boardState g env) v).isColorless = true) :
    evalObjectPredFuel ops g env v (.hasColor .chosenOnSource) hoist fuel = false := by
  rw [evalObjectPredWith_hasColor_chosenOnSource ops g env v hoist fuel hfuel]
  cases (sourceViewWith? ops g env).bind viewChosenColor? with
  | none => rfl
  | some c =>
    have hempty := (ColorSet.isColorless_iff_eq_empty _).mp hcolless
    rw [hempty]
    exact ColorSet.empty_contains_false c

/-- CR 105.4: `ObjectPred.hasColor (.fromStep sv)` evaluates to
`(viewColorsWith ops (boardState g env) v).contains col` when the step outcome has
`chosenColor? = some col` (and `false` when `none`). -/
theorem evalObjectPredWith_hasColor_fromStep
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (v : ObjectView)
    (sv : VarId) (hoist : HoistedPredCtx) (fuel : Nat) (hfuel : 0 < fuel) :
    evalObjectPredFuel ops g env v (.hasColor (.fromStep sv)) hoist fuel =
      match (env.stepOutcome? sv).bind (·.chosenColor?) with
      | some c => (viewColorsWith ops (boardState g env) v).contains c
      | none => false := by
  cases fuel with
  | zero => omega
  | succ f' =>
    rw [evalObjectPredFuel.eq_def]
    dsimp only
    unfold evalObjectPredLeaf
    rfl

/-- CR 105.4 / 105.2c: A colorless object NEVER matches
`ObjectPred.hasColor (.fromStep sv)`, regardless of which color was chosen. -/
theorem evalObjectPredWith_hasColor_fromStep_colorless_false
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (v : ObjectView)
    (sv : VarId) (hoist : HoistedPredCtx) (fuel : Nat) (hfuel : 0 < fuel)
    (hcolless : (viewColorsWith ops (boardState g env) v).isColorless = true) :
    evalObjectPredFuel ops g env v (.hasColor (.fromStep sv)) hoist fuel = false := by
  rw [evalObjectPredWith_hasColor_fromStep ops g env v sv hoist fuel hfuel]
  cases (env.stepOutcome? sv).bind (·.chosenColor?) with
  | none => rfl
  | some c =>
    have hempty := (ColorSet.isColorless_iff_eq_empty _).mp hcolless
    rw [hempty]
    exact ColorSet.empty_contains_false c

/-- CR 105.4 / 106.1: `ManaPoolPalette.anyColor` evaluates to `anyColorMana`
(the five colored mana types, excluding `.colorless`). -/
theorem evalManaPaletteWith_anyColor (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (lcp : Game → Array GameObject → Array ManaType) :
    evalManaPaletteWith ops g env lcp .anyColor = anyColorMana := rfl

/-- CR 105.4 / 106.1: `ManaPoolPalette.chosenColorOnSource` evaluates to
`#[.colored col]` when a color was chosen on the source and `#[]` when none
(never `.colorless`). -/
theorem evalManaPaletteWith_chosenColorOnSource (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (lcp : Game → Array GameObject → Array ManaType) :
    evalManaPaletteWith ops g env lcp .chosenColorOnSource =
      match (sourceViewWith? ops g env).bind viewChosenColor? with
      | some c => #[.colored c]
      | none => #[] := rfl

/-- CR 105.4 / 106.1: `ManaPoolPalette.chosenColorFromStep v` evaluates to
`#[.colored col]` when a color was chosen in step `v` and `#[]` when none
(never `.colorless`). -/
theorem evalManaPaletteWith_chosenColorFromStep (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (lcp : Game → Array GameObject → Array ManaType) (v : VarId) :
    evalManaPaletteWith ops g env lcp (.chosenColorFromStep v) =
      match (env.stepOutcome? v).bind (·.chosenColor?) with
      | some c => #[.colored c]
      | none => #[] := rfl

end EvalExpr

namespace Game

/-- CR 105.4: Layer-4 `evalObjPredL4With` evaluates `.hasColor .chosenOnSource`
against `src.status.chosenColor` and `(g.baseCard cand).colors`. -/
theorem evalObjPredL4With_hasColor_chosenOnSource (g : Game)
    (partyOf : PlayerId → Nat) (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.hasColor .chosenOnSource) =
      src.status.chosenColor.any (g.baseCard cand).colors.contains := by
  unfold evalObjPredL4With
  rfl

/-- CR 105.4 / 105.2c: In Layer 4, a colorless object NEVER matches
`.hasColor .chosenOnSource`. -/
theorem evalObjPredL4With_hasColor_chosenOnSource_colorless_false (g : Game)
    (partyOf : PlayerId → Nat) (src : GameObject) (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (hcolless : (g.baseCard cand).colors.isColorless = true) :
    g.evalObjPredL4With partyOf src srcCtrl cand candL4 (.hasColor .chosenOnSource) = false := by
  rw [evalObjPredL4With_hasColor_chosenOnSource]
  have hempty := (ColorSet.isColorless_iff_eq_empty _).mp hcolless
  rw [hempty]
  cases src.status.chosenColor with
  | none => rfl
  | some c => exact ColorSet.empty_contains_false c

/-- CR 105.4 / 702.16b: Protection from the chosen color (`ProtectionQuality.color .chosenOnSource`)
matches `src` iff `holder.status.chosenColor = some col` and `(g.colors src).contains col`. -/
theorem matchesProtectionQuality_chosenOnSource (g : Game) (holder src : GameObject)
    (youOverride? : Option PlayerId) :
    g.matchesProtectionQuality holder src (.color .chosenOnSource) youOverride? =
      match holder.status.chosenColor with
      | some c => (g.colors src).contains c
      | none => false := rfl

/-- CR 105.4 / 105.2c / 702.16b: A colorless source NEVER matches protection from
the chosen color (`ProtectionQuality.color .chosenOnSource`). -/
theorem matchesProtectionQuality_chosenOnSource_colorless_false (g : Game)
    (holder src : GameObject) (youOverride? : Option PlayerId)
    (hcolless : (g.colors src).isColorless = true) :
    g.matchesProtectionQuality holder src (.color .chosenOnSource) youOverride? = false := by
  rw [matchesProtectionQuality_chosenOnSource]
  cases holder.status.chosenColor with
  | none => rfl
  | some c =>
    have hempty := (ColorSet.isColorless_iff_eq_empty _).mp hcolless
    rw [hempty]
    exact ColorSet.empty_contains_false c

end Game

/-- CR 105.4 / 903.4: Pre-game commander color selection
(`RulebreakerSpec.chooseCommanderColor` via `extraColor? := some col`) inserts the
chosen `Color` among the five colors into `commanderColorIdentity`. -/
theorem commanderColorIdentity_chooseCommanderColor_contains (commanders : Array CardDef)
    (col : Color)
    (hhas : ∃ cd ∈ commanders.toList, cd.rulebreaker? = some .chooseCommanderColor) :
    (commanderColorIdentity commanders (some col)).contains col = true := by
  unfold commanderColorIdentity
  dsimp only
  split
  · rename_i _ _ c _ heq
    cases heq
    rw [ColorSet.insert_contains_iff]
    simp
  · rename_i hnot
    exfalso
    rcases hhas with ⟨cd, hmem, hrb⟩
    have hfm : RulebreakerSpec.chooseCommanderColor ∈ (commanders.filterMap CardDef.rulebreaker?).toList := by
      rw [Array.toList_filterMap, List.mem_filterMap]
      exact ⟨cd, hmem, hrb⟩
    obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hfm)
    have hany : ((commanders.filterMap CardDef.rulebreaker?).any fun
        | .chooseCommanderColor => true
        | _ => false) = true := by
      rw [Array.any_eq_true]
      exact ⟨i, hi, by rw [hget]⟩
    exact hnot col hany rfl

/-! #### Pre-Game Commander Color Choices (`OptionChoiceKind.chooseCommanderColor`, `ObjectScope.chooseColorCommander`, CR 105.4 / 103.2 / 903.4b / 613.1e) -/

namespace Player

/-- CR 105.4 / 903.4b: `PlayerChange.addCommanderColorIdentity col` inserts `col` into
`Player.commanderColorIdentity`. -/
theorem applyChange_addCommanderColorIdentity_contains (pl : Player) (col : Color) :
    (pl.applyChange (.addCommanderColorIdentity col)).commanderColorIdentity.contains col = true := by
  unfold applyChange
  rw [ColorSet.insert_contains_iff]
  simp

/-- CR 105.4 / 903.4b: `PlayerChange.addCommanderColorIdentity col` preserves every color
already present in `Player.commanderColorIdentity`. -/
theorem applyChange_addCommanderColorIdentity_preserves (pl : Player) (col c : Color)
    (h : pl.commanderColorIdentity.contains c = true) :
    (pl.applyChange (.addCommanderColorIdentity col)).commanderColorIdentity.contains c = true := by
  unfold applyChange
  rw [ColorSet.insert_contains_iff]
  simp [h]

end Player

namespace Game

/-- CR 103.2 / 105.4 / 903.4b: Once opening library shuffles finish (`next ≥ g.players.size`),
`continueOpeningShufflesFuelWith` transitions directly into `beginPregameCommanderColorsWith`
before opening hands are drawn. -/
theorem continueOpeningShufflesFuelWith_done_eq_beginPregameCommanderColors
    (g : Game) (drain : TrampolineDrain) (next fuel : Nat)
    (hge : next ≥ g.players.size) :
    g.continueOpeningShufflesFuelWith drain next (fuel + 1) =
      g.beginPregameCommanderColorsWith drain := by
  unfold continueOpeningShufflesFuelWith
  simp [hge]

/-- CR 103.2 / 105.4: When no commanders need a pre-game color choice (`rest = #[]`),
`continuePregameCommanderColorsWith` proceeds directly to drawing opening hands and
beginning the CR 103.5 mulligan round. -/
theorem continuePregameCommanderColorsWith_empty (g : Game) (drain : TrampolineDrain) :
    g.continuePregameCommanderColorsWith drain #[] =
      g.drawOpeningHandsAndBeginMulligansWith drain := rfl

/-- CR 103.2 / 105.4 / 903.4b: For any live commander `o` in `.command` carrying
`RulebreakerSpec.chooseCommanderColor` (e.g. *Clara Oswald*),
`continuePregameCommanderColorsWith` opens a player-facing `Pending.resolutionChoice`
with `OptionChoiceKind.chooseCommanderColor` for `o.owner` before opening hands are drawn. -/
theorem continuePregameCommanderColorsWith_opens_prompt
    (g : Game) (drain : TrampolineDrain) (cmdId : ObjectId) (more : Array ObjectId) (o : GameObject)
    (hfind : g.findObject? cmdId = some o)
    (hlive : g.stillInGame o.owner = true)
    (hcmd : o.isCommander = true)
    (hzone : o.zone = .command)
    (hrb : o.printed.rulebreaker? = some .chooseCommanderColor) :
    let g' := g.continuePregameCommanderColorsWith drain (#[cmdId] ++ more)
    g'.pending = .resolutionChoice o.owner (.chooseOption (.chooseCommanderColor cmdId more)) ∧
    g'.pregameRandom = .none := by
  dsimp only
  have hsz : (#[cmdId] ++ more).size = more.size + 1 := by simp [Nat.add_comm]
  have hhead : (#[cmdId] ++ more)[0]? = some cmdId := by
    rw [Array.getElem?_eq_getElem (by omega)]
    simp [Array.getElem_append_left]
  have hext : (#[cmdId] ++ more).extract 1 (#[cmdId] ++ more).size = more := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp
  have hneZone : (o.zone != .command) = false := by rw [hzone]; decide
  have hneRb : (o.printed.rulebreaker? != some .chooseCommanderColor) = false := by rw [hrb]; decide
  have hcond : (!g.stillInGame o.owner || !o.isCommander || o.zone != .command ||
      o.printed.rulebreaker? != some .chooseCommanderColor) = false := by
    simp [hlive, hcmd, hneZone, hneRb]
  have hres :
      g.continuePregameCommanderColorsWith drain (#[cmdId] ++ more) =
      ((g.changes #[
        .pregameRandom .none,
        .pending (.resolutionChoice o.owner (.chooseOption (.chooseCommanderColor cmdId more))) ])
        |>.logMsg s!"{g.playerName o.owner} must choose a color for {g.name o} before the game begins (CR 105.4)") := by
    unfold continuePregameCommanderColorsWith continuePregameCommanderColorsFuelWith
    simp only [hhead, hext, hfind, hcond, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  have hlog : ∀ (st : Game) (msg : String),
      (st.logMsg msg).pending = st.pending ∧
      (st.logMsg msg).pregameRandom = st.pregameRandom := by
    intro st msg
    unfold Game.logMsg Game.change Game.applyEngineEvent
    exact ⟨rfl, rfl⟩
  have hpend : ∀ (st : Game) (pend : Pending),
      (st.change (.pending pend)).pending = pend ∧
      (st.change (.pending pend)).pregameRandom = st.pregameRandom := by
    intro st pend
    unfold Game.change Game.applyEngineEvent
    exact ⟨rfl, rfl⟩
  have hpre : ∀ (st : Game) (pr : PregameRandom),
      (st.change (.pregameRandom pr)).pregameRandom = pr := by
    intro st pr
    unfold Game.change Game.applyEngineEvent
    rfl
  have hch : g.changes #[
      .pregameRandom .none,
      .pending (.resolutionChoice o.owner (.chooseOption (.chooseCommanderColor cmdId more))) ] =
      (g.change (.pregameRandom .none)).change
        (.pending (.resolutionChoice o.owner (.chooseOption (.chooseCommanderColor cmdId more)))) := rfl
  rw [hch]
  constructor
  · rw [(hlog _ _).1, (hpend _ _).1]
  · rw [(hlog _ _).2, (hpend _ _).2, hpre]

/-- CR 105.4 / 903.4b: On `OptionChoiceKind.chooseCommanderColor`, `answerChooseOptionBasic`
succeeds for every mode index `idx < 5`, inserting `Color.all[idx]` into `p`'s
`commanderColorIdentity`, installing the indefinite Layer-5 `.chooseColorCommander p`
color-setting effect, logging, and continuing `continuePregameCommanderColors rem`. -/
theorem answerChooseOptionBasic_chooseCommanderColor_mode_lt_five (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) (idx : Nat) (hlt : idx < 5) :
    let col := Color.all[idx]'(by simpa [Color.all_length] using hlt)
    let cmdName := ((g.findObject? cmdId).map g.name).getD "commander"
    let g1 := g.changePlayer p (.addCommanderColorIdentity col)
    let g2 := g1.createEffect
      (.layered (.chooseColorCommander p) (.colors .set (ColorSet.singleton col) ColorSet.empty) .indefinite)
      (cause := some (.gameRule .staticAbility)) (reconcileControl := false)
    let g3 := g2.logMsg s!"{g2.playerName p} chooses {col.englishName} for {cmdName}"
    g.answerChooseOptionBasic p (.chooseCommanderColor cmdId rem) (.mode idx) =
      .ok (g3.continuePregameCommanderColors rem) := by
  have hltL : idx < Color.all.length := by simpa [Color.all_length] using hlt
  have hget : Color.all[idx]? = some (Color.all[idx]'hltL) := List.getElem?_eq_getElem hltL
  unfold answerChooseOptionBasic
  dsimp only
  rw [hget]
  rfl

/-- CR 105.4 / 903.4b: On `OptionChoiceKind.chooseCommanderColor`, `ChoiceAnswer.mode idx`
with `idx ≥ 5` (including `5`) is rejected. -/
theorem answerChooseOptionBasic_chooseCommanderColor_mode_ge_five_error (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) (idx : Nat) (hge : 5 ≤ idx) :
    g.answerChooseOptionBasic p (.chooseCommanderColor cmdId rem) (.mode idx) =
      .error "Choose white, blue, black, red, or green (0-4)" := by
  have hnone : Color.all[idx]? = none :=
    List.getElem?_eq_none (by rw [Color.all_length]; exact hge)
  unfold answerChooseOptionBasic
  dsimp only
  rw [hnone]
  rfl

/-- CR 105.4 / 903.4b: On `OptionChoiceKind.chooseCommanderColor`, `"colorless"` (and all
case/whitespace variants normalizing to `"colorless"`) is rejected. -/
theorem answerChooseOptionBasic_chooseCommanderColor_name_colorless_error (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) (s : String)
    (hlow : s.trimAscii.toString.toLower = "colorless") :
    g.answerChooseOptionBasic p (.chooseCommanderColor cmdId rem) (.name s) =
      .error "Choose a color" := by
  have hnone : Color.all.find? (fun c => c.englishName.toLower == s.trimAscii.toString.toLower) = none := by
    cases hf : Color.all.find? (fun c => c.englishName.toLower == s.trimAscii.toString.toLower) with
    | none => rfl
    | some col =>
      have hcol := (Color.all_find_englishName_iff _ col).mp hf
      rw [hlow] at hcol
      exact absurd hcol.symm (Color.englishName_ne_colorless col)
  unfold answerChooseOptionBasic
  dsimp only
  change (match Color.all.find? (fun c => c.englishName.toLower == s.trimAscii.toString.toLower) with
    | none => Except.error "Choose a color"
    | some col => _) = _
  rw [hnone]

/-- CR 105.4 / 903.4b: On `OptionChoiceKind.chooseCommanderColor`, `"multicolored"` (and all
case/whitespace variants normalizing to `"multicolored"`) is rejected. -/
theorem answerChooseOptionBasic_chooseCommanderColor_name_multicolored_error (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) (s : String)
    (hlow : s.trimAscii.toString.toLower = "multicolored") :
    g.answerChooseOptionBasic p (.chooseCommanderColor cmdId rem) (.name s) =
      .error "Choose a color" := by
  have hnone : Color.all.find? (fun c => c.englishName.toLower == s.trimAscii.toString.toLower) = none := by
    cases hf : Color.all.find? (fun c => c.englishName.toLower == s.trimAscii.toString.toLower) with
    | none => rfl
    | some col =>
      have hcol := (Color.all_find_englishName_iff _ col).mp hf
      rw [hlow] at hcol
      exact absurd hcol.symm (Color.englishName_ne_multicolored col)
  unfold answerChooseOptionBasic
  dsimp only
  change (match Color.all.find? (fun c => c.englishName.toLower == s.trimAscii.toString.toLower) with
    | none => Except.error "Choose a color"
    | some col => _) = _
  rw [hnone]

/-- CR 105.4 / 903.4b: Declining `OptionChoiceKind.chooseCommanderColor` is rejected. -/
theorem answerChooseOptionBasic_chooseCommanderColor_decline_error (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) :
    g.answerChooseOptionBasic p (.chooseCommanderColor cmdId rem) .decline =
      .error "Choose a color (mode 0-4 or color name)" := rfl

/-- CR 105.4 / 903.4b: Accepting (`ChoiceAnswer.accept`) `OptionChoiceKind.chooseCommanderColor`
is rejected. -/
theorem answerChooseOptionBasic_chooseCommanderColor_accept_error (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) :
    g.answerChooseOptionBasic p (.chooseCommanderColor cmdId rem) .accept =
      .error "Choose a color (mode 0-4 or color name)" := rfl

/-- CR 105.4 / 903.4b: Sound-and-complete characterization of `answerChooseOptionBasic` on
`OptionChoiceKind.chooseCommanderColor`: accepted if and only if the answer selects one of
the five WUBRG colors (by mode `0`..`4` or normalized color name). -/
theorem answerChooseOptionBasic_chooseCommanderColor_ok_iff (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) (answer : ChoiceAnswer) :
    (g.answerChooseOptionBasic p (.chooseCommanderColor cmdId rem) answer).isOk = true ↔
      (∃ col : Color, answer = .mode col.wubrgIndex) ∨
      (∃ s : String, ∃ col : Color, answer = .name s ∧
        s.trimAscii.toString.toLower = col.englishName) := by
  cases answer with
  | mode idx =>
    constructor
    · intro hok
      unfold answerChooseOptionBasic at hok
      dsimp only at hok
      cases hget : Color.all[idx]? with
      | none =>
        rw [hget] at hok
        dsimp only at hok
        cases hok
      | some col =>
        left
        refine ⟨col, ?_⟩
        have hlt : idx < Color.all.length :=
          Nat.lt_of_not_ge fun hge => by
            rw [List.getElem?_eq_none hge] at hget
            cases hget
        rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
        subst hget
        have hidx : (Color.all[idx]'hlt).wubrgIndex = idx := by
          rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by
            rw [Color.all_length] at hlt; omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hidx]
    · rintro (⟨col, heq⟩ | ⟨_, _, hne, _⟩)
      · injection heq with hidx
        subst hidx
        have hlt : col.wubrgIndex < 5 := by cases col <;> decide
        rw [answerChooseOptionBasic_chooseCommanderColor_mode_lt_five g p cmdId rem col.wubrgIndex hlt]
        rfl
      · cases hne
  | name s =>
    constructor
    · intro hok
      unfold answerChooseOptionBasic at hok
      dsimp only at hok
      cases hfind : Color.all.find? (fun c : Color => c.englishName.toLower == s.trimAscii.toString.toLower) with
      | none =>
        change (match Color.all.find? (fun c : Color => c.englishName.toLower == s.trimAscii.toString.toLower) with
          | none => Except.error "Choose a color"
          | some col => _).isOk = true at hok
        rw [hfind] at hok
        cases hok
      | some col =>
        right
        exact ⟨s, col, rfl, (Color.all_find_englishName_iff _ col).mp hfind⟩
    · rintro (⟨_, hne⟩ | ⟨s', col, heq, hlow⟩)
      · cases hne
      · injection heq with hs
        subst hs
        have hfind : Color.all.find? (fun c : Color => c.englishName.toLower == s.trimAscii.toString.toLower) = some col :=
          (Color.all_find_englishName_iff _ col).mpr hlow
        unfold answerChooseOptionBasic
        dsimp only
        change (match Color.all.find? (fun c : Color => c.englishName.toLower == s.trimAscii.toString.toLower) with
          | none => Except.error "Choose a color"
          | some col => _).isOk = true
        rw [hfind]
        rfl
  | accept =>
    constructor
    · intro h; unfold answerChooseOptionBasic at h; cases h
    · rintro (⟨_, h⟩ | ⟨_, _, h, _⟩) <;> cases h
  | decline =>
    constructor
    · intro h; unfold answerChooseOptionBasic at h; cases h
    · rintro (⟨_, h⟩ | ⟨_, _, h, _⟩) <;> cases h
  | objects ids =>
    constructor
    · intro h; unfold answerChooseOptionBasic at h; cases h
    · rintro (⟨_, h⟩ | ⟨_, _, h, _⟩) <;> cases h
  | discard id =>
    constructor
    · intro h; unfold answerChooseOptionBasic at h; cases h
    · rintro (⟨_, h⟩ | ⟨_, _, h, _⟩) <;> cases h

/-- CR 105.4 / 903.4b: Through `answerChooseOption`, any accepted answer to
`OptionChoiceKind.chooseCommanderColor` must choose one of the five colors. -/
theorem answerChooseOption_chooseCommanderColor_ok_implies_five_color (g g' : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (cmdId : ObjectId) (rem : Array ObjectId)
    (answer : ChoiceAnswer)
    (hok : g.answerChooseOption p resolvingForObj (.chooseCommanderColor cmdId rem) answer = .ok g') :
    ∃ col : Color,
      answer = .mode col.wubrgIndex ∨
        ∃ s : String, answer = .name s ∧ s.trimAscii.toString.toLower = col.englishName := by
  have hokB : (g.answerChooseOptionBasic p (.chooseCommanderColor cmdId rem) answer).isOk = true := by
    unfold answerChooseOption at hok
    dsimp only at hok
    rw [hok]; rfl
  rcases (answerChooseOptionBasic_chooseCommanderColor_ok_iff g p cmdId rem answer).mp hokB with
    ⟨col, hm⟩ | ⟨s, col, hn, hlow⟩
  · exact ⟨col, Or.inl hm⟩
  · exact ⟨col, Or.inr ⟨s, hn, hlow⟩⟩

/-- CR 105.4 / 903.4b: Wrong players cannot answer a pending `chooseCommanderColor` prompt. -/
theorem answerResolutionChoice_chooseCommanderColor_wrong_player_error (g : Game) (p q : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) (answer : ChoiceAnswer) (hne : p ≠ q)
    (hpending : g.pending = .resolutionChoice q (.chooseOption (.chooseCommanderColor cmdId rem))) :
    g.answerResolutionChoice p answer = .error s!"Only {g.playerName q} may choose" := by
  unfold answerResolutionChoice
  have hpne : (p != q) = true := by
    cases p with | mk a => cases q with | mk b =>
      change (!(a == b)) = true
      have hab : a ≠ b := fun h => hne (by subst h; rfl)
      simp [hab]
  rw [hpending]
  simp [hpne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- CR 105.4 / 903.4b: Through `answerResolutionChoice`, any accepted answer to a pending
`chooseCommanderColor` prompt selects one of the five colors (never colorless or multicolored). -/
theorem answerResolutionChoice_chooseCommanderColor_ok_implies_five_color (g g' : Game)
    (p : PlayerId) (cmdId : ObjectId) (rem : Array ObjectId) (answer : ChoiceAnswer)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.chooseCommanderColor cmdId rem)))
    (hok : g.answerResolutionChoice p answer = .ok g') :
    ∃ col : Color,
      answer = .mode col.wubrgIndex ∨
        ∃ s : String, answer = .name s ∧ s.trimAscii.toString.toLower = col.englishName := by
  unfold answerResolutionChoice at hok
  rw [hpending] at hok
  have hpne : (p != p) = false := by
    cases p with | mk n => change (!(n == n)) = false; simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte] at hok
  obtain ⟨g1, hok1, _⟩ := withFreshTaskScopeM_ok_elim_cc g g' _ hok
  exact answerChooseOption_chooseCommanderColor_ok_implies_five_color _ g1 p _ cmdId rem answer hok1

/-- CR 105.4 / 903.4b: Through `applyActionFor`, any accepted `Action.chooseMode` or
`Action.chooseName` on a pending `chooseCommanderColor` prompt selects one of the five
colors (never `"colorless"`, `"multicolored"`, or `idx ≥ 5`). -/
theorem applyActionFor_chooseCommanderColor_ok_implies_five_color (g g' : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.chooseCommanderColor cmdId rem))) :
    (∀ idx, g.applyActionFor p (.chooseMode idx) = .ok g' →
      ∃ col : Color, idx = col.wubrgIndex ∧ idx < 5) ∧
    (∀ s, g.applyActionFor p (.chooseName s) = .ok g' →
      ∃ col : Color, s.trimAscii.toString.toLower = col.englishName ∧
        s.trimAscii.toString.toLower ≠ "colorless" ∧
        s.trimAscii.toString.toLower ≠ "multicolored") := by
  constructor
  · intro idx hok
    unfold applyActionFor at hok
    rw [hpending] at hok
    obtain ⟨col, hkind⟩ :=
      answerResolutionChoice_chooseCommanderColor_ok_implies_five_color g g' p cmdId rem
        (.mode idx) hpending hok
    rcases hkind with hm | ⟨_, hne, _⟩
    · injection hm with hidx
      exact ⟨col, hidx, by rw [hidx]; cases col <;> decide⟩
    · cases hne
  · intro s hok
    unfold applyActionFor at hok
    rw [hpending] at hok
    obtain ⟨col, hkind⟩ :=
      answerResolutionChoice_chooseCommanderColor_ok_implies_five_color g g' p cmdId rem
        (.name s) hpending hok
    rcases hkind with hne | ⟨s', hseq, hlow⟩
    · cases hne
    · injection hseq with hs
      subst hs
      exact ⟨col, hlow, by rw [hlow]; exact Color.englishName_ne_colorless col,
        by rw [hlow]; exact Color.englishName_ne_multicolored col⟩

private theorem answerChooseOption_chooseCommanderColor_eq_basic_cc (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (cmdId : ObjectId) (rem : Array ObjectId)
    (answer : ChoiceAnswer) :
    g.answerChooseOption p resolvingForObj (.chooseCommanderColor cmdId rem) answer =
      g.answerChooseOptionBasic p (.chooseCommanderColor cmdId rem) answer := rfl

/-- CR 105.4 / 903.4b: Declining a pending `chooseCommanderColor` prompt is rejected by `applyActionFor`. -/
theorem applyActionFor_decline_chooseCommanderColor_error (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.chooseCommanderColor cmdId rem))) :
    g.applyActionFor p .decline = .error "Choose a color (mode 0-4 or color name)" := by
  unfold applyActionFor
  rw [hpending]
  unfold answerResolutionChoice
  rw [hpending]
  have hpne : (p != p) = false := by
    cases p with | mk n => change (!(n == n)) = false; simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte]
  exact withFreshTaskScopeM_error_cc g "Choose a color (mode 0-4 or color name)" _
    ((answerChooseOption_chooseCommanderColor_eq_basic_cc _ p _ cmdId rem .decline).trans
      (answerChooseOptionBasic_chooseCommanderColor_decline_error _ p cmdId rem))

/-- CR 105.4 / 903.4b: Accepting (`Action.accept`) a pending `chooseCommanderColor` prompt is rejected by `applyActionFor`. -/
theorem applyActionFor_accept_chooseCommanderColor_error (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.chooseCommanderColor cmdId rem))) :
    g.applyActionFor p .accept = .error "Choose a color (mode 0-4 or color name)" := by
  unfold applyActionFor
  rw [hpending]
  unfold answerResolutionChoice
  rw [hpending]
  have hpne : (p != p) = false := by
    cases p with | mk n => change (!(n == n)) = false; simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte]
  exact withFreshTaskScopeM_error_cc g "Choose a color (mode 0-4 or color name)" _
    ((answerChooseOption_chooseCommanderColor_eq_basic_cc _ p _ cmdId rem .accept).trans
      (answerChooseOptionBasic_chooseCommanderColor_accept_error _ p cmdId rem))

/-- CR 105.4 / 903.4b: Out-of-range mode indices (`idx ≥ 5`) on a pending `chooseCommanderColor`
prompt are rejected by `applyActionFor`. -/
theorem applyActionFor_chooseMode_ge_five_chooseCommanderColor_error (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) (idx : Nat) (hge : 5 ≤ idx)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.chooseCommanderColor cmdId rem))) :
    g.applyActionFor p (.chooseMode idx) =
      .error "Choose white, blue, black, red, or green (0-4)" := by
  unfold applyActionFor
  rw [hpending]
  unfold answerResolutionChoice
  rw [hpending]
  have hpne : (p != p) = false := by
    cases p with | mk n => change (!(n == n)) = false; simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte]
  exact withFreshTaskScopeM_error_cc g "Choose white, blue, black, red, or green (0-4)" _
    ((answerChooseOption_chooseCommanderColor_eq_basic_cc _ p _ cmdId rem (.mode idx)).trans
      (answerChooseOptionBasic_chooseCommanderColor_mode_ge_five_error _ p cmdId rem idx hge))

/-- CR 105.4 / 903.4b: Naming `"colorless"` (any case/whitespace variant) on a pending
`chooseCommanderColor` prompt is rejected by `applyActionFor`. -/
theorem applyActionFor_chooseName_colorless_chooseCommanderColor_error (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) (s : String)
    (hlow : s.trimAscii.toString.toLower = "colorless")
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.chooseCommanderColor cmdId rem))) :
    g.applyActionFor p (.chooseName s) = .error "Choose a color" := by
  unfold applyActionFor
  rw [hpending]
  unfold answerResolutionChoice
  rw [hpending]
  have hpne : (p != p) = false := by
    cases p with | mk n => change (!(n == n)) = false; simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte]
  exact withFreshTaskScopeM_error_cc g "Choose a color" _
    ((answerChooseOption_chooseCommanderColor_eq_basic_cc _ p _ cmdId rem (.name s)).trans
      (answerChooseOptionBasic_chooseCommanderColor_name_colorless_error _ p cmdId rem s hlow))

/-- CR 105.4 / 903.4b: Naming `"multicolored"` (any case/whitespace variant) on a pending
`chooseCommanderColor` prompt is rejected by `applyActionFor`. -/
theorem applyActionFor_chooseName_multicolored_chooseCommanderColor_error (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) (s : String)
    (hlow : s.trimAscii.toString.toLower = "multicolored")
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.chooseCommanderColor cmdId rem))) :
    g.applyActionFor p (.chooseName s) = .error "Choose a color" := by
  unfold applyActionFor
  rw [hpending]
  unfold answerResolutionChoice
  rw [hpending]
  have hpne : (p != p) = false := by
    cases p with | mk n => change (!(n == n)) = false; simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte]
  exact withFreshTaskScopeM_error_cc g "Choose a color" _
    ((answerChooseOption_chooseCommanderColor_eq_basic_cc _ p _ cmdId rem (.name s)).trans
      (answerChooseOptionBasic_chooseCommanderColor_name_multicolored_error _ p cmdId rem s hlow))

/-- CR 105.4 / 903.4b: Through top-level `Game.applyAction`, any accepted `Action.chooseMode`
or `Action.chooseName` on a pending `chooseCommanderColor` prompt selects one of the five
colors (never `"colorless"`, `"multicolored"`, or `idx ≥ 5`). -/
theorem applyAction_chooseCommanderColor_ok_implies_five_color (g g' : Game) (caller q : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId)
    (hover : g.over = false)
    (hpending : g.pending = .resolutionChoice q (.chooseOption (.chooseCommanderColor cmdId rem)))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    (∀ idx, g.applyAction caller (.chooseMode idx) = .ok g' →
      ∃ col : Color, idx = col.wubrgIndex ∧ idx < 5) ∧
    (∀ s, g.applyAction caller (.chooseName s) = .ok g' →
      ∃ col : Color, s.trimAscii.toString.toLower = col.englishName ∧
        s.trimAscii.toString.toLower ≠ "colorless" ∧
        s.trimAscii.toString.toLower ≠ "multicolored") := by
  have hraw : g.rawActor = some q := by
    unfold rawActor
    simp [hover, hpending, hlive]
  constructor
  · intro idx hok
    unfold applyAction at hok
    simp only [hover, Bool.false_eq_true, ↓reduceIte, hraw, hdec,
      bind, Except.bind] at hok
    exact (applyActionFor_chooseCommanderColor_ok_implies_five_color g g' q cmdId rem hpending).1 idx hok
  · intro s hok
    unfold applyAction at hok
    simp only [hover, Bool.false_eq_true, ↓reduceIte, hraw, hdec,
      bind, Except.bind] at hok
    exact (applyActionFor_chooseCommanderColor_ok_implies_five_color g g' q cmdId rem hpending).2 s hok

/-- CR 105.4 / 903.4b: Default / AI selection (`defaultChoiceAction`) on a pending
`chooseCommanderColor` prompt chooses `.chooseMode 0` (`.white`, one of the five colors). -/
theorem defaultChoiceAction_chooseCommanderColor_eq_mode_zero (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) (forAgent : Bool) :
    g.defaultChoiceAction p (.chooseOption (.chooseCommanderColor cmdId rem)) forAgent =
      .chooseMode 0 := rfl

private theorem effectPhasingAllows_chooseColorCommander_indefinite_cc (g : Game) (o : GameObject)
    (eid : EffectId) (owner : PlayerId)
    (hnonOneShot : (g.effectCreatedInfo? eid).all (fun info => !isOneShotEffectCause info.2) = true) :
    g.effectPhasingAllows o eid (.chooseColorCommander owner) .indefinite = true := by
  unfold effectPhasingAllows effectPhasingLockAllowsWith
  cases hinfo : g.effectCreatedInfo? eid with
  | none => rfl
  | some info =>
    rw [hinfo] at hnonOneShot
    have hnotOne : isOneShotEffectCause info.2 = false := by
      simpa [Option.all] using hnonOneShot
    simp [EffectDuration.isTimedResolvingDuration, hnotOne]

private theorem forIn'_range_one_id_cc {β : Type} (n : Nat) (hn : n = 1) (init : β)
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

private theorem forIn_range_one_id_cc {β : Type} (init : β)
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

private theorem array_filter_singleton_true_cc {α : Type} (x : α) (p : α → Bool) (hp : p x = true) :
    #[x].filter p = #[x] := by
  rw [← Array.toList_inj, Array.toList_filter]; simp [hp]

private theorem array_any_singleton_false_cc {α : Type} (x : α) (p : α → Bool) (hp : p x = false) :
    #[x].any p 0 1 = false := by
  change #[x].any p = false
  rw [← Array.any_toList]; simp [hp]

private theorem array_find?_singleton_true_cc {α : Type} (x : α) (p : α → Bool) (hp : p x = true) :
    #[x].find? p = some x := by
  unfold Array.find?
  simp [List.forIn_toArray, hp]

private theorem evalLayer5Slow_singleton_chooseColorCommander_cc
    (g : Game) (peerColorOf : GameObject → ColorSet) (o : GameObject)
    (initCols : ColorSet) (eid : EffectId) (owner : PlayerId) (col : Color)
    (heff : g.activeEffects =
      #[(eid, .layered (.chooseColorCommander owner) (.colors .set (ColorSet.singleton col) ColorSet.empty) .indefinite)])
    (hnonOneShot : (g.effectCreatedInfo? eid).all (fun info => !isOneShotEffectCause info.2) = true) :
    let matchesCmd :=
      o.isCommander && o.owner == owner && !isFaceDownMasked o && !isFaceDownExiled o &&
        o.printed.rulebreaker? == some .chooseCommanderColor
    g.evalLayer5Slow peerColorOf o initCols false true false g.battlefield (g.zoneObjects .command) =
      if matchesCmd then ColorSet.singleton col else initCols := by
  have hdur : g.durationActive .indefinite = true := by
    unfold durationActive
    rw [heff]
    rfl
  have hph : g.effectPhasingAllows o eid (.chooseColorCommander owner) .indefinite = true :=
    effectPhasingAllows_chooseColorCommander_indefinite_cc g o eid owner hnonOneShot
  have hsz1 : g.activeEffects.size = 1 := by rw [heff]; rfl
  have hget0 : ∀ h0 : 0 < g.activeEffects.size, g.activeEffects[0]'h0 =
      (eid, .layered (.chooseColorCommander owner) (.colors .set (ColorSet.singleton col) ColorSet.empty) .indefinite) := by
    intro h0
    simp [heff]
  unfold evalLayer5Slow
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [forIn'_range_one_id_cc g.activeEffects.size hsz1]
  simp only [hget0, hdur, hph, Bool.and_true, ↓reduceIte, Id.run, Pure.pure, Bind.bind,
    Array.push_empty, List.isEmpty_toArray, List.isEmpty_cons, List.size_toArray,
    List.length_singleton, Bool.false_eq_true]
  have hlt2 : (1 < 2) = true := by decide
  simp only [hlt2, ↓reduceIte, List.size_toArray, List.length_singleton]
  rw [forIn_range_one_id_cc]
  cases hm : (o.isCommander && o.owner == owner && !isFaceDownMasked o && !isFaceDownExiled o &&
      o.printed.rulebreaker? == some .chooseCommanderColor)
  · simp only [Bool.false_eq_true, ↓reduceIte, Id.run, Pure.pure]
    rfl
  · simp only [↓reduceIte, Id.run, Pure.pure]
    rw [array_filter_singleton_true_cc _ _ rfl]
    simp only [List.size_toArray, List.length_singleton, Nat.zero_lt_one, ↓reduceDIte]
    rw [array_find?_singleton_true_cc _ _ (by
      rw [array_any_singleton_false_cc _ _ (by simp)]
      rfl)]
    simp only [Option.getD_some, ColorSetMod.apply]
    cases col <;> rfl

private theorem bf_any_staticCol_false_cc (g : Game) (f : GameObject → StaticAbility → Bool)
    (hf : ∀ src ab, f src ab = true → staticHasColorMod ab = true)
    (hbfNoStat : ∀ src ∈ g.battlefield.toList, src.status.faceDown = true ∨
      ∀ ab ∈ (g.fastBaseCard false src).staticAbilities.toList, staticHasColorMod ab = false) :
    g.battlefield.any (fun src =>
      !src.status.faceDown &&
        let bc := g.fastBaseCard false src
        !bc.staticAbilities.isEmpty && bc.staticAbilities.any (f src)) = false := by
  rw [← Array.any_toList, List.any_eq_false]
  intro src hmem
  rcases hbfNoStat src hmem with hfdS | hnoS
  · simp [hfdS]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', not_and]
    intro _ _ hany
    rw [← Array.any_toList, List.any_eq_true] at hany
    rcases hany with ⟨ab, habMem, habRes⟩
    exact absurd (hf src ab habRes) (by rw [hnoS ab habMem]; decide)

private theorem evalLayer5Step_chooseColorCommander_cc (g : Game)
    (peerColorOf : GameObject → ColorSet) (o : GameObject)
    (eid : EffectId) (owner : PlayerId) (col : Color)
    (hlki : o.isLkiSnapshot = false)
    (heff : g.activeEffects =
      #[(eid, .layered (.chooseColorCommander owner) (.colors .set (ColorSet.singleton col) ColorSet.empty) .indefinite)])
    (hnonOneShot : (g.effectCreatedInfo? eid).all (fun info => !isOneShotEffectCause info.2) = true)
    (hbfNoStat : ∀ src ∈ g.battlefield.toList, src.status.faceDown = true ∨
      ∀ ab ∈ (g.fastBaseCard false src).staticAbilities.toList, staticHasColorMod ab = false)
    (hcmdNoStat : ∀ src ∈ (g.zoneObjects .command).toList,
      ∀ ab ∈ src.printed.staticAbilities.toList, staticHasColorMod ab = false) :
    g.evalLayer5Step peerColorOf o =
      if (o.isCommander && o.owner == owner && !isFaceDownMasked o && !isFaceDownExiled o &&
          o.printed.rulebreaker? == some .chooseCommanderColor)
      then ColorSet.singleton col else g.baseColorsL5 o := by
  have hls : g.layerSummary = { hasColor := true } := by
    unfold layerSummary; rw [heff]; rfl
  have hcmdFalse : (g.zoneObjects .command).any (fun src =>
      !src.printed.staticAbilities.isEmpty &&
        isCommandActiveCard src src.printed &&
        src.printed.staticAbilities.any staticHasColorMod) = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro src hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true', not_and]
    intro _ hany
    rw [← Array.any_toList, List.any_eq_true] at hany
    rcases hany with ⟨ab, habMem, habRes⟩
    exact absurd habRes (by rw [hcmdNoStat src hmem ab habMem]; decide)
  unfold evalLayer5Step
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hls]
  rw [bf_any_staticCol_false_cc g _ (fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).2) hbfNoStat, hcmdFalse]
  simp only [Bool.or_false, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact evalLayer5Slow_singleton_chooseColorCommander_cc g peerColorOf o (g.baseColorsL5 o)
    eid owner col heff hnonOneShot

/-- CR 105.4 / 903.4b / 613.1e: Once a player chooses color `col` for their
`RulebreakerSpec.chooseCommanderColor` commander (e.g. *Clara Oswald*), `Game.colors o`
evaluates to `ColorSet.singleton col` in **every zone** (`.command`, `.stack`,
`.battlefield`, `.graveyard`, `.exile`, `.hand`, `.library`, etc.) — making the commander
monocolored of `col` and never colorless. -/
theorem colors_chooseColorCommander_all_zones (g : Game) (o : GameObject)
    (eid : EffectId) (owner : PlayerId) (col : Color)
    (hlki : o.isLkiSnapshot = false)
    (hcmd : o.isCommander = true)
    (hown : o.owner = owner)
    (hfd : isFaceDownMasked o = false)
    (hfde : isFaceDownExiled o = false)
    (hrb : o.printed.rulebreaker? = some .chooseCommanderColor)
    (heff : g.activeEffects =
      #[(eid, .layered (.chooseColorCommander owner) (.colors .set (ColorSet.singleton col) ColorSet.empty) .indefinite)])
    (hnonOneShot : (g.effectCreatedInfo? eid).all (fun info => !isOneShotEffectCause info.2) = true)
    (hbfNoStat : ∀ src ∈ g.battlefield.toList, src.status.faceDown = true ∨
      ∀ ab ∈ (g.fastBaseCard false src).staticAbilities.toList, staticHasColorMod ab = false)
    (hcmdNoStat : ∀ src ∈ (g.zoneObjects .command).toList,
      ∀ ab ∈ src.printed.staticAbilities.toList, staticHasColorMod ab = false) :
    g.colors o = ColorSet.singleton col ∧
    (g.colors o).isColorless = false ∧
    (g.colors o).isMonocolored = true ∧
    (g.colors o).contains col = true := by
  have hcol : g.colors o = ColorSet.singleton col := by
    unfold colors evalLayer5Aux
    rw [evalLayer5Step_chooseColorCommander_cc g _ o eid owner col hlki heff hnonOneShot hbfNoStat hcmdNoStat]
    have hownB : (o.owner == owner) = true := by
      rw [hown]; cases owner with | mk n => exact beq_self_eq_true n
    have hrbB : (o.printed.rulebreaker? == some .chooseCommanderColor) = true := by rw [hrb]; decide
    simp [hcmd, hownB, hfd, hfde, hrbB]
  refine ⟨hcol, ?_, ?_, ?_⟩
  · rw [hcol]; cases col <;> decide
  · rw [hcol]; cases col <;> decide
  · rw [hcol]; cases col <;> decide

/-- CR 105.4 / 708.2a: Even when a player chose a color for their `chooseCommanderColor`
commander before the game begins, if that commander is face-down masked (`isFaceDownMasked o = true`),
the `.chooseColorCommander` Layer-5 effect does not apply and it remains colorless. -/
theorem colors_chooseColorCommander_faceDown_colorless (g : Game) (o : GameObject)
    (eid : EffectId) (owner : PlayerId) (col : Color)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = true)
    (heff : g.activeEffects =
      #[(eid, .layered (.chooseColorCommander owner) (.colors .set (ColorSet.singleton col) ColorSet.empty) .indefinite)])
    (hnonOneShot : (g.effectCreatedInfo? eid).all (fun info => !isOneShotEffectCause info.2) = true)
    (hbfNoStat : ∀ src ∈ g.battlefield.toList, src.status.faceDown = true ∨
      ∀ ab ∈ (g.fastBaseCard false src).staticAbilities.toList, staticHasColorMod ab = false)
    (hcmdNoStat : ∀ src ∈ (g.zoneObjects .command).toList,
      ∀ ab ∈ src.printed.staticAbilities.toList, staticHasColorMod ab = false) :
    g.colors o = ColorSet.empty := by
  unfold colors evalLayer5Aux
  rw [evalLayer5Step_chooseColorCommander_cc g _ o eid owner col hlki heff hnonOneShot hbfNoStat hcmdNoStat]
  simp [hfd, baseColorsL5, hlki]

/-- CR 105.4 / 903.4b: Any object that is NOT a `chooseCommanderColor` commander owned by
`owner` (such as a partner commander like *The Tenth Doctor*, a non-commander card, or an
opponent's commander) is unaffected by `ObjectScope.chooseColorCommander owner`. -/
theorem colors_chooseColorCommander_nonMatching_unaffected (g : Game) (o : GameObject)
    (eid : EffectId) (owner : PlayerId) (col : Color)
    (hlki : o.isLkiSnapshot = false)
    (hnonMatch : o.isCommander = false ∨ o.owner ≠ owner ∨
      o.printed.rulebreaker? ≠ some .chooseCommanderColor)
    (heff : g.activeEffects =
      #[(eid, .layered (.chooseColorCommander owner) (.colors .set (ColorSet.singleton col) ColorSet.empty) .indefinite)])
    (hnonOneShot : (g.effectCreatedInfo? eid).all (fun info => !isOneShotEffectCause info.2) = true)
    (hbfNoStat : ∀ src ∈ g.battlefield.toList, src.status.faceDown = true ∨
      ∀ ab ∈ (g.fastBaseCard false src).staticAbilities.toList, staticHasColorMod ab = false)
    (hcmdNoStat : ∀ src ∈ (g.zoneObjects .command).toList,
      ∀ ab ∈ src.printed.staticAbilities.toList, staticHasColorMod ab = false) :
    g.colors o = g.baseColorsL5 o := by
  have hmFalse : (o.isCommander && o.owner == owner && !isFaceDownMasked o && !isFaceDownExiled o &&
      o.printed.rulebreaker? == some .chooseCommanderColor) = false := by
    rcases hnonMatch with hnc | hno | hnr
    · simp [hnc]
    · have hownF : (o.owner == owner) = false := by
        cases h1 : o.owner with | mk a => cases owner with | mk b =>
          rw [h1] at hno
          have hab : a ≠ b := fun h => hno (by subst h; rfl)
          change (a == b) = false
          simp [hab]
      simp [hownF]
    · have hrbF : (o.printed.rulebreaker? == some .chooseCommanderColor) = false := by
        cases h1 : o.printed.rulebreaker? with
        | none => decide
        | some rb =>
          rw [h1] at hnr
          cases rb with
          | chooseCommanderColor => exact absurd rfl hnr
          | noMaxDeckSize => rfl
          | anyColorIdentity _ _ => rfl
          | extraColorFor _ _ => rfl
      simp [hrbF]
  unfold colors evalLayer5Aux
  rw [evalLayer5Step_chooseColorCommander_cc g _ o eid owner col hlki heff hnonOneShot hbfNoStat hcmdNoStat]
  simp [hmFalse]

private structure SameCoreObjFields (a b : GameObject) : Prop where
  id : a.id = b.id
  owner : a.owner = b.owner
  isCommander : a.isCommander = b.isCommander
  zone : a.zone = b.zone
  printed : a.printed = b.printed
  isLkiSnapshot : a.isLkiSnapshot = b.isLkiSnapshot
  faceDown : a.status.faceDown = b.status.faceDown

private theorem sameCoreObjFields_refl (a : GameObject) : SameCoreObjFields a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sameCoreObjFields_trans {a b c : GameObject}
    (h1 : SameCoreObjFields a b) (h2 : SameCoreObjFields b c) :
    SameCoreObjFields a c :=
  ⟨h1.id.trans h2.id, h1.owner.trans h2.owner, h1.isCommander.trans h2.isCommander,
   h1.zone.trans h2.zone, h1.printed.trans h2.printed, h1.isLkiSnapshot.trans h2.isLkiSnapshot,
   h1.faceDown.trans h2.faceDown⟩

private structure SameCoreState (g1 g2 : Game) : Prop where
  players : g2.players = g1.players
  result : g2.result = g1.result
  activeEffects : g2.activeEffects = g1.activeEffects
  events : g2.events = g1.events
  stateIndex : g2.stateIndex = g1.stateIndex
  nextEffectId : g2.nextEffectId = g1.nextEffectId
  currentBatch : g2.currentBatch = g1.currentBatch
  delayedTriggers : g2.delayedTriggers = g1.delayedTriggers
  pendingPfeCheck : g2.pendingPfeCheck = g1.pendingPfeCheck
  objsSize : g2.objects.size = g1.objects.size
  objsCore : ∀ (k : Nat) (hk : k < g1.objects.size),
    SameCoreObjFields g1.objects[k] (g2.objects[k]'(objsSize ▸ hk))

private theorem sameCoreState_refl (g : Game) : SameCoreState g g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => sameCoreObjFields_refl _⟩

private theorem sameCoreState_trans {g1 g2 g3 : Game}
    (h1 : SameCoreState g1 g2) (h2 : SameCoreState g2 g3) :
    SameCoreState g1 g3 :=
  { players := h2.players.trans h1.players
    result := h2.result.trans h1.result
    activeEffects := h2.activeEffects.trans h1.activeEffects
    events := h2.events.trans h1.events
    stateIndex := h2.stateIndex.trans h1.stateIndex
    nextEffectId := h2.nextEffectId.trans h1.nextEffectId
    currentBatch := h2.currentBatch.trans h1.currentBatch
    delayedTriggers := h2.delayedTriggers.trans h1.delayedTriggers
    pendingPfeCheck := h2.pendingPfeCheck.trans h1.pendingPfeCheck
    objsSize := h2.objsSize.trans h1.objsSize
    objsCore := fun k hk =>
      sameCoreObjFields_trans (h1.objsCore k hk) (h2.objsCore k (h1.objsSize ▸ hk)) }

private theorem setObjectAt_sameCoreState_cc (g : Game) (i : Nat) (o : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (hcore : SameCoreObjFields g.objects[i] o) :
    SameCoreState g (g.setObjectAt i o hi hid hzone) :=
  { players := rfl
    result := rfl
    activeEffects := rfl
    events := rfl
    stateIndex := rfl
    nextEffectId := rfl
    currentBatch := rfl
    delayedTriggers := rfl
    pendingPfeCheck := rfl
    objsSize := by simp [setObjectAt]
    objsCore := fun k hk => by
      simp only [setObjectAt, Array.getElem_set]
      split
      · rename_i heq; subst heq; exact hcore
      · exact sameCoreObjFields_refl _ }

private theorem setPhasedFields_sameCoreState_cc (g : Game) (oid : ObjectId)
    (pIdx? : Option Nat) (pCtrl? : Option PlayerId) :
    SameCoreState g (setPhasedFields g oid pIdx? pCtrl?) := by
  unfold setPhasedFields
  split
  · apply setObjectAt_sameCoreState_cc
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact sameCoreState_refl _

private theorem updatePhasedOutTracking_sameCoreState_cc (g g1 : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    SameCoreState g1 (updatePhasedOutTracking g g1 c evIdx?) := by
  unfold updatePhasedOutTracking
  split
  · split
    · exact setPhasedFields_sameCoreState_cc ..
    · exact sameCoreState_refl _
  · split
    · exact sameCoreState_refl _
    · dsimp only; split
      · split
        · exact setPhasedFields_sameCoreState_cc ..
        · exact sameCoreState_trans (setPhasedFields_sameCoreState_cc ..)
            (setPhasedFields_sameCoreState_cc ..)
      · exact sameCoreState_trans (setPhasedFields_sameCoreState_cc ..)
          (setPhasedFields_sameCoreState_cc ..)
  · split
    · exact sameCoreState_refl _
    · exact sameCoreState_trans (setPhasedFields_sameCoreState_cc ..)
        (setPhasedFields_sameCoreState_cc ..)
  · split
    · dsimp only; split
      · exact setPhasedFields_sameCoreState_cc ..
      · exact sameCoreState_trans (setPhasedFields_sameCoreState_cc ..)
          (setPhasedFields_sameCoreState_cc ..)
    · split
      · exact setPhasedFields_sameCoreState_cc ..
      · exact sameCoreState_refl _
  · exact sameCoreState_refl _

private theorem syncBattlefieldControlChanges_sameCoreState_cc (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat := none) :
    SameCoreState g2 (syncBattlefieldControlChanges g2 c preBf evIdx?) := by
  unfold syncBattlefieldControlChanges
  extract_lets nonInitMatId?
  rw [← Array.foldl_toList]
  generalize (g2.zoneObjects .battlefield).toList = xs
  have hfold : ∀ (ls : List GameObject) (acc : Game),
      SameCoreState g2 acc →
      SameCoreState g2 (ls.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) acc) := by
    intro ls
    induction ls with
    | nil => intro acc h; exact h
    | cons o' rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      unfold syncBattlefieldControlChangesStep
      extract_lets res sick' cc' echo' echoIdx'
      split
      · split
        · refine sameCoreState_trans hacc ?_
          apply setObjectAt_sameCoreState_cc
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact hacc
      · exact hacc
  exact hfold xs g2 (sameCoreState_refl g2)

private theorem applyChange_sameCoreState_step_cc (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    SameCoreState
      (match c with
       | .rules r => g.applyRulesEvent r evIdx?
       | .engine e => g.applyEngineChange e evIdx?)
      (g.applyChange c evIdx?) := by
  unfold applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hg1' : SameCoreState g1 g1' := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => exact sameCoreState_refl g1
    | some p =>
      dsimp only
      split
      · apply setObjectAt_sameCoreState_cc
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact sameCoreState_refl g1
  have hg2 : SameCoreState g1 g2 :=
    sameCoreState_trans hg1' (updatePhasedOutTracking_sameCoreState_cc g g1' c evIdx?)
  by_cases hmay : (!mayAffectLayer2) = true
  · simp only [hmay, ↓reduceIte]; exact hg2
  · simp only [hmay]
    exact sameCoreState_trans hg2 (syncBattlefieldControlChanges_sameCoreState_cc g2 c preBf evIdx?)

end Game

namespace Start

private theorem allocObject_preserves_coreInv_cc {g : Game} (card : CardDef) (pid : PlayerId)
    (zone : Zone) (isCommander : Bool := false)
    (hinv : g.CoreInv) :
    (g.allocObject card pid zone (isCommander := isCommander)).1.CoreInv := by
  unfold Game.allocObject
  dsimp only
  exact Game.change_materializeObject_preserves_coreInv _ none true hinv

private theorem allocObject_command_has_commander_cc (g : Game) (card : CardDef) (pid : PlayerId)
    (hinv : g.CoreInv) :
    let res := g.allocObject card pid .command (isCommander := true)
    res.1.findObject? res.2.id = some res.2 ∧
      res.2.owner = pid ∧ res.2.isCommander = true ∧ res.2.zone = .command ∧ res.2.printed = card := by
  dsimp only
  let oid : ObjectId := ⟨g.nextObjectId⟩
  let obj : GameObject := {
    id := oid, printed := card, owner := pid, controller := none,
    defaultController := none, zone := .command, status := {},
    timestamp := g.timestamp + 1, isCommander := true
  }
  have hfind : (g.allocObject card pid .command (isCommander := true)).1.findObject?
      (g.allocObject card pid .command (isCommander := true)).2.id =
      some (g.allocObject card pid .command (isCommander := true)).2 := by
    unfold Game.allocObject
    dsimp only
    rw [Game.object_id]
    unfold Game.object
    exact (Option.some_get (g.change_materializeObject_hasObject obj)).symm
  have hmem : (g.allocObject card pid .command (isCommander := true)).2 ∈
      (g.allocObject card pid .command (isCommander := true)).1.objects := by
    unfold Game.findObject? at hfind
    cases hidx : (g.allocObject card pid .command (isCommander := true)).1.findObjectIdx? _ with
    | none => rw [hidx] at hfind; cases hfind
    | some idx =>
      rw [hidx] at hfind
      exact Array.mem_of_getElem? hfind
  have hidEq : (g.allocObject card pid .command (isCommander := true)).2.id = oid := by
    unfold Game.allocObject
    dsimp only
    exact Game.object_id _ _ (g.change_materializeObject_hasObject obj)
  have hnotOld : ∀ x ∈ g.objects, x.id ≠ oid := by
    intro x hx heq
    have hlt := hinv.objIdBounds x hx
    have hraw : x.id.raw = g.nextObjectId := congrArg ObjectId.raw heq
    omega
  have hfindNone : g.findObject? oid = none := by
    cases hf : g.findObject? oid with
    | none => rfl
    | some x =>
      have hxm : x ∈ g.objects := by
        unfold Game.findObject? at hf
        cases hi : g.findObjectIdx? oid with
        | none => rw [hi] at hf; cases hf
        | some i => rw [hi] at hf; exact Array.mem_of_getElem? hf
      have hxid : x.id = oid := Game.findObject?_get_id g oid x hf
      exact absurd hxid (hnotOld x hxm)
  have hresEq :
      (g.allocObject card pid .command (isCommander := true)).2.owner = pid ∧
      (g.allocObject card pid .command (isCommander := true)).2.isCommander = true ∧
      (g.allocObject card pid .command (isCommander := true)).2.zone = .command ∧
      (g.allocObject card pid .command (isCommander := true)).2.printed = card := by
    let gPush := g.pushEvent (GameEvent.engine g.turnNumber (.materializeObject obj none true))
    let fresh : GameObject := {
      obj with
      timestamp := if obj.timestamp == 0 then gPush.timestamp + 1 else obj.timestamp
      defaultController := if obj.zone == .battlefield then obj.defaultController.orElse (fun _ => obj.controller) else none
      attachedTo := if obj.zone == .battlefield then obj.attachedTo else none
      chosenX := if obj.zone == .stack then obj.chosenX else none
      entryEventIdx := some g.events.size
    }
    have hAllocEq : (g.allocObject card pid .command (isCommander := true)).1 =
        gPush.applyChange (.engine (.materializeObject obj none true)) (some g.events.size) := by
      unfold Game.allocObject Game.change Game.applyEngineEvent
      dsimp only [GameEvent.change]
      have hisInit : (true && (g.findObject? oid).isNone) = true := by rw [hfindNone]; rfl
      change (g.pushEvent (GameEvent.engine g.turnNumber
          (.materializeObject obj none (true && (g.findObject? oid).isNone)))).applyChange
          (.engine (.materializeObject obj none (true && (g.findObject? oid).isNone)))
          (some g.events.size) = _
      rw [hisInit]
    have hscs := Game.applyChange_sameCoreState_step_cc gPush
      (.engine (.materializeObject obj none true)) (some g.events.size)
    dsimp only at hscs
    let g1 := gPush.applyEngineChange (.materializeObject obj none true) (some g.events.size)
    have hg1Objs : g1.objects = (gPush.putObject fresh).objects := by
      unfold g1 Game.applyEngineChange Game.applyObjectOrStackChange
        Game.applyMaterializeObject Game.insertIntoZoneList
      dsimp only [obj, fresh, gPush]
      rfl
    rw [hAllocEq] at hmem
    rcases Array.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
    have hk1 : k < g1.objects.size := hscs.objsSize ▸ hk
    have hcore := hscs.objsCore k hk1
    rw [hgk] at hcore
    have hmem1 : g1.objects[k]'hk1 ∈ (gPush.putObject fresh).objects := by
      rw [← hg1Objs]; exact Array.getElem_mem hk1
    have hputMem : ∀ (st : Game) (newO o : GameObject),
        o ∈ (st.putObject newO).objects → o ∈ st.objects ∨ o = newO := by
      intro st newO o ho
      unfold Game.putObject at ho
      dsimp only at ho
      split at ho
      · dsimp only at ho
        rcases Array.mem_or_eq_of_mem_set ho with h1 | rfl
        · left; split at h1 <;> exact h1
        · exact Or.inr rfl
      · dsimp only at ho
        rcases Array.mem_push.mp ho with h1 | rfl
        · left; split at h1 <;> exact h1
        · exact Or.inr rfl
    rcases hputMem gPush fresh _ hmem1 with hold | heq
    · have hid1 : (g1.objects[k]'hk1).id = oid := hcore.id.trans hidEq
      exact absurd hid1 (hnotOld _ hold)
    · rw [heq] at hcore
      exact ⟨hcore.owner.symm, hcore.isCommander.symm, hcore.zone.symm, hcore.printed.symm⟩
  exact ⟨hfind, hresEq.1, hresEq.2.1, hresEq.2.2.1, hresEq.2.2.2⟩

/-- CR 105.4 / 903.6: When `Start.materializeSeat` succeeds for a seat whose final commander
carries `RulebreakerSpec.chooseCommanderColor` (e.g. `#[claraOswald]` or
`#[theTenthDoctor, claraOswald]`), the materialized game contains that commander in `.command`
with `isCommander = true`, `owner = ⟨seatIdx⟩`, and `printed.rulebreaker? = some .chooseCommanderColor`,
ready for `Game.continuePregameCommanderColorsWith_opens_prompt`. -/
theorem materializeSeat_allocates_chooseCommanderColor {g g' : Game} {seatIdx : Nat}
    {seat : Seat} {teamSize : Nat} {prefixCmds : Array CardDef} {clara : CardDef}
    (hidx : seatIdx = g.players.size) (hinv : g.CoreInv)
    (hcmds : seat.commanders = prefixCmds.push clara)
    (hrb : clara.rulebreaker? = some .chooseCommanderColor)
    (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    ∃ (cmdId : ObjectId) (o : GameObject),
      g'.findObject? cmdId = some o ∧
      o.owner = ⟨seatIdx⟩ ∧
      o.isCommander = true ∧
      o.zone = .command ∧
      o.printed.rulebreaker? = some .chooseCommanderColor := by
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e => simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      simp only [hv] at h
      have hfold : ∃ gBefore : Game,
          gBefore.CoreInv ∧
          g' = (gBefore.allocObject clara ⟨seatIdx⟩ .command (isCommander := true)).1 := by
        have hbody : ∃ pl : Player,
            pl.id = ⟨seatIdx⟩ ∧ pl.library = #[] ∧ pl.hand = #[] ∧ pl.graveyard = #[] ∧
            g' = seat.commanders.foldl
              (fun g cmd => (g.allocObject cmd ⟨seatIdx⟩ .command (isCommander := true)).1)
              (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1)
                (g.change (.addPlayer pl))) := by
          cases hcomp : seat.companion with
          | none =>
            simp only [hcomp, pure, Except.pure, Except.ok.injEq] at h
            exact ⟨_, rfl, rfl, rfl, rfl, h.symm⟩
          | some comp =>
            simp only [hcomp] at h
            cases hvc : validateCompanion comp (seat.deck ++ seat.commanders) with
            | error e => simp [hvc, throw, throwThe, MonadExceptOf.throw] at h
            | ok u2 =>
              simp only [hvc, pure, Except.pure, Except.ok.injEq] at h
              exact ⟨_, rfl, rfl, rfl, rfl, h.symm⟩
        rcases hbody with ⟨pl, hid, hlib, hhand, hgy, hg'⟩
        have hinv1 : (g.change (.addPlayer pl)).CoreInv :=
          Game.change_addPlayer_preserves_coreInv pl (by rw [hid]; exact hidx) hlib hhand hgy hinv
        have hfoldLib : ∀ (cards : Array CardDef) (st : Game), st.CoreInv →
            (cards.foldl (fun acc c => (acc.allocObject c ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) st).CoreInv := by
          intro cards st hst
          rw [← Array.foldl_toList]
          induction cards.toList generalizing st with
          | nil => exact hst
          | cons c rest ih =>
            simp only [List.foldl_cons]
            exact ih _ (allocObject_preserves_coreInv_cc c ⟨seatIdx⟩ (.library ⟨seatIdx⟩) false hst)
        have hfoldCmd : ∀ (cards : Array CardDef) (st : Game), st.CoreInv →
            (cards.foldl (fun acc c => (acc.allocObject c ⟨seatIdx⟩ .command (isCommander := true)).1) st).CoreInv := by
          intro cards st hst
          rw [← Array.foldl_toList]
          induction cards.toList generalizing st with
          | nil => exact hst
          | cons c rest ih =>
            simp only [List.foldl_cons]
            exact ih _ (allocObject_preserves_coreInv_cc c ⟨seatIdx⟩ .command true hst)
        have hinv2 := hfoldLib seat.deck _ hinv1
        have hinv3 := hfoldCmd prefixCmds _ hinv2
        rw [hcmds, Array.foldl_push] at hg'
        exact ⟨_, hinv3, hg'⟩
      rcases hfold with ⟨gBefore, hinvBefore, rfl⟩
      have ⟨hfind, hown, hcmd, hzone, hpr⟩ :=
        allocObject_command_has_commander_cc gBefore clara ⟨seatIdx⟩ hinvBefore
      exact ⟨(gBefore.allocObject clara ⟨seatIdx⟩ .command (isCommander := true)).2.id,
        (gBefore.allocObject clara ⟨seatIdx⟩ .command (isCommander := true)).2,
        hfind, hown, hcmd, hzone, by rw [hpr]; exact hrb⟩

end Start

/-! ### Section 6: Concrete End-to-End Non-Vacuity Witnesses (CR 105.4) -/

namespace Game

private def mkChooseColorCard (nm : String) (ct : CardType := .artifact) : CardDef :=
  { name := nm, types := #[ct] }

private def mkChooseColorBfObj (id : Nat) (owner : PlayerId) (card : CardDef) : GameObject :=
  { id := ⟨id⟩
    printed := card
    owner := owner
    controller := some owner
    defaultController := some owner
    zone := .battlefield
    status := {}
    timestamp := id + 1 }

private def concreteBaseTwoPlayerGame : Game :=
  { players := #[{ id := ⟨0⟩, name := "Alice" }, { id := ⟨1⟩, name := "Bob" }]
    objects := #[]
    nextObjectId := 2
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .precombatMain }

private theorem concrete_applyAction_resChoice_eq_cc (g : Game) (ch : ResolutionChoice) (a : Action)
    (hnonSpecial : a ≠ .concede ∧ (∀ ids, a ≠ .supplyOrder ids) ∧ (∀ i, a ≠ .supplyIndex i))
    (hover : g.over = false)
    (hpending : g.pending = .resolutionChoice ⟨0⟩ ch)
    (hlive : g.stillInGame ⟨0⟩ = true)
    (hdec : g.decidesFor ⟨0⟩ ⟨0⟩ = true) :
    g.applyAction ⟨0⟩ a = g.applyActionFor ⟨0⟩ a := by
  have hraw : g.rawActor = some ⟨0⟩ := by
    unfold rawActor
    simp [hover, hpending, hlive]
  cases a with
  | concede => exact absurd rfl hnonSpecial.1
  | supplyOrder ids => exact absurd rfl (hnonSpecial.2.1 ids)
  | supplyIndex i => exact absurd rfl (hnonSpecial.2.2 i)
  | _ =>
    unfold applyAction
    simp [hover, hraw, hdec, bind, Except.bind, pure, Except.pure]

private theorem isBattle_clean_artifact_cc (g : Game) (o : GameObject)
    (heff : g.activeEffects = #[])
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hlki : o.isLkiSnapshot = false)
    (hzone : o.zone = .battlefield)
    (hphased : o.status.phasedOut = false)
    (hbestow : o.status.bestowed = false)
    (hatt : o.attachedTo = none)
    (hfd : o.status.faceDown = false)
    (hroom : o.printed.isRoomCard = false)
    (hkw : o.printed.keywords = #[])
    (hsa : o.printed.staticAbilities = #[])
    (hct : o.status.chosenCardType = none)
    (htypes : o.printed.types = #[.artifact]) :
    g.isBattle o = false := by
  have hls : g.layerSummary = {} := by unfold layerSummary; simp [heff]
  have honBf : o.isOnBattlefield = true := by
    unfold GameObject.isOnBattlefield; simp [hzone, hphased]; rfl
  have hfast : g.fastBaseCard false o = o.printed := by
    unfold fastBaseCard; simp [hfd, hroom]
  have hreconf : g.isReconfiguredAttached o false = false := by
    unfold isReconfiguredAttached; simp [hatt]
  have hhas : ∀ pred, g.hasAnyL4StaticMatching o pred false = false := by
    intro pred
    unfold hasAnyL4StaticMatching
    simp [hbf, hcmd, hfast, hkw, hsa, CardDef.hasSimpleKeyword, KeywordAbility.hasSimple]
  unfold isBattle hasType types
  simp only [hlki, isBestowAura, hbestow, honBf, hls, hreconf, hhas, hfast,
    hfd, hsa, hct, htypes, CardDef.hasProtectionFromChosenCardType, hkw,
    Bool.false_and, Bool.false_or,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    array_contains_eq_any_cc, ← Array.any_toList]
  decide

private theorem currentKeywords_clean_artifact_cc (g : Game) (o : GameObject)
    (heff : g.activeEffects = #[])
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hscan : scanLayer6Board g {} #[] #[] .keywords o false = {})
    (hevs : g.events = #[])
    (hix : g.stateIndex = {})
    (hlki : o.isLkiSnapshot = false)
    (hzone : o.zone = .battlefield)
    (hfd : o.status.faceDown = false)
    (hsusp : o.status.suspected = false)
    (hcnts : o.status.counters = #[])
    (hkw : o.printed.keywords = #[])
    (hsa : o.printed.staticAbilities = #[])
    (hroom : o.printed.isRoomCard = false)
    (hnoStackAb : isStackAbilityObj o = false) :
    g.currentKeywords o = #[] := by
  have hls : g.layerSummary = {} := by unfold layerSummary; simp [heff]
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues isFaceDownMasked isFaceDownExiled
    simp [hls, hlki, hfd, hzone, hroom]
  have hoTcs : g.evalLayer3 o = #[] := by
    unfold evalLayer3; simp [hls]
  have hself : evalLayer6SelfPending g o false true true false false #[] = #[] := by
    unfold evalLayer6SelfPending isFaceDownMasked castForBlitzFast castForDashFast
    simp [hfd, hcnts, hsusp, hevs, hix]
  have hne : (Layer6Mode.keywords != Layer6Mode.statics) = true := rfl
  have hneFull : (Layer6Mode.keywords == Layer6Mode.full) = false := rfl
  have heqKw : (Layer6Mode.keywords == Layer6Mode.keywords) = true := rfl
  have hprep_props :
      let prep := evalLayer6Prepare g .keywords
        (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed
      prep.pending = #[] ∧ prep.isMaskedOrStripped = false ∧
      prep.trackKw = true ∧ prep.oTcs = #[] := by
    unfold evalLayer6Prepare evalLayer6PrepareCore
    simp only [hls, hbf, hcmd, hnoStackAb, hscan, hoTcs, hne, hneFull, heqKw, hfd, hsa, hself,
      isFaceDownMasked, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, Array.foldl_empty,
      and_self]
  rcases hprep_props with ⟨hpending, hmasked, htrack, htcs⟩
  unfold currentKeywords evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
  simp only [hlki, hbc, Bool.false_eq_true, ↓reduceIte]
  unfold runLayer6Entries
  rw [hpending]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  have hinitKw :
      (mkLayer6InitState .keywords
        (evalLayer6Prepare g .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).trackKw
        o o.printed
        (evalLayer6Prepare g .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).oTcs
        (evalLayer6Prepare g .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).intrinsicLandMana
        (evalLayer6Prepare g .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).mappedOwnStatics
        (evalLayer6Prepare g .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).isMaskedOrStripped
        (0, 0)).kw = #[] := by
    rw [htrack, htcs, hmasked]
    unfold mkLayer6InitState resolveProtectionKeywords
    simp [hkw]
  generalize mkLayer6InitState .keywords
        (evalLayer6Prepare g .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).trackKw
        o o.printed
        (evalLayer6Prepare g .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).oTcs
        (evalLayer6Prepare g .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).intrinsicLandMana
        (evalLayer6Prepare g .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).mappedOwnStatics
        (evalLayer6Prepare g .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).isMaskedOrStripped
        (0, 0) = initSt at hinitKw ⊢
  unfold finalizeLayer6State
  have hne1 : (Layer6Mode.keywords == Layer6Mode.statics) = false := rfl
  have hne2 : (Layer6Mode.keywords != Layer6Mode.full) = true := rfl
  simp only [hinitKw, Array.isEmpty_empty, Bool.not_true, Bool.and_false,
    hne1, hne2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Concrete end-to-end witness for resolution-time `PlayerOp.choose .you .color`:
`execPlayer` opens `Pending.resolutionChoice ⟨0⟩ (.chooseOption (.color 0 ...))`,
where `Game.applyAction` accepts all five colors (by mode `0`..`4` and by English
name, including mixed case `"Red"` and uppercase `"BLUE"`) while
rejecting `.chooseMode 5`, `"colorless"`, `"Colorless"`, `"multicolored"`,
`"Multicolored"`, `.decline`, and `.accept`. -/
theorem concrete_execPlayer_choose_color_witness :
    let g0 := concreteBaseTwoPlayerGame
    let ctx : InterpCtx := { controller := ⟨0⟩ }
    let gPrompt := (execPlayer g0 ctx (.choose .you .color)).1
    gPrompt.pending = .resolutionChoice ⟨0⟩
      (.chooseOption (.color 0 none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green")) ∧
    (∀ c : Color, (gPrompt.applyAction ⟨0⟩ (.chooseMode c.wubrgIndex)).isOk = true) ∧
    (∀ c : Color, (gPrompt.applyAction ⟨0⟩ (.chooseName c.englishName)).isOk = true) ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseName "Red")).isOk = true ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseName "BLUE")).isOk = true ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseMode 5)).isOk = false ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseName "colorless")).isOk = false ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseName "Colorless")).isOk = false ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseName "multicolored")).isOk = false ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseName "Multicolored")).isOk = false ∧
    (gPrompt.applyAction ⟨0⟩ .decline).isOk = false ∧
    (gPrompt.applyAction ⟨0⟩ .accept).isOk = false := by
  intro g0 ctx gPrompt
  have hch : (EvalExpr.evalPlayer g0 (interpEnv g0 ctx) .you).find? g0.stillInGame = some ⟨0⟩ := by
    unfold EvalExpr.evalPlayer EvalExpr.evalPlayerWith; decide
  have hgEq : gPrompt =
      g0.beginResolutionChoice ⟨0⟩
        (.chooseOption (.color 0 none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green"))
        s!"{g0.playerName ⟨0⟩} chooses a color" := by
    change (execPlayer g0 ctx (.choose .you .color)).1 = _
    rw [execPlayer_choose_color g0 ctx .you ⟨0⟩ hch]
  have hpend : gPrompt.pending = .resolutionChoice ⟨0⟩
      (.chooseOption (.color 0 none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green")) := by
    rw [hgEq]
    exact beginResolutionChoice_pending_cc g0 ⟨0⟩ _ _
  have hover : gPrompt.over = false := by rw [hgEq]; rfl
  have hlive : gPrompt.stillInGame ⟨0⟩ = true := by rw [hgEq]; decide
  have hdec : gPrompt.decidesFor ⟨0⟩ ⟨0⟩ = true := by
    rw [hgEq]; unfold decidesFor controllingPlayerOf? beginResolutionChoice; simp [g0]; rfl
  have hApp : ∀ a, (a ≠ .concede ∧ (∀ ids, a ≠ .supplyOrder ids) ∧ (∀ i, a ≠ .supplyIndex i)) →
      gPrompt.applyAction ⟨0⟩ a = gPrompt.applyActionFor ⟨0⟩ a :=
    fun a hns => concrete_applyAction_resChoice_eq_cc gPrompt _ a hns hover hpend hlive hdec
  refine ⟨hpend, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩]
    exact applyActionFor_chooseMode_color_valid gPrompt ⟨0⟩ _ _ _ rfl c hpend
  · intro c
    rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩]
    exact applyActionFor_chooseName_color_valid gPrompt ⟨0⟩ _ _ _ rfl c hpend
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩]
    unfold applyActionFor; dsimp only; rw [hpend]; dsimp only
    rw [answerResolutionChoice_manaColor_reduce_cc gPrompt ⟨0⟩ 0 _ _ _ (.name "Red") hpend]
    have hlow : "Red".trimAscii.toString.toLower = Color.red.englishName :=
      trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
    have hok := (answerChooseOptionBasic_color_ok_iff
      (({ gPrompt with taskInsertBase := some gPrompt.tasks.size }).change (.pending .none))
      (deliverColorChoiceResult (({ gPrompt with taskInsertBase := some gPrompt.tasks.size }).change (.pending .none)) ⟨0⟩ .red)
      ⟨0⟩ none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green" {} rfl (.name "Red")).mpr
      ⟨.red, Or.inr ⟨"Red", rfl, hlow⟩, rfl⟩
    rw [withFreshTaskScopeM_ok_cc gPrompt _ _ hok]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩]
    unfold applyActionFor; dsimp only; rw [hpend]; dsimp only
    rw [answerResolutionChoice_manaColor_reduce_cc gPrompt ⟨0⟩ 0 _ _ _ (.name "BLUE") hpend]
    have hlow : "BLUE".trimAscii.toString.toLower = Color.blue.englishName :=
      trimAscii_toString_toLower_eq_no_ws_cc _ _ (by decide) (by decide)
    have hok := (answerChooseOptionBasic_color_ok_iff
      (({ gPrompt with taskInsertBase := some gPrompt.tasks.size }).change (.pending .none))
      (deliverColorChoiceResult (({ gPrompt with taskInsertBase := some gPrompt.tasks.size }).change (.pending .none)) ⟨0⟩ .blue)
      ⟨0⟩ none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green" {} rfl (.name "BLUE")).mpr
      ⟨.blue, Or.inr ⟨"BLUE", rfl, hlow⟩, rfl⟩
    rw [withFreshTaskScopeM_ok_cc gPrompt _ _ hok]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      applyActionFor_chooseMode_color_ge_five_error gPrompt ⟨0⟩ _ _ _ rfl (Nat.le_refl 5) hpend]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      applyActionFor_chooseName_color_colorless_error gPrompt ⟨0⟩ _ _ _ rfl hpend]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      (applyActionFor_chooseName_color_variants_error gPrompt ⟨0⟩ _ _ _ rfl hpend).1]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      applyActionFor_chooseName_color_multicolored_error gPrompt ⟨0⟩ _ _ _ rfl hpend]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      (applyActionFor_chooseName_color_variants_error gPrompt ⟨0⟩ _ _ _ rfl hpend).2.2.1]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      applyActionFor_decline_color_error gPrompt ⟨0⟩ _ _ _ rfl hpend]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      applyActionFor_accept_color_error gPrompt ⟨0⟩ _ _ _ rfl hpend]; rfl

private theorem applyActionFor_colorOrColorless_mode_five_ok_cc (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hallow : addSpec.allowColorless = true)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    (g.applyActionFor p (.chooseMode 5)).isOk = true := by
  unfold applyActionFor; dsimp only; rw [hpending]; dsimp only
  rw [answerResolutionChoice_manaColor_reduce_cc g p 0 restriction? prompt addSpec (.mode 5) hpending]
  have hok :
      (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none)).answerChooseOptionBasic
        p (.color 0 restriction? prompt addSpec) (.mode 5) =
      .ok (deliverColorlessChoiceResult (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none)) p) :=
    answerChooseOption_colorOrColorless_mode_five_ok _ p none restriction? prompt addSpec hallow
  rw [withFreshTaskScopeM_ok_cc g _ _ hok]; rfl

private theorem applyActionFor_colorOrColorless_name_colorless_ok_cc (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hallow : addSpec.allowColorless = true)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    (g.applyActionFor p (.chooseName "colorless")).isOk = true := by
  unfold applyActionFor; dsimp only; rw [hpending]; dsimp only
  rw [answerResolutionChoice_manaColor_reduce_cc g p 0 restriction? prompt addSpec (.name "colorless") hpending]
  have hok :
      (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none)).answerChooseOptionBasic
        p (.color 0 restriction? prompt addSpec) (.name "colorless") =
      .ok (deliverColorlessChoiceResult (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none)) p) :=
    answerChooseOption_colorOrColorless_name_colorless_ok _ p none restriction? prompt addSpec hallow
  rw [withFreshTaskScopeM_ok_cc g _ _ hok]; rfl

private theorem applyActionFor_colorOrColorless_decline_ok_cc (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hallow : addSpec.allowColorless = true)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    (g.applyActionFor p .decline).isOk = true := by
  unfold applyActionFor; dsimp only; unfold decline; rw [hpending]; dsimp only
  rw [answerResolutionChoice_manaColor_reduce_cc g p 0 restriction? prompt addSpec .decline hpending]
  have hok :
      (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none)).answerChooseOptionBasic
        p (.color 0 restriction? prompt addSpec) .decline =
      .ok (deliverColorlessChoiceResult (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none)) p) :=
    answerChooseOption_colorOrColorless_decline_ok _ p none restriction? prompt addSpec hallow
  rw [withFreshTaskScopeM_ok_cc g _ _ hok]; rfl

private theorem applyActionFor_colorOrColorless_name_multicolored_error_cc (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hallow : addSpec.allowColorless = true)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.applyActionFor p (.chooseName "multicolored") = .error "Choose a color" := by
  unfold applyActionFor; dsimp only; rw [hpending]; dsimp only
  rw [answerResolutionChoice_manaColor_reduce_cc g p 0 restriction? prompt addSpec (.name "multicolored") hpending]
  have herr :
      (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none)).answerChooseOptionBasic
        p (.color 0 restriction? prompt addSpec) (.name "multicolored") =
      .error "Choose a color" :=
    answerChooseOption_colorOrColorless_name_multicolored_error _ p none restriction? prompt addSpec hallow
  exact withFreshTaskScopeM_error_cc g _ _ herr

private theorem applyActionFor_colorOrColorless_mode_ge_six_error_cc (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hallow : addSpec.allowColorless = true) {idx : Nat} (hge : 6 ≤ idx)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.applyActionFor p (.chooseMode idx) =
      .error "Choose white, blue, black, red, green (0-4), or colorless (5 / decline)" := by
  unfold applyActionFor; dsimp only; rw [hpending]; dsimp only
  rw [answerResolutionChoice_manaColor_reduce_cc g p 0 restriction? prompt addSpec (.mode idx) hpending]
  have herr :
      (({ g with taskInsertBase := some g.tasks.size }).change (.pending .none)).answerChooseOptionBasic
        p (.color 0 restriction? prompt addSpec) (.mode idx) =
      .error "Choose white, blue, black, red, green (0-4), or colorless (5 / decline)" :=
    answerChooseOption_colorOrColorless_mode_ge_six_error _ p none restriction? prompt addSpec hallow hge
  exact withFreshTaskScopeM_error_cc g _ _ herr

/-- Concrete CR 101.1 contrast witness for `PlayerOp.choose .you .colorOrColorless`
(*Giver of Runes*): `.chooseMode 5`, `.chooseName "colorless"`, and `.decline`
succeed (delivering `chosenColor? := none`), while `.chooseName "multicolored"` and
`.chooseMode 6` are still rejected. -/
theorem concrete_execPlayer_choose_colorOrColorless_witness :
    let g0 := concreteBaseTwoPlayerGame
    let ctx : InterpCtx := { controller := ⟨0⟩ }
    let gPrompt := (execPlayer g0 ctx (.choose .you .colorOrColorless)).1
    gPrompt.pending = .resolutionChoice ⟨0⟩
      (.chooseOption (.color 0 none "choose a color (0-4) or decline for colorless" { allowColorless := true })) ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseMode 5)).isOk = true ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseName "colorless")).isOk = true ∧
    (gPrompt.applyAction ⟨0⟩ .decline).isOk = true ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseName "multicolored")).isOk = false ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseMode 6)).isOk = false := by
  intro g0 ctx gPrompt
  have hch : (EvalExpr.evalPlayer g0 (interpEnv g0 ctx) .you).find? g0.stillInGame = some ⟨0⟩ := by
    unfold EvalExpr.evalPlayer EvalExpr.evalPlayerWith; decide
  have hgEq : gPrompt =
      g0.beginResolutionChoice ⟨0⟩
        (.chooseOption (.color 0 none "choose a color (0-4) or decline for colorless" { allowColorless := true }))
        s!"{g0.playerName ⟨0⟩} chooses a color or colorless" := by
    change (execPlayer g0 ctx (.choose .you .colorOrColorless)).1 = _
    rw [execPlayer_choose_colorOrColorless g0 ctx .you ⟨0⟩ hch]
  have hpend : gPrompt.pending = .resolutionChoice ⟨0⟩
      (.chooseOption (.color 0 none "choose a color (0-4) or decline for colorless" { allowColorless := true })) := by
    rw [hgEq]
    exact beginResolutionChoice_pending_cc g0 ⟨0⟩ _ _
  have hover : gPrompt.over = false := by rw [hgEq]; rfl
  have hlive : gPrompt.stillInGame ⟨0⟩ = true := by rw [hgEq]; decide
  have hdec : gPrompt.decidesFor ⟨0⟩ ⟨0⟩ = true := by
    rw [hgEq]; unfold decidesFor controllingPlayerOf? beginResolutionChoice; simp [g0]; rfl
  have hApp : ∀ a, (a ≠ .concede ∧ (∀ ids, a ≠ .supplyOrder ids) ∧ (∀ i, a ≠ .supplyIndex i)) →
      gPrompt.applyAction ⟨0⟩ a = gPrompt.applyActionFor ⟨0⟩ a :=
    fun a hns => concrete_applyAction_resChoice_eq_cc gPrompt _ a hns hover hpend hlive hdec
  refine ⟨hpend, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩]
    exact applyActionFor_colorOrColorless_mode_five_ok_cc gPrompt ⟨0⟩ none _ _ rfl hpend
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩]
    exact applyActionFor_colorOrColorless_name_colorless_ok_cc gPrompt ⟨0⟩ none _ _ rfl hpend
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩]
    exact applyActionFor_colorOrColorless_decline_ok_cc gPrompt ⟨0⟩ none _ _ rfl hpend
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      applyActionFor_colorOrColorless_name_multicolored_error_cc gPrompt ⟨0⟩ none _ _ rfl hpend]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      applyActionFor_colorOrColorless_mode_ge_six_error_cc gPrompt ⟨0⟩ none _ _ rfl (Nat.le_refl 6) hpend]; rfl

/-- Concrete end-to-end witness for mana-production `PlayerOp.addMana .you` with
`ManaSpec.oneOf .anyColor (.const 1)`: `execPlayer` opens an interactive five-color
choice prompt (`options = anyColorMana`), accepting all five colors by mode (`0`..`4`)
and name while rejecting mode `5`, `"colorless"`, `"multicolored"`, and `.decline`. -/
theorem concrete_execPlayer_addMana_anyColor_witness :
    let g0 := concreteBaseTwoPlayerGame
    let ctx : InterpCtx := { controller := ⟨0⟩ }
    let mp : ManaProductionSpec := { spec := .oneOf .anyColor (.const 1) }
    let gPrompt := (execPlayer g0 ctx (.addMana .you mp)).1
    (∀ c : Color, (gPrompt.applyAction ⟨0⟩ (.chooseMode c.wubrgIndex)).isOk = true) ∧
    (∀ c : Color, (gPrompt.applyAction ⟨0⟩ (.chooseName c.englishName)).isOk = true) ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseMode 5)).isOk = false ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseName "colorless")).isOk = false ∧
    (gPrompt.applyAction ⟨0⟩ (.chooseName "multicolored")).isOk = false ∧
    (gPrompt.applyAction ⟨0⟩ .decline).isOk = false := by
  intro g0 ctx mp gPrompt
  have hwho : EvalExpr.evalPlayer g0 (interpEnv g0 ctx) .you = #[⟨0⟩] := by
    unfold EvalExpr.evalPlayer EvalExpr.evalPlayerWith; rfl
  have hlive0 : g0.stillInGame ⟨0⟩ = true := by decide
  have hamt : (EvalExpr.evalValue g0 (interpEnv g0 ctx) (.const 1)).toNat = 1 := by
    unfold EvalExpr.evalValue EvalExpr.evalValueWith EvalExpr.defaultEvalFuel
    rw [EvalExpr.evalValueFuel.eq_def]
    rfl
  obtain ⟨rest, prompt, addSpec, logMsg, hgEq, hpend, hopts, _⟩ :=
    execPlayer_addMana_oneOf_anyColor_opens_color_prompt g0 ctx .you mp (.const 1) ⟨0⟩ 1
      rfl hwho hlive0 hamt (by decide)
  have hover : gPrompt.over = false := by
    dsimp only [gPrompt]; rw [hgEq]; unfold beginResolutionChoice; cases logMsg.isEmpty <;> rfl
  have hlive : gPrompt.stillInGame ⟨0⟩ = true := by
    dsimp only [gPrompt]; rw [hgEq, beginResolutionChoice_stillInGame_cc]; exact hlive0
  have hdec : gPrompt.decidesFor ⟨0⟩ ⟨0⟩ = true := by
    dsimp only [gPrompt]
    unfold decidesFor controllingPlayerOf?
    rw [hgEq, beginResolutionChoice_activeEffects_cc]
    simp [g0]; rfl
  have hApp : ∀ a, (a ≠ .concede ∧ (∀ ids, a ≠ .supplyOrder ids) ∧ (∀ i, a ≠ .supplyIndex i)) →
      gPrompt.applyAction ⟨0⟩ a = gPrompt.applyActionFor ⟨0⟩ a :=
    fun a hns => concrete_applyAction_resChoice_eq_cc gPrompt _ a hns hover hpend hlive hdec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩]
    exact applyActionFor_chooseMode_manaColor_anyColor_valid gPrompt ⟨0⟩ 1 (by decide)
      rest prompt addSpec hopts c hpend
  · intro c
    rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩]
    exact applyActionFor_chooseName_manaColor_anyColor_valid gPrompt ⟨0⟩ 1 (by decide)
      rest prompt addSpec hopts c hpend
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      applyActionFor_chooseMode_manaColor_anyColor_ge_five_error gPrompt ⟨0⟩ 1 (by decide)
        rest prompt addSpec hopts (Nat.le_refl 5) hpend]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      applyActionFor_chooseName_manaColor_anyColor_colorless_error gPrompt ⟨0⟩ 1 (by decide)
        rest prompt addSpec hopts hpend]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      applyActionFor_chooseName_manaColor_anyColor_multicolored_error gPrompt ⟨0⟩ 1 (by decide)
        rest prompt addSpec hpend]; rfl
  · rw [hApp _ ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩,
      applyActionFor_decline_manaColor_anyColor_error gPrompt ⟨0⟩ 1 (by decide)
        rest prompt addSpec hopts hpend]; rfl

/-- Concrete end-to-end witness for player-facing `Action.chooseMode` on
`Pending.chooseReplacement` for `"As this permanent enters, choose a color"`:
- `selectNextReplacementStep` opens `.needChoice p0 (asEntersColorChoices ⟨1⟩ p0) #[]`;
- through `Game.applyAction`, every `Action.chooseMode idx` for `idx < 5` succeeds
  and re-running the ETB loop records `chosenColor = some Color.all[idx]`;
- `Action.chooseMode 5`, `Action.decline`, `Action.chooseName "colorless"`,
  `Action.chooseName "multicolored"`, and non-offered replacement IDs are all rejected. -/
theorem concrete_asEntersChooseColor_chooseMode_witness :
    let p0 : PlayerId := ⟨0⟩
    let artBase := mkChooseColorBfObj 1 p0 (mkChooseColorCard "Medallion")
    let st0 : EtbLoopState := { cur := artBase }
    let choices := asEntersColorChoices ⟨1⟩ p0
    let gPend : Game :=
      { players := #[{ id := ⟨0⟩, name := "Alice" }, { id := ⟨1⟩, name := "Bob" }]
        objects := #[]
        nextObjectId := 2
        activePlayer := ⟨0⟩
        priority := ⟨0⟩
        step := .precombatMain
        pending := .chooseReplacement p0 choices }
    gPend.selectNextReplacementStep (asEntersColorCandidates ⟨1⟩ p0) #[] #[] =
      .needChoice p0 choices #[] ∧
    (∀ idx : Nat, ∀ hlt : idx < 5,
      let col := Color.all[idx]'(by simpa [Color.all_length] using hlt)
      ∃ gAfter,
        gPend.applyAction p0 (.chooseMode idx) = .ok gAfter ∧
        gAfter.pending = .none ∧
        let res := gPend.runReplacementLoop st0
          (fun st curApplied curOrder =>
            (st, (collectEtbSelfInteractive gPend gPend st.cur artBase p0 #[.asEntersChoose .color]
              curApplied curOrder (fun _ => true) none #[] #[]).map fun s =>
                ((ReplacementOrPrevention.replacement s).toCandidate, s)))
          (fun st _ spec => applyEtbCandidateChoice st spec.kind)
          (applied := #[]) (order := gAfter.replacementOrder)
        res.choice? = none ∧
        res.state.cur.status.chosenColor = some col) ∧
    gPend.applyAction p0 (.chooseMode 5) = .error "No such choice" ∧
    gPend.applyAction p0 .decline = .error "Not time to decline" ∧
    gPend.applyAction p0 (.chooseName "colorless") = .error "Nothing to choose now" ∧
    gPend.applyAction p0 (.chooseName "multicolored") = .error "Nothing to choose now" ∧
    (gPend.applyAction p0 (.chooseReplacement
      { kind := .asEntersChooseTwoColors .white .blue, object := some ⟨1⟩, player := some p0 })).isOk = false := by
  intro p0 artBase st0 choices gPend
  have hlive : gPend.stillInGame p0 = true := by decide
  have hdec : gPend.decidesFor p0 p0 = true := by
    unfold decidesFor controllingPlayerOf?
    simp [gPend]; rfl
  have hbf : gPend.battlefield = #[] := by
    unfold battlefield zoneObjects StateIndex.zoneIds?; simp [gPend]
  have hcmd : gPend.zoneObjects .command = #[] := by
    unfold zoneObjects StateIndex.zoneIds?; simp [gPend]
  have hscan : scanLayer6Board gPend {} #[] #[] .keywords artBase false = {} := by
    unfold scanLayer6Board
    simp [gPend, artBase, mkChooseColorBfObj]
  have hnotBattle : gPend.isBattle artBase = false :=
    isBattle_clean_artifact_cc gPend artBase rfl hbf hcmd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hkw : gPend.currentKeywords artBase = #[] :=
    currentKeywords_clean_artifact_cc gPend artBase rfl hbf hcmd hscan rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hdev1 : gPend.devourValues artBase = #[] := by unfold devourValues; rw [hkw]; rfl
  have hdev2 : gPend.devourLandValues artBase = #[] := by unfold devourLandValues; rw [hkw]; rfl
  have hdev3 : gPend.devourFoodValues artBase = #[] := by unfold devourFoodValues; rw [hkw]; rfl
  have hriot : gPend.riotCount artBase = 0 := by unfold riotCount; rw [hkw]; rfl
  have hunleash : (mkEtbStackKeywordBoard gPend gPend artBase none KeywordAbility.isUnleash).unleashCount artBase = 0 := by
    unfold mkEtbStackKeywordBoard unleashCount; dsimp only; rw [hkw]; rfl
  have hbuddy : (gPend.currentKeywords artBase).contains (.simple (.playtest .buddyList)) = false := by
    rw [hkw, array_contains_eq_any_cc, ← Array.any_toList]; rfl
  have hamp : (mkEtbStackKeywordBoard gPend gPend artBase none KeywordAbility.isAmplify).amplifyValues artBase = #[] := by
    unfold mkEtbStackKeywordBoard amplifyValues; dsimp only; rw [hkw]; rfl
  have hnotTwo : choices.contains { kind := .asEntersChooseTwoColors .white .blue, object := some ⟨1⟩, player := some p0 } = false := by
    rw [array_contains_eq_any_cc]
    apply asEntersColorChoicesFor_any_false_cc
    intro c _
    exact replId_beq_color_false_of_ne_kind_cc (.asEntersChooseTwoColors .white .blue)
      (some ⟨1⟩) none (some p0) none none 0 c ⟨1⟩ p0 rfl
  refine ⟨selectNextReplacementStep_color_no_order_needChoice gPend ⟨1⟩ p0 hlive, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx hlt
    rw [applyAction_chooseReplacement_reduce_cc gPend p0 p0 choices (.chooseMode idx)
      ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
      rfl rfl hlive hdec]
    exact applyActionFor_chooseMode_asEntersColor_applies_color gPend gPend p0 p0 st0 artBase
      (fun _ => true) none #[] idx hlt rfl hdec hlive rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl hnotBattle hdev1 hdev2 hdev3 hriot hunleash hbuddy hamp rfl
  · exact applyAction_chooseMode_asEntersColor_ge_five_error gPend p0 p0 ⟨1⟩ 5 (Nat.le_refl 5) rfl rfl hlive hdec
  · exact applyAction_decline_asEntersColor_error gPend p0 p0 ⟨1⟩ rfl rfl hlive hdec
  · exact applyAction_chooseName_asEntersColor_error gPend p0 p0 ⟨1⟩ "colorless" rfl rfl hlive hdec
  · exact applyAction_chooseName_asEntersColor_error gPend p0 p0 ⟨1⟩ "multicolored" rfl rfl hlive hdec
  · exact applyAction_chooseReplacement_asEntersColor_not_offered_error gPend p0 p0 ⟨1⟩ _ rfl rfl hlive hdec hnotTwo

/-- Concrete end-to-end witness for `"As this permanent enters, choose a color other
than green"`:
- `selectNextReplacementStep` opens `.needChoice p0 (asEntersColorExceptChoices ⟨1⟩ p0 .green) #[]`;
- through `Game.applyAction`, every `Action.chooseMode idx` for `idx < 4` succeeds
  and re-running the ETB loop records `chosenColor = some col` with `col ≠ .green`;
- `Action.chooseMode 4`, `Action.decline`, and directly submitting `.green` via
  `Action.chooseReplacement` are all rejected. -/
theorem concrete_asEntersChooseColorExcept_chooseMode_witness :
    let p0 : PlayerId := ⟨0⟩
    let artBase := mkChooseColorBfObj 1 p0 (mkChooseColorCard "Grove")
    let st0 : EtbLoopState := { cur := artBase }
    let choices := asEntersColorExceptChoices ⟨1⟩ p0 .green
    let gPend : Game :=
      { players := #[{ id := ⟨0⟩, name := "Alice" }, { id := ⟨1⟩, name := "Bob" }]
        objects := #[]
        nextObjectId := 2
        activePlayer := ⟨0⟩
        priority := ⟨0⟩
        step := .precombatMain
        pending := .chooseReplacement p0 choices }
    gPend.selectNextReplacementStep (asEntersColorExceptCandidates ⟨1⟩ p0 .green) #[] #[] =
      .needChoice p0 choices #[] ∧
    (∀ idx : Nat, ∀ hlt : idx < 4,
      let cols := Color.all.filter (· != .green)
      let col := cols[idx]'(by simp only [cols, Color.all_filter_ne_length]; exact hlt)
      ∃ gAfter,
        gPend.applyAction p0 (.chooseMode idx) = .ok gAfter ∧
        gAfter.pending = .none ∧
        let res := gPend.runReplacementLoop st0
          (fun st curApplied curOrder =>
            (st, (collectEtbSelfInteractive gPend gPend st.cur artBase p0 #[.asEntersChoose (.colorExcept .green)]
              curApplied curOrder (fun _ => true) none #[] #[]).map fun s =>
                ((ReplacementOrPrevention.replacement s).toCandidate, s)))
          (fun st _ spec => applyEtbCandidateChoice st spec.kind)
          (applied := #[]) (order := gAfter.replacementOrder)
        res.choice? = none ∧
        res.state.cur.status.chosenColor = some col ∧
        col ≠ .green) ∧
    gPend.applyAction p0 (.chooseMode 4) = .error "No such choice" ∧
    gPend.applyAction p0 .decline = .error "Not time to decline" ∧
    (gPend.applyAction p0 (.chooseReplacement
      { kind := .asEntersChooseColor .green, object := some ⟨1⟩, player := some p0 })).isOk = false := by
  intro p0 artBase st0 choices gPend
  have hlive : gPend.stillInGame p0 = true := by decide
  have hdec : gPend.decidesFor p0 p0 = true := by
    unfold decidesFor controllingPlayerOf?
    simp [gPend]; rfl
  have hbf : gPend.battlefield = #[] := by
    unfold battlefield zoneObjects StateIndex.zoneIds?; simp [gPend]
  have hcmd : gPend.zoneObjects .command = #[] := by
    unfold zoneObjects StateIndex.zoneIds?; simp [gPend]
  have hscan : scanLayer6Board gPend {} #[] #[] .keywords artBase false = {} := by
    unfold scanLayer6Board
    simp [gPend, artBase, mkChooseColorBfObj]
  have hnotBattle : gPend.isBattle artBase = false :=
    isBattle_clean_artifact_cc gPend artBase rfl hbf hcmd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hkw : gPend.currentKeywords artBase = #[] :=
    currentKeywords_clean_artifact_cc gPend artBase rfl hbf hcmd hscan rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hdev1 : gPend.devourValues artBase = #[] := by unfold devourValues; rw [hkw]; rfl
  have hdev2 : gPend.devourLandValues artBase = #[] := by unfold devourLandValues; rw [hkw]; rfl
  have hdev3 : gPend.devourFoodValues artBase = #[] := by unfold devourFoodValues; rw [hkw]; rfl
  have hriot : gPend.riotCount artBase = 0 := by unfold riotCount; rw [hkw]; rfl
  have hunleash : (mkEtbStackKeywordBoard gPend gPend artBase none KeywordAbility.isUnleash).unleashCount artBase = 0 := by
    unfold mkEtbStackKeywordBoard unleashCount; dsimp only; rw [hkw]; rfl
  have hbuddy : (gPend.currentKeywords artBase).contains (.simple (.playtest .buddyList)) = false := by
    rw [hkw, array_contains_eq_any_cc, ← Array.any_toList]; rfl
  have hamp : (mkEtbStackKeywordBoard gPend gPend artBase none KeywordAbility.isAmplify).amplifyValues artBase = #[] := by
    unfold mkEtbStackKeywordBoard amplifyValues; dsimp only; rw [hkw]; rfl
  refine ⟨selectNextReplacementStep_colorExcept_no_order_needChoice gPend ⟨1⟩ p0 .green hlive, ?_, ?_, ?_, ?_⟩
  · intro idx hlt
    rw [applyAction_chooseReplacement_reduce_cc gPend p0 p0 choices (.chooseMode idx)
      ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
      rfl rfl hlive hdec]
    exact applyActionFor_chooseMode_asEntersColorExcept_applies_color gPend gPend p0 p0 st0 artBase
      .green (fun _ => true) none #[] idx hlt rfl hdec hlive rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl hnotBattle hdev1 hdev2 hdev3 hriot hunleash hbuddy hamp rfl
  · exact applyAction_chooseMode_asEntersColorExcept_ge_four_error gPend p0 p0 ⟨1⟩ .green 4 (Nat.le_refl 4) rfl rfl hlive hdec
  · rw [applyAction_chooseReplacement_reduce_cc gPend p0 p0 choices .decline
      ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
      rfl rfl hlive hdec]
    exact applyActionFor_decline_asEntersColorExcept_error gPend p0 p0 ⟨1⟩ .green rfl
  · exact applyAction_chooseReplacement_asEntersColorExcept_excluded_error gPend p0 p0 ⟨1⟩ .green rfl rfl hlive hdec

private def concreteClaraCard : CardDef :=
  { name := "Clara Oswald"
    manaCost := ManaCost.ofGeneric 6
    supertypes := #[.legendary]
    types := #[.creature]
    subtypes := #[.human, .advisor]
    power := some (.fixed 2)
    toughness := some (.fixed 6)
    staticAbilities := #[.ruleModifying none (.play (.rulebreaker .chooseCommanderColor))] }

private def concreteDoctorCard : CardDef :=
  { name := "The Tenth Doctor"
    manaCost := { symbols := #[.generic 3, .colored .blue, .colored .red] }
    supertypes := #[.legendary]
    types := #[.creature]
    subtypes := #[.timeLord, .doctor]
    power := some (.fixed 3)
    toughness := some (.fixed 5) }

private def concreteDocObj : GameObject :=
  { id := ⟨0⟩
    printed := concreteDoctorCard
    owner := ⟨0⟩
    controller := none
    defaultController := none
    zone := .command
    status := {}
    timestamp := 1
    isCommander := true }

private def concreteClaraObj : GameObject :=
  { id := ⟨1⟩
    printed := concreteClaraCard
    owner := ⟨0⟩
    controller := none
    defaultController := none
    zone := .command
    status := {}
    timestamp := 2
    isCommander := true }

private def concretePregameBase : Game :=
  { players := #[
      { id := ⟨0⟩, name := "Alice", hasCommander := true,
        commanderColorIdentity := ColorSet.ofList [.blue, .red] },
      { id := ⟨1⟩, name := "Bob" }
    ]
    objects := #[concreteDocObj, concreteClaraObj]
    nextObjectId := 2
    startingPlayer := ⟨0⟩
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .untap }

private structure SameGameView (g1 g2 : Game) : Prop where
  players : g2.players = g1.players
  result : g2.result = g1.result
  activeEffects : g2.activeEffects = g1.activeEffects
  objCount : g2.stateIndex.objCount = g1.stateIndex.objCount
  currentBatch : g2.currentBatch = g1.currentBatch
  delayedTriggers : g2.delayedTriggers = g1.delayedTriggers
  pendingPfeCheck : g2.pendingPfeCheck = g1.pendingPfeCheck
  objsSize : g2.objects.size = g1.objects.size
  objsCore : ∀ (k : Nat) (hk : k < g1.objects.size),
    SameCoreObjFields g1.objects[k] (g2.objects[k]'(objsSize ▸ hk))

private theorem sameGameView_refl (g : Game) : SameGameView g g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => sameCoreObjFields_refl _⟩

private theorem sameGameView_trans {g1 g2 g3 : Game}
    (h1 : SameGameView g1 g2) (h2 : SameGameView g2 g3) :
    SameGameView g1 g3 :=
  { players := h2.players.trans h1.players
    result := h2.result.trans h1.result
    activeEffects := h2.activeEffects.trans h1.activeEffects
    objCount := h2.objCount.trans h1.objCount
    currentBatch := h2.currentBatch.trans h1.currentBatch
    delayedTriggers := h2.delayedTriggers.trans h1.delayedTriggers
    pendingPfeCheck := h2.pendingPfeCheck.trans h1.pendingPfeCheck
    objsSize := h2.objsSize.trans h1.objsSize
    objsCore := fun k hk =>
      sameCoreObjFields_trans (h1.objsCore k hk) (h2.objsCore k (h1.objsSize ▸ hk)) }

private theorem sameGameView_of_sameCoreState {g1 g2 : Game} (h : SameCoreState g1 g2) :
    SameGameView g1 g2 :=
  { players := h.players
    result := h.result
    activeEffects := h.activeEffects
    objCount := congrArg StateIndex.objCount h.stateIndex
    currentBatch := h.currentBatch
    delayedTriggers := h.delayedTriggers
    pendingPfeCheck := h.pendingPfeCheck
    objsSize := h.objsSize
    objsCore := h.objsCore }

private theorem pushEvent_objCount_cc (g : Game) (e : GameEvent) :
    (g.pushEvent e).stateIndex.objCount = g.stateIndex.objCount := by
  unfold pushEvent
  dsimp only
  split
  · exact (StateIndex.recordEvent_objFields g.stateIndex e g.events.size).1
  · exact (StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e)).1

private theorem pushEvent_sameGameView_cc (g : Game) (e : GameEvent) :
    SameGameView g (g.pushEvent e) :=
  { players := rfl
    result := rfl
    activeEffects := rfl
    objCount := pushEvent_objCount_cc g e
    currentBatch := rfl
    delayedTriggers := rfl
    pendingPfeCheck := rfl
    objsSize := rfl
    objsCore := fun _ _ => sameCoreObjFields_refl _ }

private theorem change_simple_fields_cc (st : Game) :
    (∀ msg, SameGameView st (st.logMsg msg) ∧
      (st.stateIndex.EventsValid st.events →
        (st.logMsg msg).stateIndex.EventsValid (st.logMsg msg).events)) ∧
    (∀ pend, SameGameView st (st.change (.pending pend)) ∧
      (st.stateIndex.EventsValid st.events →
        (st.change (.pending pend)).stateIndex.EventsValid (st.change (.pending pend)).events)) ∧
    (∀ pr, SameGameView st (st.change (.pregameRandom pr)) ∧
      (st.stateIndex.EventsValid st.events →
        (st.change (.pregameRandom pr)).stateIndex.EventsValid (st.change (.pregameRandom pr)).events)) := by
  refine ⟨fun msg => ?_, fun pend => ?_, fun pr => ?_⟩
  · unfold Game.logMsg Game.change Game.applyEngineEvent
    dsimp only [GameEvent.change]
    let ev := GameEvent.engine st.turnNumber (.logMsg msg)
    have hscs := applyChange_sameCoreState_step_cc (st.pushEvent ev) (.engine (.logMsg msg)) (some st.events.size)
    dsimp only at hscs
    have hvStep : SameGameView (st.pushEvent ev)
        ((st.pushEvent ev).applyEngineChange (.logMsg msg) (some st.events.size)) := by
      unfold applyEngineChange applyQueueLogPfeChange applyQueueLogChange
      dsimp only
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => sameCoreObjFields_refl _⟩
    have hevStep :
        ((st.pushEvent ev).applyEngineChange (.logMsg msg) (some st.events.size)).events = (st.pushEvent ev).events ∧
        ((st.pushEvent ev).applyEngineChange (.logMsg msg) (some st.events.size)).stateIndex = (st.pushEvent ev).stateIndex := by
      unfold applyEngineChange applyQueueLogPfeChange applyQueueLogChange; exact ⟨rfl, rfl⟩
    exact ⟨sameGameView_trans (pushEvent_sameGameView_cc st ev)
        (sameGameView_trans hvStep (sameGameView_of_sameCoreState hscs)),
      fun hev => by
        rw [hscs.events, hscs.stateIndex, hevStep.1, hevStep.2]
        exact pushEvent_preserves_eventsValid ev hev⟩
  · unfold Game.change Game.applyEngineEvent
    dsimp only [GameEvent.change]
    let ev := GameEvent.engine st.turnNumber (.pending pend)
    have hscs := applyChange_sameCoreState_step_cc (st.pushEvent ev) (.engine (.pending pend)) (some st.events.size)
    dsimp only at hscs
    have hvStep : SameGameView (st.pushEvent ev)
        ((st.pushEvent ev).applyEngineChange (.pending pend) (some st.events.size)) := by
      unfold applyEngineChange applyTurnPregameChange applyTurnPregameChangeA
      dsimp only
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => sameCoreObjFields_refl _⟩
    have hevStep :
        ((st.pushEvent ev).applyEngineChange (.pending pend) (some st.events.size)).events = (st.pushEvent ev).events ∧
        ((st.pushEvent ev).applyEngineChange (.pending pend) (some st.events.size)).stateIndex = (st.pushEvent ev).stateIndex := by
      unfold applyEngineChange applyTurnPregameChange applyTurnPregameChangeA; exact ⟨rfl, rfl⟩
    exact ⟨sameGameView_trans (pushEvent_sameGameView_cc st ev)
        (sameGameView_trans hvStep (sameGameView_of_sameCoreState hscs)),
      fun hev => by
        rw [hscs.events, hscs.stateIndex, hevStep.1, hevStep.2]
        exact pushEvent_preserves_eventsValid ev hev⟩
  · unfold Game.change Game.applyEngineEvent
    dsimp only [GameEvent.change]
    let ev := GameEvent.engine st.turnNumber (.pregameRandom pr)
    have hscs := applyChange_sameCoreState_step_cc (st.pushEvent ev) (.engine (.pregameRandom pr)) (some st.events.size)
    dsimp only at hscs
    have hvStep : SameGameView (st.pushEvent ev)
        ((st.pushEvent ev).applyEngineChange (.pregameRandom pr) (some st.events.size)) := by
      unfold applyEngineChange applyTurnPregameChange applyTurnPregameChangeA
      dsimp only
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => sameCoreObjFields_refl _⟩
    have hevStep :
        ((st.pushEvent ev).applyEngineChange (.pregameRandom pr) (some st.events.size)).events = (st.pushEvent ev).events ∧
        ((st.pushEvent ev).applyEngineChange (.pregameRandom pr) (some st.events.size)).stateIndex = (st.pushEvent ev).stateIndex := by
      unfold applyEngineChange applyTurnPregameChange applyTurnPregameChangeA; exact ⟨rfl, rfl⟩
    exact ⟨sameGameView_trans (pushEvent_sameGameView_cc st ev)
        (sameGameView_trans hvStep (sameGameView_of_sameCoreState hscs)),
      fun hev => by
        rw [hscs.events, hscs.stateIndex, hevStep.1, hevStep.2]
        exact pushEvent_preserves_eventsValid ev hev⟩

private theorem changePlayer_addCmdCi_fields_cc (st : Game) (p : PlayerId) (col : Color) :
    let stMod := st.modifyPlayer p (fun pl => pl.applyChange (.addCommanderColorIdentity col))
    let st' := st.changePlayer p (.addCommanderColorIdentity col)
    SameGameView stMod st' ∧
    (st.stateIndex.EventsValid st.events → st'.stateIndex.EventsValid st'.events) := by
  dsimp only
  unfold Game.changePlayer Game.change Game.applyEngineEvent
  dsimp only [GameEvent.change]
  let ev := GameEvent.engine st.turnNumber (.player p (.addCommanderColorIdentity col))
  let gPush := st.pushEvent ev
  have hscs := applyChange_sameCoreState_step_cc gPush
    (.engine (.player p (.addCommanderColorIdentity col))) (some st.events.size)
  dsimp only at hscs
  have hstepEq : gPush.applyEngineChange (.player p (.addCommanderColorIdentity col)) (some st.events.size) =
      gPush.modifyPlayer p (fun pl => pl.applyChange (.addCommanderColorIdentity col)) := by
    unfold applyEngineChange applyObjectOrStackChange; rfl
  have hstepView : SameGameView
      (st.modifyPlayer p (fun pl => pl.applyChange (.addCommanderColorIdentity col)))
      (gPush.applyEngineChange (.player p (.addCommanderColorIdentity col)) (some st.events.size)) := by
    rw [hstepEq]
    unfold modifyPlayer
    have hpl : gPush.players = st.players := rfl
    by_cases hlt : p.idx < st.players.size
    · have hlt' : p.idx < gPush.players.size := hlt
      simp only [hlt, hlt', ↓reduceDIte]
      exact
        { players := rfl
          result := rfl
          activeEffects := rfl
          objCount := pushEvent_objCount_cc st ev
          currentBatch := rfl
          delayedTriggers := rfl
          pendingPfeCheck := rfl
          objsSize := rfl
          objsCore := fun _ _ => sameCoreObjFields_refl _ }
    · have hlt' : ¬ p.idx < gPush.players.size := hlt
      simp only [hlt, hlt', ↓reduceDIte]
      exact pushEvent_sameGameView_cc st ev
  have hmodEv : ∀ (g : Game),
      (g.modifyPlayer p (fun pl => pl.applyChange (.addCommanderColorIdentity col))).events = g.events ∧
      (g.modifyPlayer p (fun pl => pl.applyChange (.addCommanderColorIdentity col))).stateIndex = g.stateIndex := by
    intro g; unfold modifyPlayer; split <;> exact ⟨rfl, rfl⟩
  exact ⟨sameGameView_trans hstepView (sameGameView_of_sameCoreState hscs),
    fun hev => by
      rw [hscs.events, hscs.stateIndex, hstepEq]
      have hm := hmodEv gPush
      rw [hm.1, hm.2]
      exact pushEvent_preserves_eventsValid ev hev⟩

private def LatestEffectCreated (g : Game) (eid : EffectId) (idx : Nat) (cause : EventCause) : Prop :=
  g.stateIndex.EventsValid g.events ∧
  ∃ (hi : idx < g.events.size) (t : Nat) (spec : ContinuousEffectSpec) (b : Option BatchId),
    g.events[idx]'hi = .rules t (.continuousEffect (.created eid spec)) cause b ∧
    ∀ (j : Nat) (hj : j < g.events.size), idx < j → ¬ StateIndex.isEffectCreatedEvent eid (g.events[j]'hj)

private theorem latestEffectCreated_info_cc {g : Game} {eid : EffectId} {idx : Nat} {cause : EventCause}
    (h : LatestEffectCreated g eid idx cause) :
    g.effectCreatedInfo? eid = some (idx, cause) := by
  rcases h with ⟨hev, hi, t, spec, b, hget, hmax⟩
  have his : StateIndex.isEffectCreatedEvent eid (g.events[idx]'hi) :=
    ⟨spec, by rw [hget]; rfl⟩
  have hidx := hev.2.1 eid idx hi his hmax
  unfold effectCreatedInfo?
  dsimp only
  rw [hidx]
  simp only [hi, ↓reduceDIte, hget]
  have hbeq : (eid == eid) = true := beq_self_eq_true eid.raw
  simp [hbeq]

private theorem pushEvent_preserves_latestEffectCreated_cc {g : Game} {eid : EffectId}
    {idx : Nat} {cause : EventCause} (e : GameEvent)
    (h : LatestEffectCreated g eid idx cause)
    (hnot : ¬ StateIndex.isEffectCreatedEvent eid e) :
    LatestEffectCreated (g.pushEvent e) eid idx cause := by
  rcases h with ⟨hev, hi, t, spec, b, hget, hmax⟩
  refine ⟨pushEvent_preserves_eventsValid e hev, by simp [pushEvent]; omega, t, spec, b, ?_, ?_⟩
  · simp only [pushEvent, Array.getElem_push_lt hi]; exact hget
  · intro j hj hgt
    simp only [pushEvent, Array.size_push] at hj
    by_cases hlt : j < g.events.size
    · simp only [pushEvent, Array.getElem_push_lt hlt]
      exact hmax j hlt hgt
    · have hjeq : j = g.events.size := by omega
      subst hjeq
      simp only [pushEvent, Array.getElem_push_eq]
      exact hnot

private theorem sameCoreState_preserves_latestEffectCreated_cc {g1 g2 : Game} {eid : EffectId}
    {idx : Nat} {cause : EventCause}
    (hs : SameCoreState g1 g2) (h : LatestEffectCreated g1 eid idx cause) :
    LatestEffectCreated g2 eid idx cause := by
  rcases h with ⟨hev, hi, t, spec, b, hget, hmax⟩
  have he : g2.events = g1.events := hs.events
  have hix : g2.stateIndex = g1.stateIndex := hs.stateIndex
  refine ⟨by rw [he, hix]; exact hev, by rw [he]; exact hi, t, spec, b, ?_, ?_⟩
  · simp only [he]; exact hget
  · intro j hj hgt
    simp only [he] at hj ⊢
    exact hmax j hj hgt

private theorem battlefield_eq_empty_of_noBf_cc (g : Game)
    (hcnt0 : g.stateIndex.objCount = 0)
    (hszPos : g.objects.size ≠ 0)
    (hnoBf : ∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].zone ≠ .battlefield) :
    g.battlefield = #[] := by
  have hz : g.zoneObjects .battlefield = #[] := by
    unfold zoneObjects
    have hne : (g.stateIndex.objCount == g.objects.size) = false := by
      rw [hcnt0]; exact beq_false_of_ne (Ne.symm hszPos)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.toList_inj, Array.toList_filter, List.filter_eq_nil_iff]
    intro o ho
    rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ho) with ⟨k, hk, rfl⟩
    have hneq := hnoBf k hk
    cases hzk : g.objects[k].zone <;> simp [Zone.kind, hzk] at hneq ⊢ <;> decide
  unfold battlefield
  rw [hz]
  rfl

private theorem pushInBatch_waitingTriggers_cc (batchId : BatchId) (st : Game)
    (wts : Array WaitingTrigger) (eid : EffectId) (idx : Nat) (cause : EventCause) :
    let st' := pushInBatch batchId st (GameEvent.engine st.turnNumber (.waitingTriggers wts))
    SameGameView st st' ∧
    (LatestEffectCreated st eid idx cause → LatestEffectCreated st' eid idx cause) := by
  dsimp only
  unfold pushInBatch
  dsimp only [GameEvent.change]
  let ev := GameEvent.engine st.turnNumber (.waitingTriggers wts)
  let gPre : Game := { st.pushEvent ev with nextBatchId := st.nextBatchId }
  have hscs := applyChange_sameCoreState_step_cc gPre (.engine (.waitingTriggers wts)) (some st.events.size)
  dsimp only at hscs
  have hvStep : SameGameView st (gPre.applyEngineChange (.waitingTriggers wts) (some st.events.size)) := by
    unfold applyEngineChange applyQueueLogPfeChange applyQueueLogChange
    dsimp only
    exact
      { players := rfl
        result := rfl
        activeEffects := rfl
        objCount := pushEvent_objCount_cc st ev
        currentBatch := rfl
        delayedTriggers := rfl
        pendingPfeCheck := rfl
        objsSize := rfl
        objsCore := fun _ _ => sameCoreObjFields_refl _ }
  refine ⟨sameGameView_trans hvStep (sameGameView_of_sameCoreState hscs), fun hl => ?_⟩
  have hl1 : LatestEffectCreated (gPre.applyEngineChange (.waitingTriggers wts) (some st.events.size)) eid idx cause := by
    unfold applyEngineChange applyQueueLogPfeChange applyQueueLogChange
    dsimp only
    exact pushEvent_preserves_latestEffectCreated_cc ev hl (by rintro ⟨_, h⟩; cases h)
  exact sameCoreState_preserves_latestEffectCreated_cc hscs hl1

private theorem recordTriggeredWithOrigin_cc (st : Game) (src : EventObject)
    (ctrl : PlayerId) (ab : TriggeredAbility) (origin : BatchId)
    (grantorId? : Option ObjectId := none)
    (eid : EffectId) (idx : Nat) (cause : EventCause) :
    let st' := st.recordTriggeredWithOrigin src ctrl ab origin grantorId?
    SameGameView st st' ∧
    (LatestEffectCreated st eid idx cause → LatestEffectCreated st' eid idx cause) := by
  dsimp only
  unfold recordTriggeredWithOrigin
  dsimp only [GameEvent.change, GameEvent.triggered, GameEvent.withBatch]
  let ev := (GameEvent.triggered st.turnNumber src ctrl ab origin (grantorId? := grantorId?)).withBatch origin
  let gPre : Game := { st.pushEvent ev with nextBatchId := max st.nextBatchId (origin.raw + 1) }
  have hscs := applyChange_sameCoreState_step_cc gPre
    (.rules (.triggerQueue (.triggered src ctrl ab origin false grantorId?))) (some st.events.size)
  dsimp only at hscs
  have hvStep : SameGameView st
      (gPre.applyRulesEvent (.triggerQueue (.triggered src ctrl ab origin false grantorId?)) (some st.events.size)) := by
    unfold applyRulesEvent applyTriggerQueueEvent
    dsimp only
    exact
      { players := rfl
        result := rfl
        activeEffects := rfl
        objCount := pushEvent_objCount_cc st ev
        currentBatch := rfl
        delayedTriggers := rfl
        pendingPfeCheck := rfl
        objsSize := rfl
        objsCore := fun _ _ => sameCoreObjFields_refl _ }
  refine ⟨sameGameView_trans hvStep (sameGameView_of_sameCoreState hscs), fun hl => ?_⟩
  have hl1 : LatestEffectCreated
      (gPre.applyRulesEvent (.triggerQueue (.triggered src ctrl ab origin)) (some st.events.size)) eid idx cause := by
    unfold applyRulesEvent applyTriggerQueueEvent
    dsimp only
    exact pushEvent_preserves_latestEffectCreated_cc ev hl (by rintro ⟨_, h⟩; cases h)
  exact sameCoreState_preserves_latestEffectCreated_cc hscs hl1

private theorem closeBatch_noBf_noRingBearer_cc (g : Game) (pre : GameSnapshot)
    (batchId : BatchId) (ev : GameEvent) (eid : EffectId) (eff : ContinuousEffectSpec)
    (idx : Nat) (cause : EventCause)
    (hcnt0 : g.stateIndex.objCount = 0)
    (hszPos : g.objects.size ≠ 0)
    (hnoBf : ∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].zone ≠ .battlefield)
    (hrb : ∀ pl ∈ g.players.toList, pl.ringBearerId = none)
    (hdt : g.delayedTriggers = #[])
    (hch : ev.change = .rules (.continuousEffect (.created eid eff)))
    (hlat : LatestEffectCreated g eid idx cause) :
    let g' := g.closeBatch pre batchId #[ev]
    SameGameView g g' ∧ LatestEffectCreated g' eid idx cause := by
  have hbf : g.battlefield = #[] := battlefield_eq_empty_of_noBf_cc g hcnt0 hszPos hnoBf
  have hdesig : g.players.foldl (closeBatchPlayerDesignations batchId) g = g := by
    rw [← Array.foldl_toList]
    have hstep : ∀ pl : Player, closeBatchPlayerDesignations batchId g pl = g := by
      intro pl
      have hst : g.controlsStoried pl.id = false := by
        unfold controlsStoried permanentsOf; rw [hbf]; simp
      have hpc : g.permanentCount pl.id = 0 := by
        unfold permanentCount permanentsOf; rw [hbf]; rfl
      unfold closeBatchPlayerDesignations
      simp [hst, hpc]
    have hfold : ∀ ls : List Player, ls.foldl (closeBatchPlayerDesignations batchId) g = g := by
      intro ls; induction ls with
      | nil => rfl
      | cons pl rest ih => simp only [List.foldl_cons, hstep pl, ih]
    exact hfold g.players.toList
  have hring : g.players.foldl (closeBatchRingBearer batchId) g = g := by
    rw [← Array.foldl_toList]
    have hfold : ∀ ls : List Player, (∀ pl ∈ ls, pl.ringBearerId = none) →
        ls.foldl (closeBatchRingBearer batchId) g = g := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons pl rest ih =>
        intro hall
        have hpl : pl.ringBearerId = none := hall pl (List.mem_cons_self ..)
        simp only [List.foldl_cons]
        have h1 : closeBatchRingBearer batchId g pl = g := by
          unfold closeBatchRingBearer; rw [hpl]
        rw [h1]
        exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    exact hfold g.players.toList hrb
  have hcomb : g.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g = g := by
    rw [hbf]; rfl
  have hconsDel : ∀ (xs : Array (PlayerId × DelayedTriggerKind × EventCause)),
      xs.foldl (closeBatchConsumeDelayed batchId) g = g := by
    intro xs
    rw [← Array.foldl_toList]
    induction xs.toList with
    | nil => rfl
    | cons item rest ih =>
      simp only [List.foldl_cons]
      have h1 : closeBatchConsumeDelayed batchId g item = g := by
        unfold closeBatchConsumeDelayed; rw [hdt]; rfl
      rw [h1]; exact ih
  have henqStep : ∀ (preW : Array WaitingTrigger) (wts : List WaitingTrigger)
      (st0 : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)),
      SameGameView g st0.1 → LatestEffectCreated st0.1 eid idx cause →
      let st1 := wts.foldl (closeBatchEnqueueStep batchId preW) st0
      SameGameView g st1.1 ∧ LatestEffectCreated st1.1 eid idx cause := by
    intro preW wts
    induction wts with
    | nil => intro st0 hv hl; exact ⟨hv, hl⟩
    | cons wt rest ih =>
      intro st0 hv hl
      simp only [List.foldl_cons]
      apply ih
      · unfold closeBatchEnqueueStep
        dsimp only
        split
        · split
          · exact hv
          · exact sameGameView_trans hv (pushInBatch_waitingTriggers_cc batchId st0.1 _ eid idx cause).1
        · exact sameGameView_trans hv (recordTriggeredWithOrigin_cc st0.1 _ wt.controller wt.ability batchId wt.grantorId? eid idx cause).1
      · unfold closeBatchEnqueueStep
        dsimp only
        split
        · split
          · exact hl
          · exact (pushInBatch_waitingTriggers_cc batchId st0.1 _ eid idx cause).2 hl
        · exact (recordTriggeredWithOrigin_cc st0.1 _ wt.controller wt.ability batchId wt.grantorId? eid idx cause).2 hl
  have henqWait : ∀ (st0 : Game) (q : Array WaitingTrigger),
      SameGameView g st0 → LatestEffectCreated st0 eid idx cause →
      SameGameView g (st0.enqueueWaitingTriggers q) ∧
      LatestEffectCreated (st0.enqueueWaitingTriggers q) eid idx cause := by
    intro st0 q hv hl
    unfold enqueueWaitingTriggers
    dsimp only
    split
    · exact ⟨hv, hl⟩
    · let q' := q.filter (fun wt => st0.stillInGame wt.controller)
      let e := GameEvent.engine st0.turnNumber (.enqueueWaitingTriggers q')
      have hv1 : SameGameView st0 ((st0.pushEvent e).applyEngineChange (.enqueueWaitingTriggers q')) := by
        unfold applyEngineChange applyQueueLogPfeChange applyQueueLogChange
        dsimp only
        split
        · exact pushEvent_sameGameView_cc st0 e
        · exact
            { players := rfl
              result := rfl
              activeEffects := rfl
              objCount := pushEvent_objCount_cc st0 e
              currentBatch := rfl
              delayedTriggers := rfl
              pendingPfeCheck := rfl
              objsSize := rfl
              objsCore := fun _ _ => sameCoreObjFields_refl _ }
      have hl1 : LatestEffectCreated ((st0.pushEvent e).applyEngineChange (.enqueueWaitingTriggers q')) eid idx cause := by
        unfold applyEngineChange applyQueueLogPfeChange applyQueueLogChange
        dsimp only
        split <;> exact pushEvent_preserves_latestEffectCreated_cc e hl (by rintro ⟨_, h⟩; cases h)
      exact ⟨sameGameView_trans hv hv1, hl1⟩
  have hworld : ∀ (st0 : Game), SameGameView g st0 →
      closeBatchWorldSupertypes pre batchId #[ev] st0 = st0 := by
    intro st0 hv
    have hbf0 : st0.battlefield = #[] :=
      battlefield_eq_empty_of_noBf_cc st0 (hv.objCount.trans hcnt0) (by rw [hv.objsSize]; exact hszPos)
        (fun k hk => by
          have hk' : k < g.objects.size := hv.objsSize ▸ hk
          have hcore := hv.objsCore k hk'
          rw [← hcore.zone]
          exact hnoBf k hk')
    unfold closeBatchWorldSupertypes
    rw [hbf0]
    rw [← Array.any_toList]
    simp [hch]
  unfold closeBatch
  simp only [List.isEmpty_toArray, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  rw [hdesig, hring, hcomb]
  split
  · rw [hworld g (sameGameView_refl g)]
    exact ⟨sameGameView_refl g, hlat⟩
  · rw [hconsDel]
    rw [← Array.foldl_toList]
    let wtsList := ((matchTriggers pre g #[ev]).filter (fun wt => g.stillInGame wt.controller)).toList
    have hmid := henqStep g.waitingTriggers wtsList (g, #[], #[]) (sameGameView_refl g) hlat
    dsimp only at hmid
    split
    · rw [hworld _ hmid.1]
      exact hmid
    · have hafter := henqWait _
        (List.foldl (closeBatchEnqueueStep batchId g.waitingTriggers) (g, #[], #[]) wtsList).2.1
        hmid.1 hmid.2
      rw [hworld _ hafter.1]
      exact hafter

private theorem createEffect_chooseColorCommander_fields_cc (st : Game) (owner : PlayerId) (col : Color)
    (hev : st.stateIndex.EventsValid st.events)
    (hcb : st.currentBatch = none)
    (hdt : st.delayedTriggers = #[])
    (hpfe : st.pendingPfeCheck = #[])
    (hcnt0 : st.stateIndex.objCount = 0)
    (hszPos : st.objects.size ≠ 0)
    (hnoBf : ∀ (k : Nat) (hk : k < st.objects.size), st.objects[k].zone ≠ .battlefield)
    (hrb : ∀ pl ∈ st.players.toList, pl.ringBearerId = none) :
    let eff : ContinuousEffectSpec :=
      .layered (.chooseColorCommander owner) (.colors .set (ColorSet.singleton col) ColorSet.empty) .indefinite
    let st' := st.createEffect eff (cause := some (.gameRule .staticAbility)) (reconcileControl := false)
    SameGameView { st with activeEffects := st.activeEffects.push (⟨st.nextEffectId⟩, eff) } st' ∧
    st'.effectCreatedInfo? ⟨st.nextEffectId⟩ = some (st.events.size, .gameRule .staticAbility) := by
  dsimp only
  let eff : ContinuousEffectSpec :=
    .layered (.chooseColorCommander owner) (.colors .set (ColorSet.singleton col) ColorSet.empty) .indefinite
  let eid : EffectId := ⟨st.nextEffectId⟩
  let bid : BatchId := ⟨st.nextBatchId⟩
  let ev : GameEvent := .rules st.turnNumber (.continuousEffect (.created eid eff)) (.gameRule .staticAbility) (some bid)
  let g0 : Game := { st with currentBatch := some (bid, none) }
  let gPush : Game := g0.pushEvent ev
  let gPre : Game := { gPush with
    nextBatchId := max gPush.nextBatchId (bid.raw + 1)
    currentBatch := some (bid, none) }
  let g1 : Game := gPre.applyRulesEvent (.continuousEffect (.created eid eff)) (some st.events.size)
  let gApply : Game := gPre.applyChange (.rules (.continuousEffect (.created eid eff))) (some st.events.size)
  let g2 : Game := { gApply with currentBatch := none }
  let g3 : Game := g2.closeBatch st bid #[ev]
  have hstep : st.createEffect eff (cause := some (.gameRule .staticAbility)) (reconcileControl := false) =
      if g3.suppressInteractiveReplay then g3
      else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork) := by
    unfold Game.createEffect Game.createEffectWith Game.record Game.applyEvent
    simp only [hcb, GameEvent.effectCreated, applySingleRulesEventInBatch, resolveCauseInBatch]
    rfl
  have hscs : SameCoreState g1 gApply :=
    applyChange_sameCoreState_step_cc gPre (.rules (.continuousEffect (.created eid eff))) (some st.events.size)
  have hlatPush : LatestEffectCreated gPush eid st.events.size (.gameRule .staticAbility) := by
    refine ⟨pushEvent_preserves_eventsValid ev hev, by simp [gPush, g0, pushEvent],
      st.turnNumber, eff, some bid, ?_, ?_⟩
    · simp [gPush, g0, pushEvent, ev]
    · intro j hj hgt
      simp only [gPush, g0, pushEvent, Array.size_push] at hj
      omega
  have hlatApply : LatestEffectCreated gApply eid st.events.size (.gameRule .staticAbility) :=
    sameCoreState_preserves_latestEffectCreated_cc hscs hlatPush
  have hcnt2 : g2.stateIndex.objCount = 0 := by
    change gApply.stateIndex.objCount = 0
    rw [hscs.stateIndex]
    exact (pushEvent_objCount_cc g0 ev).trans hcnt0
  have hsz2 : g2.objects.size = st.objects.size := hscs.objsSize
  have hnoBf2 : ∀ (k : Nat) (hk : k < g2.objects.size), g2.objects[k].zone ≠ .battlefield := by
    intro k hk
    have hk' : k < st.objects.size := hsz2 ▸ hk
    have hcore := hscs.objsCore k hk'
    rw [← hcore.zone]
    exact hnoBf k hk'
  have hpl2 : g2.players = st.players := hscs.players
  have hdt2 : g2.delayedTriggers = #[] := hscs.delayedTriggers.trans hdt
  have hpf2 : g2.pendingPfeCheck = #[] := hscs.pendingPfeCheck.trans hpfe
  have ⟨hv3, hlat3⟩ := closeBatch_noBf_noRingBearer_cc g2 st bid ev eid eff st.events.size (.gameRule .staticAbility)
    hcnt2 (by omega) hnoBf2 (by rw [hpl2]; exact hrb) hdt2 rfl hlatApply
  have hpf3 : g3.pendingPfeCheck = #[] := hv3.pendingPfeCheck.trans hpf2
  have hflush : g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork) = g3 := by
    unfold flushPendingPfeCheck; simp [hpf3]
  have hfinal : st.createEffect eff (cause := some (.gameRule .staticAbility)) (reconcileControl := false) = g3 := by
    rw [hstep]
    split
    · rfl
    · exact hflush
  rw [hfinal]
  have hv2 : SameGameView { st with activeEffects := st.activeEffects.push (eid, eff) } g2 :=
    { players := hscs.players
      result := hscs.result
      activeEffects := hscs.activeEffects
      objCount := by rw [hcnt2, hcnt0]
      currentBatch := hcb.symm
      delayedTriggers := hscs.delayedTriggers
      pendingPfeCheck := hscs.pendingPfeCheck
      objsSize := hscs.objsSize
      objsCore := hscs.objsCore }
  exact ⟨sameGameView_trans hv2 hv3, latestEffectCreated_info_cc hlat3⟩

private theorem baseColorsL5_noCopy_noCda_cc (g : Game) (o : GameObject)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false)
    (hfde : isFaceDownExiled o = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hnoStat : o.printed.staticAbilities = #[]) :
    g.baseColorsL5 o = o.printed.colors := by
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hlki, hfd, hfde, hnoCopy, hnotRoom]
  unfold baseColorsL5
  simp [hlki, hfd, hfde, hbc, hnoStat]

private theorem answerChooseOptionBasic_chooseCommanderColor_black_cc (g : Game) (p : PlayerId)
    (cmdId : ObjectId) (rem : Array ObjectId) :
    let gPostCi := g.changePlayer p (.addCommanderColorIdentity .black)
    let gPostEff := gPostCi.createEffect
      (.layered (.chooseColorCommander p) (.colors .set (ColorSet.singleton .black) ColorSet.empty) .indefinite)
      (cause := some (.gameRule .staticAbility)) (reconcileControl := false)
    let cmdName := ((g.findObject? cmdId).map g.name).getD "commander"
    let gPostLog := gPostEff.logMsg s!"{gPostEff.playerName p} chooses black for {cmdName}"
    g.answerChooseOptionBasic p (.chooseCommanderColor cmdId rem) (.mode 2) =
      .ok (gPostLog.continuePregameCommanderColors rem) := by
  have h := answerChooseOptionBasic_chooseCommanderColor_mode_lt_five g p cmdId rem 2 (by decide)
  have hcol : Color.all[2]'(by decide) = .black := rfl
  have hstr : ∀ (a b : String),
      s!"{a} chooses {Color.black.englishName} for {b}" = s!"{a} chooses black for {b}" := by
    intro a b
    simp only [Color.englishName, String.append_assoc]
    congr 1
  dsimp only at h ⊢
  rw [hcol, hstr] at h
  exact h

/-- CR 105.4 / 103.2 / 903.4b / 613.1e: Concrete end-to-end pre-game witness for
*The Tenth Doctor* + *Clara Oswald* (`RulebreakerSpec.chooseCommanderColor`):
(1) `continueOpeningShufflesFuelWith` transitions at shuffle completion into
`beginPregameCommanderColorsWith` and opens
`Pending.resolutionChoice ⟨0⟩ (.chooseOption (.chooseCommanderColor ⟨1⟩ #[]))`
before opening hands are drawn (`hand.size = 0`);
(2) top-level `Game.applyAction` rejects `"colorless"`, `"Colorless"`, `"multicolored"`,
`"Multicolored"`, `.decline`, `.accept`, `.chooseMode 5`, and wrong player `⟨1⟩`;
(3) accepting Black (`idx = 2`) via `answerChooseOptionBasic` inserts `.black` into
Player 0's `commanderColorIdentity` (yielding `{U, R, B}`, matching
`Deck.commanderColorIdentity`), installs the indefinite Layer-5 `.chooseColorCommander ⟨0⟩`
effect making Clara Oswald monocolored Black across `.command`, `.stack`, `.battlefield`,
and `.graveyard` (while staying colorless face-down and leaving *The Tenth Doctor* `{U, R}`),
and advances via `continuePregameCommanderColors #[]`. -/
theorem concrete_pregame_chooseCommanderColor_witness :
    let p0 : PlayerId := ⟨0⟩
    let p1 : PlayerId := ⟨1⟩
    let g0 := concretePregameBase.continueOpeningShufflesFuelWith trampolineDrain 2 1
    g0.pending = .resolutionChoice p0 (.chooseOption (.chooseCommanderColor ⟨1⟩ #[])) ∧
    g0.pregameRandom = .none ∧
    ((g0.findPlayer? p0).map (·.hand.size)) = some 0 ∧
    g0.applyAction p0 (.chooseName "colorless") = .error "Choose a color" ∧
    g0.applyAction p0 (.chooseName "Colorless") = .error "Choose a color" ∧
    g0.applyAction p0 (.chooseName "multicolored") = .error "Choose a color" ∧
    g0.applyAction p0 (.chooseName "Multicolored") = .error "Choose a color" ∧
    g0.applyAction p0 .decline = .error "Choose a color (mode 0-4 or color name)" ∧
    g0.applyAction p0 .accept = .error "Choose a color (mode 0-4 or color name)" ∧
    g0.applyAction p0 (.chooseMode 5) = .error "Choose white, blue, black, red, or green (0-4)" ∧
    g0.answerResolutionChoice p1 (.mode 2) = .error s!"Only {g0.playerName p0} may choose" ∧
    (let gPostCi := g0.changePlayer p0 (.addCommanderColorIdentity .black)
     let gPostEff := gPostCi.createEffect
       (.layered (.chooseColorCommander p0) (.colors .set (ColorSet.singleton .black) ColorSet.empty) .indefinite)
       (cause := some (.gameRule .staticAbility)) (reconcileControl := false)
     let cmdName := ((g0.findObject? ⟨1⟩).map g0.name).getD "commander"
     let gPostLog := gPostEff.logMsg s!"{gPostEff.playerName p0} chooses black for {cmdName}"
     g0.answerChooseOptionBasic p0 (.chooseCommanderColor ⟨1⟩ #[]) (.mode 2) =
       .ok (gPostLog.continuePregameCommanderColors #[]) ∧
     ((gPostEff.findPlayer? p0).map (·.commanderColorIdentity)) =
       some (ColorSet.ofList [.blue, .red, .black]) ∧
     gPostEff.colors concreteClaraObj = ColorSet.singleton .black ∧
     gPostEff.colors { concreteClaraObj with zone := .stack } = ColorSet.singleton .black ∧
     gPostEff.colors { concreteClaraObj with zone := .battlefield } = ColorSet.singleton .black ∧
     gPostEff.colors { concreteClaraObj with zone := .graveyard p0 } = ColorSet.singleton .black ∧
     gPostEff.colors { concreteClaraObj with zone := .battlefield, status := { concreteClaraObj.status with faceDown := true } } =
       ColorSet.empty ∧
     gPostEff.colors concreteDocObj = ColorSet.ofList [.blue, .red]) := by
  intro p0 p1 g0
  have hpord : concretePregameBase.playersInOrderFrom concretePregameBase.startingPlayer
      (fun pl => concretePregameBase.stillInGame pl.id) = #[⟨0⟩, ⟨1⟩] := by
    unfold playersInOrderFrom
    simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
      concretePregameBase, List.size_toArray, List.length_cons, List.length_nil,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range'_succ, List.range'_zero,
      List.forIn'_cons, List.forIn'_nil, Id.run, Pure.pure, Bind.bind]
    rfl
  have hcmds0 : concretePregameBase.zoneObjects .command = #[concreteDocObj, concreteClaraObj] := rfl
  have hrbDoc : concreteDocObj.printed.rulebreaker? = none := by
    unfold concreteDocObj concreteDoctorCard CardDef.rulebreaker?
    rw [← Array.findSome?_toList]
    rfl
  have hrb1 : concreteClaraObj.printed.rulebreaker? = some .chooseCommanderColor := by
    unfold concreteClaraObj concreteClaraCard CardDef.rulebreaker?
    rw [← Array.findSome?_toList]
    dsimp only [List.toList_toArray, List.findSome?_cons]
    unfold RuleModification.flatten
    rw [← Array.findSome?_toList]
    rfl
  have hcand : concretePregameBase.pregameCommanderColorCandidates = #[⟨1⟩] := by
    unfold pregameCommanderColorCandidates
    rw [hpord, hcmds0]
    simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil, Id.run, Pure.pure, Bind.bind,
      hrbDoc, hrb1]
    rfl
  have hfind1Idx : concretePregameBase.findObjectIdx? ⟨1⟩ = some 1 := by
    unfold findObjectIdx?
    change concretePregameBase.objects.findIdx? (fun x => x.id == ⟨1⟩) = some 1
    rw [Array.findIdx?_eq_some_iff_getElem]
    exact ⟨by decide, rfl, fun j hj => by
      cases j with
      | zero => simp [concretePregameBase, concreteDocObj]; decide
      | succ k => omega⟩
  have hfind1 : concretePregameBase.findObject? ⟨1⟩ = some concreteClaraObj := by
    unfold findObject?; rw [hfind1Idx]; rfl
  have hlive0 : concretePregameBase.stillInGame p0 = true := rfl
  have hg0Eq : g0 = concretePregameBase.continuePregameCommanderColorsWith trampolineDrain (#[⟨1⟩] ++ #[]) := by
    dsimp only [g0]
    rw [continueOpeningShufflesFuelWith_done_eq_beginPregameCommanderColors concretePregameBase trampolineDrain 2 0 (by decide)]
    unfold beginPregameCommanderColorsWith
    rw [hcand]
    rfl
  have ⟨hpend0, hpre0⟩ :=
    continuePregameCommanderColorsWith_opens_prompt concretePregameBase trampolineDrain ⟨1⟩ #[] concreteClaraObj
      hfind1 hlive0 rfl rfl hrb1
  rw [← hg0Eq] at hpend0 hpre0
  have hg0Exact : g0 =
      (((concretePregameBase.change (.pregameRandom .none)).change
        (.pending (.resolutionChoice p0 (.chooseOption (.chooseCommanderColor ⟨1⟩ #[])))))
        |>.logMsg s!"{concretePregameBase.playerName p0} must choose a color for {concretePregameBase.name concreteClaraObj} before the game begins (CR 105.4)") := by
    rw [hg0Eq]
    unfold continuePregameCommanderColorsWith continuePregameCommanderColorsFuelWith
    have hhead : (#[(⟨1⟩ : ObjectId)] ++ (#[] : Array ObjectId))[0]? = some ⟨1⟩ := rfl
    have hcond : (!concretePregameBase.stillInGame concreteClaraObj.owner || !concreteClaraObj.isCommander ||
        concreteClaraObj.zone != .command || concreteClaraObj.printed.rulebreaker? != some .chooseCommanderColor) = false := by
      simp [hrb1]; decide
    simp only [hhead, hfind1, hcond, Bool.false_eq_true, ↓reduceIte]
    rfl
  let gPreStep := concretePregameBase.change (.pregameRandom .none)
  let gPendStep := gPreStep.change (.pending (.resolutionChoice p0 (.chooseOption (.chooseCommanderColor ⟨1⟩ #[]))))
  have ⟨hv1, hev1⟩ := (change_simple_fields_cc concretePregameBase).2.2 .none
  have ⟨hv2, hev2⟩ := (change_simple_fields_cc gPreStep).2.1 (.resolutionChoice p0 (.chooseOption (.chooseCommanderColor ⟨1⟩ #[])))
  have ⟨hv3, hev3⟩ := (change_simple_fields_cc gPendStep).1
    s!"{concretePregameBase.playerName p0} must choose a color for {concretePregameBase.name concreteClaraObj} before the game begins (CR 105.4)"
  have hvG0 : SameGameView concretePregameBase g0 := by
    rw [hg0Exact]; exact sameGameView_trans hv1 (sameGameView_trans hv2 hv3)
  have hevG0 : g0.stateIndex.EventsValid g0.events := by
    rw [hg0Exact]; exact hev3 (hev2 (hev1 StateIndex.empty_eventsValid))
  have hg0Players : g0.players = concretePregameBase.players := hvG0.players
  have hg0Over : g0.over = false := by unfold Game.over; rw [hvG0.result]; rfl
  have hg0ActiveEff : g0.activeEffects = #[] := hvG0.activeEffects
  have hg0Cnt0 : g0.stateIndex.objCount = 0 := hvG0.objCount
  have hg0ObjSz : g0.objects.size = 2 := hvG0.objsSize
  have hg0Obj0 : SameCoreObjFields concreteDocObj (g0.objects[0]'(by omega)) :=
    hvG0.objsCore 0 (by decide)
  have hg0Obj1 : SameCoreObjFields concreteClaraObj (g0.objects[1]'(by omega)) :=
    hvG0.objsCore 1 (by decide)
  have hliveG0 : g0.stillInGame p0 = true := by
    unfold stillInGame HasPlayer playerOf
    simp [hg0Players, concretePregameBase, p0]
  have hdecG0 : g0.decidesFor p0 p0 = true := by
    unfold decidesFor controllingPlayerOf?; rw [hg0ActiveEff]; rfl
  have hpend0' : g0.pending = .resolutionChoice p0 (.chooseOption (.chooseCommanderColor ⟨1⟩ #[])) := hpend0
  have hrawG0 : g0.rawActor = some p0 := by
    unfold rawActor
    simp only [hg0Over, Bool.false_eq_true, ↓reduceIte, hpend0', hliveG0]
    rfl
  have happEq : ∀ a : Action,
      (match a with | .concede | .supplyOrder _ | .supplyIndex _ => False | _ => True) →
      g0.applyAction p0 a = g0.applyActionFor p0 a := by
    intro a ha
    unfold applyAction
    simp only [hg0Over, Bool.false_eq_true, ↓reduceIte, hrawG0, hdecG0, bind, Except.bind]
    cases a <;> first | exact False.elim ha | rfl
  have hhand0 : ((g0.findPlayer? p0).map (·.hand.size)) = some 0 := by
    unfold findPlayer? HasPlayer playerOf
    simp [hg0Players, concretePregameBase, p0]
  have hlow_c1 : "colorless".trimAscii.toString.toLower = "colorless" :=
    trimAscii_toString_toLower_eq_no_ws_cc "colorless" "colorless" (by decide) (by decide)
  have hlow_c2 : "Colorless".trimAscii.toString.toLower = "colorless" :=
    trimAscii_toString_toLower_eq_no_ws_cc "Colorless" "colorless" (by decide) (by decide)
  have hlow_m1 : "multicolored".trimAscii.toString.toLower = "multicolored" :=
    trimAscii_toString_toLower_eq_no_ws_cc "multicolored" "multicolored" (by decide) (by decide)
  have hlow_m2 : "Multicolored".trimAscii.toString.toLower = "multicolored" :=
    trimAscii_toString_toLower_eq_no_ws_cc "Multicolored" "multicolored" (by decide) (by decide)
  refine ⟨hpend0', hpre0, hhand0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [happEq _ trivial]; exact applyActionFor_chooseName_colorless_chooseCommanderColor_error g0 p0 ⟨1⟩ #[] "colorless" hlow_c1 hpend0'
  · rw [happEq _ trivial]; exact applyActionFor_chooseName_colorless_chooseCommanderColor_error g0 p0 ⟨1⟩ #[] "Colorless" hlow_c2 hpend0'
  · rw [happEq _ trivial]; exact applyActionFor_chooseName_multicolored_chooseCommanderColor_error g0 p0 ⟨1⟩ #[] "multicolored" hlow_m1 hpend0'
  · rw [happEq _ trivial]; exact applyActionFor_chooseName_multicolored_chooseCommanderColor_error g0 p0 ⟨1⟩ #[] "Multicolored" hlow_m2 hpend0'
  · rw [happEq _ trivial]; exact applyActionFor_decline_chooseCommanderColor_error g0 p0 ⟨1⟩ #[] hpend0'
  · rw [happEq _ trivial]; exact applyActionFor_accept_chooseCommanderColor_error g0 p0 ⟨1⟩ #[] hpend0'
  · rw [happEq _ trivial]; exact applyActionFor_chooseMode_ge_five_chooseCommanderColor_error g0 p0 ⟨1⟩ #[] 5 (Nat.le_refl 5) hpend0'
  · exact answerResolutionChoice_chooseCommanderColor_wrong_player_error g0 p1 p0 ⟨1⟩ #[] (.mode 2) (by decide) hpend0'
  · intro gPostCi gPostEff cmdName gPostLog
    have hmode2 : g0.answerChooseOptionBasic p0 (.chooseCommanderColor ⟨1⟩ #[]) (.mode 2) =
        .ok (gPostLog.continuePregameCommanderColors #[]) :=
      answerChooseOptionBasic_chooseCommanderColor_black_cc g0 p0 ⟨1⟩ #[]
    have ⟨hvCi, hevCiFn⟩ := changePlayer_addCmdCi_fields_cc g0 p0 .black
    have hmodCiPlayers :
        (g0.modifyPlayer p0 (fun pl => pl.applyChange (.addCommanderColorIdentity .black))).players =
        concretePregameBase.players.set 0 ((concretePregameBase.players[0]'(by decide)).applyChange (.addCommanderColorIdentity .black)) (by decide) := by
      unfold Game.modifyPlayer
      simp only [hg0Players]
      rfl
    have hplCi : gPostCi.players =
        concretePregameBase.players.set 0 ((concretePregameBase.players[0]'(by decide)).applyChange (.addCommanderColorIdentity .black)) (by decide) :=
      hvCi.players.trans hmodCiPlayers
    have hmodCiFields :
        (g0.modifyPlayer p0 (fun pl => pl.applyChange (.addCommanderColorIdentity .black))).activeEffects = g0.activeEffects ∧
        (g0.modifyPlayer p0 (fun pl => pl.applyChange (.addCommanderColorIdentity .black))).stateIndex.objCount = g0.stateIndex.objCount ∧
        (g0.modifyPlayer p0 (fun pl => pl.applyChange (.addCommanderColorIdentity .black))).currentBatch = g0.currentBatch ∧
        (g0.modifyPlayer p0 (fun pl => pl.applyChange (.addCommanderColorIdentity .black))).delayedTriggers = g0.delayedTriggers ∧
        (g0.modifyPlayer p0 (fun pl => pl.applyChange (.addCommanderColorIdentity .black))).pendingPfeCheck = g0.pendingPfeCheck ∧
        (g0.modifyPlayer p0 (fun pl => pl.applyChange (.addCommanderColorIdentity .black))).objects = g0.objects := by
      unfold Game.modifyPlayer; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have haeCi : gPostCi.activeEffects = #[] := hvCi.activeEffects.trans (hmodCiFields.1.trans hg0ActiveEff)
    have hcntCi : gPostCi.stateIndex.objCount = 0 := hvCi.objCount.trans (hmodCiFields.2.1.trans hg0Cnt0)
    have hszCi : gPostCi.objects.size = 2 := by
      rw [hvCi.objsSize, hmodCiFields.2.2.2.2.2, hg0ObjSz]
    have hobjCi : ∀ (k : Nat) (hk : k < g0.objects.size),
        SameCoreObjFields (g0.objects[k]'hk) (gPostCi.objects[k]'(by omega)) := by
      intro k hk
      have hcore := hvCi.objsCore k (by rw [hmodCiFields.2.2.2.2.2]; exact hk)
      have heq : (g0.modifyPlayer p0 (fun pl => pl.applyChange (.addCommanderColorIdentity .black))).objects[k]'(by
          rw [hmodCiFields.2.2.2.2.2]; exact hk) = g0.objects[k]'hk := by
        unfold Game.modifyPlayer; split <;> rfl
      rw [heq] at hcore
      exact hcore
    have hnoBfCi : ∀ (k : Nat) (hk : k < gPostCi.objects.size), gPostCi.objects[k].zone ≠ .battlefield := by
      intro k hk
      have hk0 : k < g0.objects.size := by omega
      rw [← (hobjCi k hk0).zone]
      have hk2 : k < 2 := by omega
      cases k with
      | zero => rw [← hg0Obj0.zone]; decide
      | succ k' =>
        cases k' with
        | zero => rw [← hg0Obj1.zone]; decide
        | succ _ => omega
    have hrbCi : ∀ pl ∈ gPostCi.players.toList, pl.ringBearerId = none := by
      rw [hplCi]
      intro pl hmem
      simp [concretePregameBase, Player.applyChange] at hmem
      rcases hmem with rfl | rfl <;> rfl
    have ⟨hvEff, hinfoEff⟩ :=
      createEffect_chooseColorCommander_fields_cc gPostCi p0 .black
        (hevCiFn hevG0)
        (hvCi.currentBatch.trans (hmodCiFields.2.2.1.trans hvG0.currentBatch))
        (hvCi.delayedTriggers.trans (hmodCiFields.2.2.2.1.trans hvG0.delayedTriggers))
        (hvCi.pendingPfeCheck.trans (hmodCiFields.2.2.2.2.1.trans hvG0.pendingPfeCheck))
        hcntCi (by omega) hnoBfCi hrbCi
    have hciEq : ((gPostEff.findPlayer? p0).map (·.commanderColorIdentity)) =
        some (ColorSet.ofList [.blue, .red, .black]) := by
      have hplEff : gPostEff.players = gPostCi.players := hvEff.players
      unfold findPlayer? HasPlayer playerOf
      simp [hplEff, hplCi, concretePregameBase, Player.applyChange, ColorSet.ofList, ColorSet.insert, p0]
    have heffList : gPostEff.activeEffects =
        #[(⟨gPostCi.nextEffectId⟩, ContinuousEffectSpec.layered (.chooseColorCommander p0)
          (.colors .set (ColorSet.singleton .black) ColorSet.empty) .indefinite)] := by
      rw [hvEff.activeEffects, haeCi]
      rfl
    have hnonOne : (gPostEff.effectCreatedInfo? ⟨gPostCi.nextEffectId⟩).all (fun info => !isOneShotEffectCause info.2) = true := by
      rw [hinfoEff]
      rfl
    have hcntEff : gPostEff.stateIndex.objCount = 0 := hvEff.objCount.trans hcntCi
    have hszEff : gPostEff.objects.size = 2 := hvEff.objsSize.trans hszCi
    have hnoBfEff : ∀ (k : Nat) (hk : k < gPostEff.objects.size), gPostEff.objects[k].zone ≠ .battlefield := by
      intro k hk
      have hk' : k < gPostCi.objects.size := hvEff.objsSize ▸ hk
      rw [← (hvEff.objsCore k hk').zone]
      exact hnoBfCi k hk'
    have hbfEmpty : gPostEff.battlefield = #[] :=
      battlefield_eq_empty_of_noBf_cc gPostEff hcntEff (by omega) hnoBfEff
    have hbfNoStat : ∀ src ∈ gPostEff.battlefield.toList, src.status.faceDown = true ∨
        ∀ ab ∈ (gPostEff.fastBaseCard false src).staticAbilities.toList, staticHasColorMod ab = false := by
      rw [hbfEmpty]; intro _ hm; cases hm
    have hcmdNoStat : ∀ src ∈ (gPostEff.zoneObjects .command).toList,
        ∀ ab ∈ src.printed.staticAbilities.toList, staticHasColorMod ab = false := by
      unfold zoneObjects
      have hne : (gPostEff.stateIndex.objCount == gPostEff.objects.size) = false := by
        rw [hcntEff]; exact beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Array.toList_filter, List.mem_filter]
      intro src ⟨hmem, _⟩ ab hab
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hmem) with ⟨k, hk, rfl⟩
      have hkCi : k < gPostCi.objects.size := hvEff.objsSize ▸ hk
      have hk0 : k < g0.objects.size := by omega
      have hpr := (sameCoreObjFields_trans (hobjCi k hk0) (hvEff.objsCore k hkCi)).printed
      rw [← hpr] at hab
      have hk2 : k < 2 := by omega
      cases k with
      | zero =>
        rw [← hg0Obj0.printed] at hab
        simp [concreteDocObj, concreteDoctorCard] at hab
      | succ k' =>
        cases k' with
        | zero =>
          rw [← hg0Obj1.printed] at hab
          simp [concreteClaraObj, concreteClaraCard] at hab
          subst hab
          rfl
        | succ _ => omega
    have hdocBase : gPostEff.baseColorsL5 concreteDocObj = ColorSet.ofList [.blue, .red] := by
      have hlsEff : gPostEff.layerSummary = { hasColor := true } := by
        unfold layerSummary; rw [heffList]; rfl
      have hbase := baseColorsL5_noCopy_noCda_cc gPostEff concreteDocObj
        (by rw [hlsEff]) rfl rfl rfl rfl rfl
      rw [hbase]
      unfold concreteDocObj concreteDoctorCard CardDef.colors KeywordAbility.hasDevoid KeywordAbility.hasSimple
      simp [ManaCost.colors, CardDef.splitFaces, ManaSymbol.colorContribution, ColorSet.union,
        ColorSet.singleton, ColorSet.empty, ColorSet.ofList, ColorSet.insert]
    refine ⟨hmode2, hciEq,
      (colors_chooseColorCommander_all_zones gPostEff concreteClaraObj ⟨gPostCi.nextEffectId⟩ p0 .black
        rfl rfl rfl rfl rfl hrb1 heffList hnonOne hbfNoStat hcmdNoStat).1,
      (colors_chooseColorCommander_all_zones gPostEff { concreteClaraObj with zone := .stack }
        ⟨gPostCi.nextEffectId⟩ p0 .black
        rfl rfl rfl rfl rfl hrb1 heffList hnonOne hbfNoStat hcmdNoStat).1,
      (colors_chooseColorCommander_all_zones gPostEff { concreteClaraObj with zone := .battlefield }
        ⟨gPostCi.nextEffectId⟩ p0 .black
        rfl rfl rfl rfl rfl hrb1 heffList hnonOne hbfNoStat hcmdNoStat).1,
      (colors_chooseColorCommander_all_zones gPostEff { concreteClaraObj with zone := .graveyard p0 }
        ⟨gPostCi.nextEffectId⟩ p0 .black
        rfl rfl rfl rfl rfl hrb1 heffList hnonOne hbfNoStat hcmdNoStat).1,
      colors_chooseColorCommander_faceDown_colorless gPostEff
        { concreteClaraObj with zone := .battlefield, status := { concreteClaraObj.status with faceDown := true } }
        ⟨gPostCi.nextEffectId⟩ p0 .black
        rfl rfl heffList hnonOne hbfNoStat hcmdNoStat,
      (colors_chooseColorCommander_nonMatching_unaffected gPostEff concreteDocObj
        ⟨gPostCi.nextEffectId⟩ p0 .black
        rfl (Or.inr (Or.inr (by rw [hrbDoc]; intro h; cases h))) heffList hnonOne hbfNoStat hcmdNoStat).trans hdocBase⟩

end Game

end Mtg.Engine
