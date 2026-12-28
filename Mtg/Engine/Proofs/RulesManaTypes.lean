import Mtg.Engine.Card.Parser.CostGrammar
import Mtg.Engine.Card.Parser.FrameSplit
import Mtg.Engine.Card.Parser.ManaGrammar
import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.ManaCost
import Mtg.Engine.Proofs.ManaPool
import Mtg.Engine.Proofs.RulesFiveColors

/-!
# CR 106.1 Mana Colors & Types Formal Proofs (`Mtg.Engine.Proofs.RulesManaTypes`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 106.1**
(**106.1a–b**, 6 November 2026 Comprehensive Rules):

> **106. Mana**
> **106.1.** Mana is the primary resource in the game. Players spend mana to
> pay costs, usually when casting spells and activating abilities.
> **106.1a** There are five colors of mana: white, blue, black, red, and green.
> **106.1b** There are six types of mana: white, blue, black, red, green, and
> colorless.

The suite builds on `Mtg.Engine.Proofs.RulesFiveColors`,
`Mtg.Engine.Proofs.ManaCost`, and `Mtg.Engine.Proofs.ManaPool`, and is
organized into five sections:

1. **Five Colors vs. Six Types of Mana, Exhaustiveness, Distinctness, Pigeonhole
   Bounds, Indexing & Notation (`Card/ManaTypes.lean`, `ManaSolver/FlowNet.lean`,
   CR 106.1a–b)**:
   - `allManaTypes`, `allManaTypes_eq`, `allManaTypes_eq_anyColorMana_push_colorless`,
     `allManaTypes_size`, `allManaTypes_toList_nodup`, `mem_allManaTypes`,
     `mem_anyColorMana_implies_mem_allManaTypes`,
     `mem_allManaTypes_iff_mem_anyColorMana_or_colorless`,
     `ManaType.eq_one_of_six`, `ManaType.colored_or_colorless`,
     `ManaType.colored_exclusive_colorless`, `ManaType.pairwise_distinct`,
     `ManaType.nodup_colored_length_le_five`, `ManaType.nodup_length_le_six`,
     `Game.manaTypeIdx_{white,blue,black,red,green,colorless}`,
     `Game.manaTypeIdx_colored_lt_five`, `Game.manaTypeIdx_lt_five_iff`,
     `Game.manaTypeIdx_eq_five_iff`, `Game.manaTypeIdx_injective`,
     `Game.manaTypeIdx_idxManaType`, `Game.anyColorMana_map_manaTypeIdx`,
     `Game.allManaTypes_map_manaTypeIdx`,
     `ManaType.letter_{white,blue,black,red,green,colorless}`,
     `ManaType.letter_injective`, `ManaType.letter_ne_{snow,generic_zero,x}`,
     `ManaType.toString_{white,blue,black,red,green,colorless}`,
     `ManaType.toString_injective`, `ManaType.toString_ne_{snow,generic}`,
     `manaSymbolsText_anyColorMana`, `manaSymbolsText_allManaTypes`.

2. **Oracle Mana-Type Symbol Parsing, `ManaOutput` Five-Color vs. Six-Type
   Semantics & `ManaSpec` Evaluation (`Parser/CostGrammar.lean`,
   `Parser/FrameSplit.lean`, `Parser/ManaGrammar.lean`, `Card/ManaTypes.lean`,
   `Card/ManaSpec.lean`, `Game/Layers/EvalExpr.lean`, CR 106.1a–b)**:
   - `Parser.parseManaSymbol?_colored`, `Parser.parseManaSymbol?_colorless`,
     `Parser.parseManaSymbol_colored`, `Parser.parseManaSymbol_colorless`,
     `Parser.parseManaTypeSymbol?_roundtrip`,
     `Parser.parseManaTypeSymbol?_lower_roundtrip`,
     `Parser.parseManaTypeSymbol?_rejects_{generic_zero,generic_one,generic_two,snow,x,hybrid,phyrexian,phyrexianColorless}`,
     `Parser.parseManaTypeSeq?_single`, `Parser.parseManaTypeSeq?_anyColor`,
     `Parser.parseManaTypeSeq?_allSix`,
     `ManaOutput.filterAmong_true`, `ManaOutput.filterAmong_false_mem_iff`,
     `ManaOutput.filterAmong_false_not_mem_colorless`,
     `ManaOutput.types_colorAmong_true_eq_six`,
     `ManaOutput.types_colorAmong_true_size`,
     `ManaOutput.types_colorAmong_false_eq_five`,
     `ManaOutput.types_colorAmong_false_size`,
     `ManaOutput.withType_colorAmong_true_mem`,
     `ManaOutput.withType_colorAmong_true_colorless_mem`,
     `ManaOutput.allows_colorAmong_true_all_six`,
     `ManaOutput.allows_colorAmong_false_rejects_colorless`,
     `ManaOutput.applyTextChanges_eq_self`,
     `ManaSpec.toConstantOutput?_fixedOne`,
     `ManaSpec.toConstantOutput?_oneOf_anyColor`,
     `ManaSpec.toConstantOutput?_colorAmong_explicit`,
     `EvalExpr.evalManaSpecWith_fixedOne`,
     `EvalExpr.evalManaSpecWith_oneOf_anyColor`,
     `EvalExpr.evalManaSpecWith_colorAmong_anyColor_false`,
     `EvalExpr.evalManaSpecWith_colorAmong_allSix_true`.

3. **Six-Type `ManaPool` Decomposition, `ManaVec` Projection, Cost Payment &
   Any-Color vs. Any-Type vs. Snow Boundaries (`Mana.lean`,
   `ManaSolver/FlowNet.lean`, CR 106.1, 106.1a–b, 107.4h, 609.4b)**:
   - `ManaPool.countWhere_eq_countP`, `ManaPool.countWhere_empty`,
     `ManaPool.countWhere_addUnit`, `ManaPool.get_empty`, `ManaPool.get_addUnit`,
     `ManaPool.get_addUnits`, `ManaPool.get_add_same`, `ManaPool.get_add_ne`,
     `ManaPool.total_eq_sum_six_types`,
     `ManaPool.spendableVec_total_eq_countSpendable`,
     `ManaPool.canPay_ofColor_single_iff`, `ManaPool.payUnits?_ofColor_single_same`,
     `ManaPool.payUnits?_ofColor_single_colorless_none`,
     `ManaPool.canPay_colorless_single_iff`, `ManaPool.payUnits?_colorless_single_same`,
     `ManaPool.payUnits?_colorless_single_colored_none`,
     `ManaPool.canPay_generic_one_all_six`, `ManaPool.payUnits?_generic_one_all_six`,
     `ManaPool.payUnits?_empty_{ofColor,colorless,generic_succ}_none`,
     `ManaPool.payUnits?_empty_{ofColor,colorless}_any_spend_none`,
     `ManaPool.payUnits?_ofColor_requires_color`,
     `ManaPool.payUnits?_colorless_requires_colorless`,
     `ManaPool.payUnits?_colorless_anyColor_requires_colorless`,
     `ManaPool.payUnits?_generic_one_conservation`,
     `ManaPool.canPay_ofColor_single_anyColor`,
     `ManaPool.canPay_colorless_single_anyColor_iff`,
     `ManaPool.payUnits?_colorless_single_colored_anyColor_none`,
     `ManaPool.canPay_ofColor_single_anyType`,
     `ManaPool.canPay_colorless_single_anyType`,
     `ManaPool.canPay_snow_single_nonsnow_anyType`,
     `ManaPool.canPay_snow_single_fromSnow`,
     `ManaPool.payUnits?_snow_anyType_requires_fromSnow`,
     `ManaCost.asAnyMana_{ofColor,colorless,snow}`,
     `Game.parseManaCost_{fixedNeed_size,anyColor,wildMask_lt_32,wildMask_colorless_bit_zero}`.

4. **Runtime Player Mana Pools, Mana Events & Spending Mana to Pay Spell and
   Ability Costs (`State/PlayerReducers.lean`, `Layers/ApplyChange.lean`,
   `TriggerMatch/Batch.lean`, `Timing.lean`, `Casting.lean`,
   `ProposalResume.lean`, `PriorityActions.lean`, `Actions.lean`, CR 106.1)**:
   - `Game.applyPlayerManaEvent_manaAdded_{pool,total,other_player,players_size}`,
     `Game.applyPlayerManaEvent_manaSpent_{pool,other_player,players_size}`,
     `Game.applyRulesEvent_manaAdded_pool`, `Game.applyRulesEvent_manaSpent_pool`,
     `Game.addMana_zero`, `Game.addMana_departed`,
     `Game.canPayCostNow_no_player`,
     `Game.payCost_no_player_error`,
     `Game.payCost_error_of_payUnits?_none`,
     `Game.payCost_ok_of_payUnits?_some`,
     `Game.canPayCostNow_iff_payCost_isOk`,
     `Game.applyActionFor_pay`, `Game.applyActionFor_tapForMana`,
     `Game.withSpendAsAnyColor_eq_self_of_no_effects`,
     `Game.pay_activateManaAbilities_wrong_player_error`,
     `Game.pay_activateManaAbilities_eq_finishProposedSpell`,
     `Game.finishProposedSpell_no_proposal_error`,
     `Game.payAndFinishProposedSpellWith_unpayable_reverses`,
     `Game.finishProposedSpell_spell_unpayable_reverses`,
     `Game.finishProposedSpell_ability_unpayable_reverses`,
     `Game.payAndFinishProposedSpellWith_spends_mana`,
     `Game.finishProposedSpell_ability_spends_mana`.

5. **Concrete End-to-End Non-Vacuity Witnesses (CR 106.1, 106.1a–b)**:
   - `Game.concrete_six_mana_types_pool_witness`: adds all six types of mana
     (`W, U, B, R, G, C`) to player 0's mana pool via `Game.applyRulesEvent`
     (`PlayerEvent.manaAdded`) and verifies exact per-type counts and six-type
     sum equality.
   - `Game.concrete_cast_spell_spends_mana_witness`: verifies `{1}{G}` (Grizzly
     Bears) is unpayable empty or with `{C}` alone, becomes payable once both
     `{C}` and `{G}` are added, succeeds in `Game.payCost ... (isSpellCast := true)`,
     and applying the emitted `PlayerEvent.manaSpent` empties the pool (`total = 0`).
   - `Game.concrete_activate_ability_spends_mana_witness`: verifies an
     activated ability costing `{C}` cannot be paid with `{G}` alone, becomes
     payable with `{C}`, succeeds in `Game.payCost ... (isSpellCast := false)`,
     and applying `PlayerEvent.manaSpent` empties the pool (`total = 0`).
   - `Game.concrete_proposed_spell_unpayable_reverses_witness` and
     `Game.concrete_proposed_ability_unpayable_reverses_witness`: verify that
     `Game.applyActionFor p0 .pay` reverses both unpayable proposed spells and
     unpayable proposed activated abilities.
   - `Game.concrete_anyColor_vs_anyType_vs_snow_witness`: confirms the sharp
     CR 106.1a / 106.1b / 107.4h boundaries across `spendAsAnyColor`,
     `spendAsAnyType`, and snow mana `{S}`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqManaType : LawfulBEq ManaType where
  eq_of_beq {a b} h := by
    cases a with
    | colored c1 =>
      cases b with
      | colored c2 =>
        change (c1 == c2) = true at h
        rw [eq_of_beq h]
      | colorless => cases h
    | colorless =>
      cases b with
      | colored _ => cases h
      | colorless => rfl
  rfl {a} := by
    cases a with
    | colored c =>
      change (c == c) = true
      exact beq_self_eq_true c
    | colorless => rfl

/-! ## Section 1: Five Colors & Six Types of Mana (`Card/ManaTypes.lean`, `FlowNet.lean`) -/

/-- Canonical array of all six mana types in WUBRGC order (CR 106.1b):
white, blue, black, red, green, and colorless. -/
def allManaTypes : Array ManaType :=
  anyColorMana.push .colorless

theorem allManaTypes_eq_anyColorMana_push_colorless :
    allManaTypes = anyColorMana.push .colorless := rfl

theorem allManaTypes_eq :
    allManaTypes =
      #[.colored .white, .colored .blue, .colored .black,
        .colored .red, .colored .green, .colorless] := rfl

/-- CR 106.1b: There are exactly six types of mana. -/
theorem allManaTypes_size : allManaTypes.size = 6 := rfl

/-- CR 106.1b: The six canonical mana types are pairwise distinct (no duplicates). -/
theorem allManaTypes_toList_nodup : allManaTypes.toList.Nodup := by
  decide

/-- CR 106.1b: Every `ManaType` is one of the six canonical types. -/
theorem mem_allManaTypes (t : ManaType) : t ∈ allManaTypes.toList := by
  cases t with
  | colored c => cases c <;> decide
  | colorless => decide

/-- CR 106.1a → 106.1b: Every color of mana is a type of mana. -/
theorem mem_anyColorMana_implies_mem_allManaTypes {t : ManaType}
    (_h : t ∈ anyColorMana.toList) : t ∈ allManaTypes.toList :=
  mem_allManaTypes t

/-- CR 106.1a–b: The six types of mana are precisely the five colors of mana
plus colorless. -/
theorem mem_allManaTypes_iff_mem_anyColorMana_or_colorless (t : ManaType) :
    t ∈ allManaTypes.toList ↔ t ∈ anyColorMana.toList ∨ t = .colorless := by
  cases t with
  | colored c => cases c <;> decide
  | colorless => decide

namespace ManaType

/-- CR 106.1b: Every `ManaType` is white, blue, black, red, green, or colorless. -/
theorem eq_one_of_six (t : ManaType) :
    t = .colored .white ∨ t = .colored .blue ∨ t = .colored .black ∨
    t = .colored .red ∨ t = .colored .green ∨ t = .colorless := by
  cases t with
  | colored c =>
    cases c
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | colorless =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- CR 106.1a–b: Every mana type is either one of the five colors or colorless. -/
theorem colored_or_colorless (t : ManaType) :
    (∃ c : Color, t = .colored c) ∨ t = .colorless := by
  cases t with
  | colored c => exact Or.inl ⟨c, rfl⟩
  | colorless => exact Or.inr rfl

/-- CR 106.1a–b: Being colored and being colorless are mutually exclusive. -/
theorem colored_exclusive_colorless (t : ManaType) :
    ¬ ((∃ c : Color, t = .colored c) ∧ t = .colorless) := by
  rintro ⟨⟨c, hc⟩, hcl⟩
  rw [hc] at hcl
  cases hcl

/-- CR 106.1b: All six types of mana are pairwise distinct. -/
theorem pairwise_distinct :
    ManaType.colored .white ≠ .colored .blue ∧
    ManaType.colored .white ≠ .colored .black ∧
    ManaType.colored .white ≠ .colored .red ∧
    ManaType.colored .white ≠ .colored .green ∧
    ManaType.colored .white ≠ .colorless ∧
    ManaType.colored .blue ≠ .colored .black ∧
    ManaType.colored .blue ≠ .colored .red ∧
    ManaType.colored .blue ≠ .colored .green ∧
    ManaType.colored .blue ≠ .colorless ∧
    ManaType.colored .black ≠ .colored .red ∧
    ManaType.colored .black ≠ .colored .green ∧
    ManaType.colored .black ≠ .colorless ∧
    ManaType.colored .red ≠ .colored .green ∧
    ManaType.colored .red ≠ .colorless ∧
    ManaType.colored .green ≠ .colorless := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hrest
    have herase : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- CR 106.1a: Any duplicate-free list of colored mana types has at most five elements. -/
theorem nodup_colored_length_le_five (xs : List ManaType) (hnd : xs.Nodup)
    (hcol : ∀ t ∈ xs, ∃ c : Color, t = .colored c) :
    xs.length ≤ 5 := by
  have hsub : ∀ t ∈ xs, t ∈ anyColorMana.toList := by
    intro t ht
    rcases hcol t ht with ⟨c, rfl⟩
    exact Array.mem_toList_iff.mpr ((mem_anyColorMana_iff (.colored c)).mpr ⟨c, rfl⟩)
  have hle := nodup_length_le_of_subset hnd hsub
  have hlen : anyColorMana.toList.length = 5 := rfl
  omega

/-- CR 106.1b: Any duplicate-free list of mana types has at most six elements. -/
theorem nodup_length_le_six (xs : List ManaType) (hnd : xs.Nodup) :
    xs.length ≤ 6 := by
  have hle := nodup_length_le_of_subset hnd (fun t _ => mem_allManaTypes t)
  have hlen : allManaTypes.toList.length = 6 := rfl
  omega

theorem letter_white : (ManaType.colored .white).letter = "W" := rfl
theorem letter_blue : (ManaType.colored .blue).letter = "U" := rfl
theorem letter_black : (ManaType.colored .black).letter = "B" := rfl
theorem letter_red : (ManaType.colored .red).letter = "R" := rfl
theorem letter_green : (ManaType.colored .green).letter = "G" := rfl
theorem letter_colorless : ManaType.colorless.letter = "C" := rfl

theorem letter_injective {a b : ManaType} (h : a.letter = b.letter) : a = b := by
  cases a with
  | colored c1 =>
    cases b with
    | colored c2 => cases c1 <;> cases c2 <;> first | rfl | exact absurd h (by decide)
    | colorless => cases c1 <;> exact absurd h (by decide)
  | colorless =>
    cases b with
    | colored c2 => cases c2 <;> exact absurd h (by decide)
    | colorless => rfl

/-- CR 106.1b / 107.4h: Snow (`"S"`) is not one of the six mana-type letters. -/
theorem letter_ne_snow (t : ManaType) : t.letter ≠ "S" := by
  cases t with
  | colored c => cases c <;> decide
  | colorless => decide

/-- CR 106.1b / 107.4b: Generic (`"0"`) is not a mana-type letter. -/
theorem letter_ne_generic_zero (t : ManaType) : t.letter ≠ "0" := by
  cases t with
  | colored c => cases c <;> decide
  | colorless => decide

/-- CR 106.1b / 107.3: Variable `{X}` is not a mana-type letter. -/
theorem letter_ne_x (t : ManaType) : t.letter ≠ "X" := by
  cases t with
  | colored c => cases c <;> decide
  | colorless => decide

theorem toString_white : toString (ManaType.colored .white) = "white" := rfl
theorem toString_blue : toString (ManaType.colored .blue) = "blue" := rfl
theorem toString_black : toString (ManaType.colored .black) = "black" := rfl
theorem toString_red : toString (ManaType.colored .red) = "red" := rfl
theorem toString_green : toString (ManaType.colored .green) = "green" := rfl
theorem toString_colorless : toString ManaType.colorless = "colorless" := rfl

theorem toString_injective {a b : ManaType} (h : toString a = toString b) : a = b := by
  cases a with
  | colored c1 =>
    cases b with
    | colored c2 => cases c1 <;> cases c2 <;> first | rfl | exact absurd h (by decide)
    | colorless => cases c1 <;> exact absurd h (by decide)
  | colorless =>
    cases b with
    | colored c2 => cases c2 <;> exact absurd h (by decide)
    | colorless => rfl

/-- CR 106.1b: `"snow"` is not the name of any of the six mana types. -/
theorem toString_ne_snow (t : ManaType) : toString t ≠ "snow" := by
  cases t with
  | colored c => cases c <;> decide
  | colorless => decide

/-- CR 106.1b: `"generic"` is not the name of any of the six mana types. -/
theorem toString_ne_generic (t : ManaType) : toString t ≠ "generic" := by
  cases t with
  | colored c => cases c <;> decide
  | colorless => decide

end ManaType

theorem manaSymbolsText_anyColorMana :
    manaSymbolsText anyColorMana = "{W}{U}{B}{R}{G}" := rfl

theorem manaSymbolsText_allManaTypes :
    manaSymbolsText allManaTypes = "{W}{U}{B}{R}{G}{C}" := rfl

namespace Game

theorem manaTypeIdx_white : manaTypeIdx (.colored .white) = 0 := rfl
theorem manaTypeIdx_blue : manaTypeIdx (.colored .blue) = 1 := rfl
theorem manaTypeIdx_black : manaTypeIdx (.colored .black) = 2 := rfl
theorem manaTypeIdx_red : manaTypeIdx (.colored .red) = 3 := rfl
theorem manaTypeIdx_green : manaTypeIdx (.colored .green) = 4 := rfl
theorem manaTypeIdx_colorless : manaTypeIdx .colorless = 5 := rfl

/-- CR 106.1a: The five colors of mana occupy canonical indices `0..4`. -/
theorem manaTypeIdx_colored_lt_five (c : Color) : manaTypeIdx (.colored c) < 5 := by
  cases c <;> decide

/-- CR 106.1a–b: A mana type has index `< 5` iff it is one of the five colors. -/
theorem manaTypeIdx_lt_five_iff (t : ManaType) :
    manaTypeIdx t < 5 ↔ ∃ c : Color, t = .colored c := by
  cases t with
  | colored c => exact ⟨fun _ => ⟨c, rfl⟩, fun _ => manaTypeIdx_colored_lt_five c⟩
  | colorless => exact ⟨fun h => absurd h (by decide), fun ⟨_, hc⟩ => by cases hc⟩

/-- CR 106.1b: Index `5` belongs exclusively to colorless mana. -/
theorem manaTypeIdx_eq_five_iff (t : ManaType) :
    manaTypeIdx t = 5 ↔ t = .colorless := by
  cases t with
  | colored c => cases c <;> decide
  | colorless => decide

theorem manaTypeIdx_injective {a b : ManaType} (h : manaTypeIdx a = manaTypeIdx b) :
    a = b := by
  have h1 := congrArg idxManaType h
  rw [idxManaType_manaTypeIdx, idxManaType_manaTypeIdx] at h1
  exact h1

/-- CR 106.1b: `manaTypeIdx` and `idxManaType` form a bijection between `ManaType`
and `{0, 1, 2, 3, 4, 5}`. -/
theorem manaTypeIdx_idxManaType {i : Nat} (hi : i < 6) :
    manaTypeIdx (idxManaType i) = i := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  | _ + 6, h => omega

theorem anyColorMana_map_manaTypeIdx :
    anyColorMana.map manaTypeIdx = #[0, 1, 2, 3, 4] := by
  simp [anyColorMana, Color.all, manaTypeIdx]

theorem allManaTypes_map_manaTypeIdx :
    allManaTypes.map manaTypeIdx = #[0, 1, 2, 3, 4, 5] := by
  simp [allManaTypes, anyColorMana, Color.all, manaTypeIdx]

end Game

/-! ## Section 2: Oracle Mana-Type Parsing, `ManaOutput` & `ManaSpec` (CR 106.1a–b) -/

namespace Parser

private theorem trimAscii_copy_eq_self_mt (s : String)
    (hno : s.toList.all (fun c => !c.isWhitespace) = true) :
    s.trimAscii.copy = s := by
  have hno' : ∀ c ∈ s.toList, c.isWhitespace = false := by
    intro c hc
    have h1 := List.all_eq_true.mp hno c hc
    cases hw : c.isWhitespace
    · rfl
    · simp [hw] at h1
  have hstart : s.startsWith Char.isWhitespace = false := by
    rw [String.startsWith_bool_eq_head?]
    cases hl : s.toList with
    | nil => rfl
    | cons c rest =>
      simp [hno' c (by rw [hl]; exact List.mem_cons_self)]
  have hend : s.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    cases hl : s.toList.getLast? with
    | none => rfl
    | some c =>
      simp [hno' c (List.mem_of_getLast? hl)]
  change (s.toSlice.trimAsciiStart.trimAsciiEnd).copy = s
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice, String.dropWhile_eq_toSlice hstart,
      String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

private theorem str_startsWith_lbrace_mt (s : String) (u : List Char)
    (h : s.toList = '{' :: u) : s.startsWith "{" = true := by
  rw [String.startsWith_string_iff]
  exact ⟨u, by simpa using h.symm⟩

private def splitOnCharFuel (s : String) (sepCh : Char) (b i : String.Pos.Raw)
    (r : List String) : Nat → List String
  | 0 => r.reverse
  | fuel + 1 =>
    if String.Pos.Raw.atEnd s i then
      (String.Pos.Raw.extract s b i :: r).reverse
    else if String.Pos.Raw.get s i == sepCh then
      let i' := String.Pos.Raw.next s i
      splitOnCharFuel s sepCh i' i' (String.Pos.Raw.extract s b (i'.unoffsetBy ⟨1⟩) :: r) fuel
    else
      splitOnCharFuel s sepCh b (String.Pos.Raw.next s i) r fuel

private theorem next_byteIdx_gt_mt (s : String) (i : String.Pos.Raw) :
    i.byteIdx < (String.Pos.Raw.next s i).byteIdx := by
  unfold String.Pos.Raw.next
  have hpos : 0 < (String.Pos.Raw.get s i).utf8Size := Char.utf8Size_pos _
  change i.byteIdx < i.byteIdx + (String.Pos.Raw.get s i).utf8Size
  omega

private theorem splitOnAux_char_eq_mt (s sep : String) (sepCh : Char)
    (hget0 : String.Pos.Raw.get sep 0 = sepCh)
    (hnext0 : String.Pos.Raw.next sep 0 = ⟨1⟩)
    (hend1 : String.Pos.Raw.atEnd sep ⟨1⟩ = true)
    (b i : String.Pos.Raw) (r : List String) (fuel : Nat)
    (hf : s.utf8ByteSize - i.byteIdx < fuel) :
    s.splitOnAux sep b i 0 r = splitOnCharFuel s sepCh b i r fuel := by
  induction fuel generalizing b i r with
  | zero => omega
  | succ fuel ih =>
    rw [String.splitOnAux.eq_def]
    unfold splitOnCharFuel
    cases hat : String.Pos.Raw.atEnd s i with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hun0 : i.unoffsetBy 0 = i := by
        cases i; simp [String.Pos.Raw.unoffsetBy]
      rw [hget0]
      have hlt : i.byteIdx < (String.Pos.Raw.next s i).byteIdx := next_byteIdx_gt_mt s i
      have hiLt : i.byteIdx < s.utf8ByteSize := by
        unfold String.Pos.Raw.atEnd at hat
        simp only [decide_eq_false_iff_not, Nat.not_le] at hat
        exact hat
      cases hEq : (String.Pos.Raw.get s i == sepCh) with
      | true =>
        simp only [↓reduceIte, hnext0, hend1]
        exact ih _ _ _ (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hun0]
        exact ih _ _ _ (by omega)

private theorem splitOn_rbrace_eq_mt (s : String) :
    s.splitOn "}" = splitOnCharFuel s '}' 0 0 [] (s.utf8ByteSize + 1) := by
  unfold String.splitOn
  have hne : (("}" : String) == "") = false := by decide
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact splitOnAux_char_eq_mt s "}" '}' (by decide) (by decide) (by decide) 0 0 [] (s.utf8ByteSize + 1) (by simp)

private theorem splitOn_slash_eq_mt (s : String) :
    s.splitOn "/" = splitOnCharFuel s '/' 0 0 [] (s.utf8ByteSize + 1) := by
  unfold String.splitOn
  have hne : (("/" : String) == "") = false := by decide
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact splitOnAux_char_eq_mt s "/" '/' (by decide) (by decide) (by decide) 0 0 [] (s.utf8ByteSize + 1) (by simp)

private theorem str_drop1_eq_mt (s t : String) (h : s.toList.drop 1 = t.toList) :
    (s.drop 1).copy = t :=
  String.toList_inj.mp (by rw [String.toList_copy_drop, h])

private theorem str_map_toUpper_eq_mt (s t : String)
    (h : s.toList.map Char.toUpper = t.toList) :
    s.map Char.toUpper = t :=
  String.toList_inj.mp (by rw [String.toList_map, h])

private theorem str_toLower_eq_mt (s t : String)
    (h : s.toList.map Char.toLower = t.toList) :
    s.toLower = t :=
  String.toList_inj.mp (by
    change (s.map Char.toLower).toList = t.toList
    rw [String.toList_map, h])

private theorem parseManaSymbol?_eval_mt (s tail head sym after : String) (rest : List String)
    (htrimS : s.trimAscii.copy = s)
    (hstarts : s.startsWith "{" = true)
    (hdrop : (s.drop 1).copy = tail)
    (hsplit : tail.splitOn "}" = head :: rest)
    (htrimH : head.trimAscii.copy = head)
    (hupper : head.map Char.toUpper = sym)
    (htrimA : (String.intercalate "}" rest).trimAscii.copy = after) :
    parseManaSymbol? s =
      let color? : String → Option Color
        | "W" => some .white
        | "U" => some .blue
        | "B" => some .black
        | "R" => some .red
        | "G" => some .green
        | _ => none
      if sym == "X" then some (.x, after)
      else if sym == "C" then some (.colorless, after)
      else if sym == "S" then some (.snow, after)
      else if sym == "D" then some (.landDrop, after)
      else if sym == "L" then some (.legendary, after)
      else
        match splitOnCharFuel sym '/' 0 0 [] (sym.utf8ByteSize + 1) with
        | [a, b, "P"] =>
          match color? a, color? b with
          | some ca, some cb => some (.hybridPhyrexian ca cb, after)
          | _, _ => none
        | [a, b] =>
          if a == "C" && b == "P" then some (.phyrexianColorless, after)
          else
          match color? a, color? b with
          | some ca, some cb => some (.hybrid ca cb, after)
          | some ca, none =>
            if b == "P" then some (.phyrexian ca, after)
            else none
          | none, some cb =>
            if a == "C" then some (.colorlessHybrid cb, after)
            else if a.all Char.isDigit && !a.isEmpty then some (.twobrid cb, after)
            else none
          | _, _ => none
        | _ =>
          match color? sym with
          | some c => some (.colored c, after)
          | none =>
            if sym.all Char.isDigit && !sym.isEmpty then
              sym.toNat?.map fun n => (.generic n, after)
            else none := by
  unfold parseManaSymbol?
  dsimp only
  rw [htrimS, hstarts]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hdrop, hsplit]
  dsimp only
  rw [htrimH, hupper, htrimA, splitOn_slash_eq_mt]
  repeat (first | rfl | split)

private theorem parseManaSymbol_eval_mt (s tail head sym after : String) (rest : List String)
    (htrimS : s.trimAscii.copy = s)
    (hstarts : s.startsWith "{" = true)
    (hdrop : (s.drop 1).copy = tail)
    (hsplit : tail.splitOn "}" = head :: rest)
    (htrimH : head.trimAscii.copy = head)
    (hupper : head.map Char.toUpper = sym)
    (htrimA : (String.intercalate "}" rest).trimAscii.copy = after) :
    parseManaSymbol s =
      let color? : String → Option Color
        | "W" => some .white
        | "U" => some .blue
        | "B" => some .black
        | "R" => some .red
        | "G" => some .green
        | _ => none
      if sym == "X" then some (.x, after)
      else if sym == "C" then some (.colorless, after)
      else if sym == "S" then some (.snow, after)
      else if sym == "D" then some (.landDrop, after)
      else if sym == "L" then some (.legendary, after)
      else if sym == "C/P" then some (.phyrexianColorless, after)
      else
        match splitOnCharFuel sym '/' 0 0 [] (sym.utf8ByteSize + 1) with
        | [a, b, "P"] =>
          match color? a, color? b with
          | some ca, some cb => some (.hybridPhyrexian ca cb, after)
          | _, _ => none
        | [a, b] =>
          match color? a, color? b with
          | some ca, some cb => some (.hybrid ca cb, after)
          | some ca, none =>
            if b == "P" then some (.phyrexian ca, after)
            else none
          | none, some cb =>
            if a == "C" then some (.colorlessHybrid cb, after)
            else if a.all Char.isDigit && !a.isEmpty then some (.twobrid cb, after)
            else none
          | _, _ => none
        | _ =>
          match color? sym with
          | some c => some (.colored c, after)
          | none =>
            if sym.all Char.isDigit && !sym.isEmpty then
              sym.toNat?.map fun n => (.generic n, after)
            else none := by
  unfold parseManaSymbol
  dsimp only
  rw [htrimS, hstarts]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hdrop, hsplit]
  dsimp only
  rw [htrimH, hupper, htrimA, splitOn_slash_eq_mt]
  repeat (first | rfl | split)

private theorem parseManaSymbol?_single_token (s tail head sym : String)
    (hnoS : s.toList.all (fun c => !c.isWhitespace) = true)
    (u : List Char) (hlb : s.toList = '{' :: u)
    (hdrop : s.toList.drop 1 = tail.toList)
    (hsplit : splitOnCharFuel tail '}' 0 0 [] (tail.utf8ByteSize + 1) = [head, ""])
    (hnoH : head.toList.all (fun c => !c.isWhitespace) = true)
    (hupper : head.toList.map Char.toUpper = sym.toList) :
    parseManaSymbol? s =
      let color? : String → Option Color
        | "W" => some .white
        | "U" => some .blue
        | "B" => some .black
        | "R" => some .red
        | "G" => some .green
        | _ => none
      if sym == "X" then some (.x, "")
      else if sym == "C" then some (.colorless, "")
      else if sym == "S" then some (.snow, "")
      else if sym == "D" then some (.landDrop, "")
      else if sym == "L" then some (.legendary, "")
      else
        match splitOnCharFuel sym '/' 0 0 [] (sym.utf8ByteSize + 1) with
        | [a, b, "P"] =>
          match color? a, color? b with
          | some ca, some cb => some (.hybridPhyrexian ca cb, "")
          | _, _ => none
        | [a, b] =>
          if a == "C" && b == "P" then some (.phyrexianColorless, "")
          else
          match color? a, color? b with
          | some ca, some cb => some (.hybrid ca cb, "")
          | some ca, none =>
            if b == "P" then some (.phyrexian ca, "")
            else none
          | none, some cb =>
            if a == "C" then some (.colorlessHybrid cb, "")
            else if a.all Char.isDigit && !a.isEmpty then some (.twobrid cb, "")
            else none
          | _, _ => none
        | _ =>
          match color? sym with
          | some c => some (.colored c, "")
          | none =>
            if sym.all Char.isDigit && !sym.isEmpty then
              sym.toNat?.map fun n => (.generic n, "")
            else none :=
  parseManaSymbol?_eval_mt s tail head sym "" [""]
    (trimAscii_copy_eq_self_mt s hnoS)
    (str_startsWith_lbrace_mt s u hlb)
    (str_drop1_eq_mt s tail hdrop)
    ((splitOn_rbrace_eq_mt tail).trans hsplit)
    (trimAscii_copy_eq_self_mt head hnoH)
    (str_map_toUpper_eq_mt head sym hupper)
    (trimAscii_copy_eq_self_mt "" (by decide))

private theorem parseManaSymbol_single_token (s tail head sym : String)
    (hnoS : s.toList.all (fun c => !c.isWhitespace) = true)
    (u : List Char) (hlb : s.toList = '{' :: u)
    (hdrop : s.toList.drop 1 = tail.toList)
    (hsplit : splitOnCharFuel tail '}' 0 0 [] (tail.utf8ByteSize + 1) = [head, ""])
    (hnoH : head.toList.all (fun c => !c.isWhitespace) = true)
    (hupper : head.toList.map Char.toUpper = sym.toList) :
    parseManaSymbol s =
      let color? : String → Option Color
        | "W" => some .white
        | "U" => some .blue
        | "B" => some .black
        | "R" => some .red
        | "G" => some .green
        | _ => none
      if sym == "X" then some (.x, "")
      else if sym == "C" then some (.colorless, "")
      else if sym == "S" then some (.snow, "")
      else if sym == "D" then some (.landDrop, "")
      else if sym == "L" then some (.legendary, "")
      else if sym == "C/P" then some (.phyrexianColorless, "")
      else
        match splitOnCharFuel sym '/' 0 0 [] (sym.utf8ByteSize + 1) with
        | [a, b, "P"] =>
          match color? a, color? b with
          | some ca, some cb => some (.hybridPhyrexian ca cb, "")
          | _, _ => none
        | [a, b] =>
          match color? a, color? b with
          | some ca, some cb => some (.hybrid ca cb, "")
          | some ca, none =>
            if b == "P" then some (.phyrexian ca, "")
            else none
          | none, some cb =>
            if a == "C" then some (.colorlessHybrid cb, "")
            else if a.all Char.isDigit && !a.isEmpty then some (.twobrid cb, "")
            else none
          | _, _ => none
        | _ =>
          match color? sym with
          | some c => some (.colored c, "")
          | none =>
            if sym.all Char.isDigit && !sym.isEmpty then
              sym.toNat?.map fun n => (.generic n, "")
            else none :=
  parseManaSymbol_eval_mt s tail head sym "" [""]
    (trimAscii_copy_eq_self_mt s hnoS)
    (str_startsWith_lbrace_mt s u hlb)
    (str_drop1_eq_mt s tail hdrop)
    ((splitOn_rbrace_eq_mt tail).trans hsplit)
    (trimAscii_copy_eq_self_mt head hnoH)
    (str_map_toUpper_eq_mt head sym hupper)
    (trimAscii_copy_eq_self_mt "" (by decide))

/-- CR 106.1a: `parseManaSymbol?` parses `{W}`, `{U}`, `{B}`, `{R}`, `{G}` to
the corresponding colored mana symbols. -/
theorem parseManaSymbol?_colored (c : Color) :
    parseManaSymbol? s!"\{{c.letter}}" = some (.colored c, "") := by
  cases c
  · rw [show s!"\{{Color.white.letter}}" = "{W}" from rfl]
    rw [parseManaSymbol?_single_token "{W}" "W}" "W" "W" (by decide) ['W', '}'] rfl rfl (by decide) (by decide) rfl]
    decide
  · rw [show s!"\{{Color.blue.letter}}" = "{U}" from rfl]
    rw [parseManaSymbol?_single_token "{U}" "U}" "U" "U" (by decide) ['U', '}'] rfl rfl (by decide) (by decide) rfl]
    decide
  · rw [show s!"\{{Color.black.letter}}" = "{B}" from rfl]
    rw [parseManaSymbol?_single_token "{B}" "B}" "B" "B" (by decide) ['B', '}'] rfl rfl (by decide) (by decide) rfl]
    decide
  · rw [show s!"\{{Color.red.letter}}" = "{R}" from rfl]
    rw [parseManaSymbol?_single_token "{R}" "R}" "R" "R" (by decide) ['R', '}'] rfl rfl (by decide) (by decide) rfl]
    decide
  · rw [show s!"\{{Color.green.letter}}" = "{G}" from rfl]
    rw [parseManaSymbol?_single_token "{G}" "G}" "G" "G" (by decide) ['G', '}'] rfl rfl (by decide) (by decide) rfl]
    decide

/-- CR 106.1b: `parseManaSymbol?` parses `{C}` to `.colorless`. -/
theorem parseManaSymbol?_colorless :
    parseManaSymbol? "{C}" = some (.colorless, "") := by
  rw [parseManaSymbol?_single_token "{C}" "C}" "C" "C" (by decide) ['C', '}'] rfl rfl (by decide) (by decide) rfl]
  decide

theorem parseManaSymbol_colored (c : Color) :
    parseManaSymbol s!"\{{c.letter}}" = some (.colored c, "") := by
  cases c
  · rw [show s!"\{{Color.white.letter}}" = "{W}" from rfl]
    rw [parseManaSymbol_single_token "{W}" "W}" "W" "W" (by decide) ['W', '}'] rfl rfl (by decide) (by decide) rfl]
    decide
  · rw [show s!"\{{Color.blue.letter}}" = "{U}" from rfl]
    rw [parseManaSymbol_single_token "{U}" "U}" "U" "U" (by decide) ['U', '}'] rfl rfl (by decide) (by decide) rfl]
    decide
  · rw [show s!"\{{Color.black.letter}}" = "{B}" from rfl]
    rw [parseManaSymbol_single_token "{B}" "B}" "B" "B" (by decide) ['B', '}'] rfl rfl (by decide) (by decide) rfl]
    decide
  · rw [show s!"\{{Color.red.letter}}" = "{R}" from rfl]
    rw [parseManaSymbol_single_token "{R}" "R}" "R" "R" (by decide) ['R', '}'] rfl rfl (by decide) (by decide) rfl]
    decide
  · rw [show s!"\{{Color.green.letter}}" = "{G}" from rfl]
    rw [parseManaSymbol_single_token "{G}" "G}" "G" "G" (by decide) ['G', '}'] rfl rfl (by decide) (by decide) rfl]
    decide

theorem parseManaSymbol_colorless :
    parseManaSymbol "{C}" = some (.colorless, "") := by
  rw [parseManaSymbol_single_token "{C}" "C}" "C" "C" (by decide) ['C', '}'] rfl rfl (by decide) (by decide) rfl]
  decide

/-- CR 106.1b: `parseManaTypeSymbol?` round-trips all six mana-type symbols
`{W}`, `{U}`, `{B}`, `{R}`, `{G}`, `{C}`. -/
theorem parseManaTypeSymbol?_roundtrip (t : ManaType) :
    parseManaTypeSymbol? s!"\{{t.letter}}" = some (t, "") := by
  unfold parseManaTypeSymbol?
  cases t with
  | colored c =>
    have h := parseManaSymbol?_colored c
    change (match parseManaSymbol? s!"\{{c.letter}}" with
      | some (ManaSymbol.colored d, rest) => some (ManaType.colored d, rest)
      | some (ManaSymbol.colorless, rest) => some (ManaType.colorless, rest)
      | _ => none) = some (ManaType.colored c, "")
    rw [h]
  | colorless =>
    have h := parseManaSymbol?_colorless
    change (match parseManaSymbol? "{C}" with
      | some (ManaSymbol.colored d, rest) => some (ManaType.colored d, rest)
      | some (ManaSymbol.colorless, rest) => some (ManaType.colorless, rest)
      | _ => none) = some (ManaType.colorless, "")
    rw [h]

/-- CR 106.1b: `parseManaTypeSymbol?` accepts lowercase forms `{w}`, `{u}`,
`{b}`, `{r}`, `{g}`, `{c}` for all six mana types. -/
theorem parseManaTypeSymbol?_lower_roundtrip (t : ManaType) :
    parseManaTypeSymbol? s!"\{{t.letter.toLower}}" = some (t, "") := by
  unfold parseManaTypeSymbol?
  cases t with
  | colored c =>
    cases c
    · have hlow : (ManaType.colored .white).letter.toLower = "w" := str_toLower_eq_mt "W" "w" (by decide)
      rw [hlow]
      have hs : "{" ++ "w" ++ "}" = "{w}" := rfl
      change (match parseManaSymbol? ("{" ++ "w" ++ "}") with
        | some (ManaSymbol.colored d, rest) => some (ManaType.colored d, rest)
        | some (ManaSymbol.colorless, rest) => some (ManaType.colorless, rest)
        | _ => none) = some (ManaType.colored .white, "")
      rw [hs, parseManaSymbol?_single_token "{w}" "w}" "w" "W" (by decide) ['w', '}'] rfl rfl (by decide) (by decide) (by decide)]
      decide
    · have hlow : (ManaType.colored .blue).letter.toLower = "u" := str_toLower_eq_mt "U" "u" (by decide)
      rw [hlow]
      have hs : "{" ++ "u" ++ "}" = "{u}" := rfl
      change (match parseManaSymbol? ("{" ++ "u" ++ "}") with
        | some (ManaSymbol.colored d, rest) => some (ManaType.colored d, rest)
        | some (ManaSymbol.colorless, rest) => some (ManaType.colorless, rest)
        | _ => none) = some (ManaType.colored .blue, "")
      rw [hs, parseManaSymbol?_single_token "{u}" "u}" "u" "U" (by decide) ['u', '}'] rfl rfl (by decide) (by decide) (by decide)]
      decide
    · have hlow : (ManaType.colored .black).letter.toLower = "b" := str_toLower_eq_mt "B" "b" (by decide)
      rw [hlow]
      have hs : "{" ++ "b" ++ "}" = "{b}" := rfl
      change (match parseManaSymbol? ("{" ++ "b" ++ "}") with
        | some (ManaSymbol.colored d, rest) => some (ManaType.colored d, rest)
        | some (ManaSymbol.colorless, rest) => some (ManaType.colorless, rest)
        | _ => none) = some (ManaType.colored .black, "")
      rw [hs, parseManaSymbol?_single_token "{b}" "b}" "b" "B" (by decide) ['b', '}'] rfl rfl (by decide) (by decide) (by decide)]
      decide
    · have hlow : (ManaType.colored .red).letter.toLower = "r" := str_toLower_eq_mt "R" "r" (by decide)
      rw [hlow]
      have hs : "{" ++ "r" ++ "}" = "{r}" := rfl
      change (match parseManaSymbol? ("{" ++ "r" ++ "}") with
        | some (ManaSymbol.colored d, rest) => some (ManaType.colored d, rest)
        | some (ManaSymbol.colorless, rest) => some (ManaType.colorless, rest)
        | _ => none) = some (ManaType.colored .red, "")
      rw [hs, parseManaSymbol?_single_token "{r}" "r}" "r" "R" (by decide) ['r', '}'] rfl rfl (by decide) (by decide) (by decide)]
      decide
    · have hlow : (ManaType.colored .green).letter.toLower = "g" := str_toLower_eq_mt "G" "g" (by decide)
      rw [hlow]
      have hs : "{" ++ "g" ++ "}" = "{g}" := rfl
      change (match parseManaSymbol? ("{" ++ "g" ++ "}") with
        | some (ManaSymbol.colored d, rest) => some (ManaType.colored d, rest)
        | some (ManaSymbol.colorless, rest) => some (ManaType.colorless, rest)
        | _ => none) = some (ManaType.colored .green, "")
      rw [hs, parseManaSymbol?_single_token "{g}" "g}" "g" "G" (by decide) ['g', '}'] rfl rfl (by decide) (by decide) (by decide)]
      decide
  | colorless =>
    have hlow : ManaType.colorless.letter.toLower = "c" := str_toLower_eq_mt "C" "c" (by decide)
    rw [hlow]
    have hs : "{" ++ "c" ++ "}" = "{c}" := rfl
    change (match parseManaSymbol? ("{" ++ "c" ++ "}") with
      | some (ManaSymbol.colored d, rest) => some (ManaType.colored d, rest)
      | some (ManaSymbol.colorless, rest) => some (ManaType.colorless, rest)
      | _ => none) = some (ManaType.colorless, "")
    rw [hs, parseManaSymbol?_single_token "{c}" "c}" "c" "C" (by decide) ['c', '}'] rfl rfl (by decide) (by decide) (by decide)]
    decide

/-- CR 106.1b: Generic, snow, `{X}`, hybrid, and Phyrexian symbols are NOT
concrete mana types and are rejected by `parseManaTypeSymbol?`. -/
theorem parseManaTypeSymbol?_rejects_generic_zero :
    parseManaTypeSymbol? "{0}" = none := by
  unfold parseManaTypeSymbol?
  rw [parseManaSymbol?_single_token "{0}" "0}" "0" "0" (by decide) ['0', '}'] rfl rfl (by decide) (by decide) (by decide)]
  have hsp : splitOnCharFuel "0" '/' 0 0 [] ("0".utf8ByteSize + 1) = ["0"] := by decide
  rw [hsp]
  cases ("0".all Char.isDigit && !"0".isEmpty) <;> cases ("0").toNat? <;> rfl

theorem parseManaTypeSymbol?_rejects_generic_one :
    parseManaTypeSymbol? "{1}" = none := by
  unfold parseManaTypeSymbol?
  rw [parseManaSymbol?_single_token "{1}" "1}" "1" "1" (by decide) ['1', '}'] rfl rfl (by decide) (by decide) (by decide)]
  have hsp : splitOnCharFuel "1" '/' 0 0 [] ("1".utf8ByteSize + 1) = ["1"] := by decide
  rw [hsp]
  cases ("1".all Char.isDigit && !"1".isEmpty) <;> cases ("1").toNat? <;> rfl

theorem parseManaTypeSymbol?_rejects_generic_two :
    parseManaTypeSymbol? "{2}" = none := by
  unfold parseManaTypeSymbol?
  rw [parseManaSymbol?_single_token "{2}" "2}" "2" "2" (by decide) ['2', '}'] rfl rfl (by decide) (by decide) (by decide)]
  have hsp : splitOnCharFuel "2" '/' 0 0 [] ("2".utf8ByteSize + 1) = ["2"] := by decide
  rw [hsp]
  cases ("2".all Char.isDigit && !"2".isEmpty) <;> cases ("2").toNat? <;> rfl

theorem parseManaTypeSymbol?_rejects_snow :
    parseManaTypeSymbol? "{S}" = none := by
  unfold parseManaTypeSymbol?
  rw [parseManaSymbol?_single_token "{S}" "S}" "S" "S" (by decide) ['S', '}'] rfl rfl (by decide) (by decide) (by decide)]
  decide

theorem parseManaTypeSymbol?_rejects_x :
    parseManaTypeSymbol? "{X}" = none := by
  unfold parseManaTypeSymbol?
  rw [parseManaSymbol?_single_token "{X}" "X}" "X" "X" (by decide) ['X', '}'] rfl rfl (by decide) (by decide) (by decide)]
  decide

theorem parseManaTypeSymbol?_rejects_hybrid (a b : Color) :
    parseManaTypeSymbol? s!"\{{a.letter}/{b.letter}}" = none := by
  unfold parseManaTypeSymbol?
  have h1 : parseManaSymbol? s!"\{{a.letter}/{b.letter}}" = some (.hybrid a b, "") := by
    let inner : String := a.letter ++ "/" ++ b.letter
    let s : String := "{" ++ inner ++ "}"
    let tail : String := inner ++ "}"
    have hs : s!"\{{a.letter}/{b.letter}}" = s := by cases a <;> cases b <;> rfl
    rw [hs]
    have hnoS : s.toList.all (fun c => !c.isWhitespace) = true := by cases a <;> cases b <;> decide
    have hlb : s.toList = '{' :: tail.toList := by cases a <;> cases b <;> decide
    have hdrop : s.toList.drop 1 = tail.toList := by cases a <;> cases b <;> decide
    have hsplit : splitOnCharFuel tail '}' 0 0 [] (tail.utf8ByteSize + 1) = [inner, ""] := by
      cases a <;> cases b <;> decide
    have hnoH : inner.toList.all (fun c => !c.isWhitespace) = true := by cases a <;> cases b <;> decide
    have hupper : inner.toList.map Char.toUpper = inner.toList := by cases a <;> cases b <;> decide
    rw [parseManaSymbol?_single_token s tail inner inner hnoS tail.toList hlb hdrop hsplit hnoH hupper]
    cases a <;> cases b <;> decide
  rw [h1]

theorem parseManaTypeSymbol?_rejects_phyrexian (c : Color) :
    parseManaTypeSymbol? s!"\{{c.letter}/P}" = none := by
  unfold parseManaTypeSymbol?
  have h1 : parseManaSymbol? s!"\{{c.letter}/P}" = some (.phyrexian c, "") := by
    let inner : String := c.letter ++ "/P"
    let s : String := "{" ++ inner ++ "}"
    let tail : String := inner ++ "}"
    have hs : s!"\{{c.letter}/P}" = s := by cases c <;> rfl
    rw [hs]
    have hnoS : s.toList.all (fun ch => !ch.isWhitespace) = true := by cases c <;> decide
    have hlb : s.toList = '{' :: tail.toList := by cases c <;> decide
    have hdrop : s.toList.drop 1 = tail.toList := by cases c <;> decide
    have hsplit : splitOnCharFuel tail '}' 0 0 [] (tail.utf8ByteSize + 1) = [inner, ""] := by
      cases c <;> decide
    have hnoH : inner.toList.all (fun ch => !ch.isWhitespace) = true := by cases c <;> decide
    have hupper : inner.toList.map Char.toUpper = inner.toList := by cases c <;> decide
    rw [parseManaSymbol?_single_token s tail inner inner hnoS tail.toList hlb hdrop hsplit hnoH hupper]
    cases c <;> decide
  rw [h1]

theorem parseManaTypeSymbol?_rejects_phyrexianColorless :
    parseManaTypeSymbol? "{C/P}" = none := by
  unfold parseManaTypeSymbol?
  rw [parseManaSymbol?_single_token "{C/P}" "C/P}" "C/P" "C/P" (by decide) ['C', '/', 'P', '}'] rfl rfl (by decide) (by decide) (by decide)]
  decide

theorem parseManaTypeSeq?_single (t : ManaType) :
    parseManaTypeSeq? s!"\{{t.letter}}" = some #[t] := by
  unfold parseManaTypeSeq?
  dsimp only
  have hno : (s!"\{{t.letter}}").toList.all (fun c => !c.isWhitespace) = true := by
    cases t with | colored c => cases c <;> decide | colorless => decide
  have hne : (s!"\{{t.letter}}").isEmpty = false := by
    cases t with | colored c => cases c <;> decide | colorless => decide
  have hst : (s!"\{{t.letter}}").startsWith "{" = true := by
    cases t with
    | colored c => cases c <;> exact str_startsWith_lbrace_mt _ _ rfl
    | colorless => exact str_startsWith_lbrace_mt _ _ rfl
  rw [trimAscii_copy_eq_self_mt _ hno, hne, hst]
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  unfold parseManaTypeSeq?.go
  simp only [hne, Bool.false_eq_true, ↓reduceIte, parseManaTypeSymbol?_roundtrip t]
  have hlt : ("" : String).length < (s!"\{{t.letter}}").length := by
    cases t with | colored c => cases c <;> decide | colorless => decide
  simp only [hlt, ↓reduceIte]
  unfold parseManaTypeSeq?.go
  simp

theorem parseManaTypeSeq?_anyColor :
    parseManaTypeSeq? "{W}{U}{B}{R}{G}" = some anyColorMana := by
  have hW : parseManaTypeSymbol? "{W}{U}{B}{R}{G}" = some (.colored .white, "{U}{B}{R}{G}") := by
    unfold parseManaTypeSymbol?
    rw [parseManaSymbol?_eval_mt "{W}{U}{B}{R}{G}" "W}{U}{B}{R}{G}" "W" "W" "{U}{B}{R}{G}"
      ["{U", "{B", "{R", "{G", ""]
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_startsWith_lbrace_mt _ _ rfl)
      (str_drop1_eq_mt _ _ rfl)
      ((splitOn_rbrace_eq_mt _).trans (by decide))
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_map_toUpper_eq_mt _ _ rfl)
      (trimAscii_copy_eq_self_mt _ (by decide))]
    decide
  have hU : parseManaTypeSymbol? "{U}{B}{R}{G}" = some (.colored .blue, "{B}{R}{G}") := by
    unfold parseManaTypeSymbol?
    rw [parseManaSymbol?_eval_mt "{U}{B}{R}{G}" "U}{B}{R}{G}" "U" "U" "{B}{R}{G}"
      ["{B", "{R", "{G", ""]
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_startsWith_lbrace_mt _ _ rfl)
      (str_drop1_eq_mt _ _ rfl)
      ((splitOn_rbrace_eq_mt _).trans (by decide))
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_map_toUpper_eq_mt _ _ rfl)
      (trimAscii_copy_eq_self_mt _ (by decide))]
    decide
  have hB : parseManaTypeSymbol? "{B}{R}{G}" = some (.colored .black, "{R}{G}") := by
    unfold parseManaTypeSymbol?
    rw [parseManaSymbol?_eval_mt "{B}{R}{G}" "B}{R}{G}" "B" "B" "{R}{G}"
      ["{R", "{G", ""]
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_startsWith_lbrace_mt _ _ rfl)
      (str_drop1_eq_mt _ _ rfl)
      ((splitOn_rbrace_eq_mt _).trans (by decide))
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_map_toUpper_eq_mt _ _ rfl)
      (trimAscii_copy_eq_self_mt _ (by decide))]
    decide
  have hR : parseManaTypeSymbol? "{R}{G}" = some (.colored .red, "{G}") := by
    unfold parseManaTypeSymbol?
    rw [parseManaSymbol?_eval_mt "{R}{G}" "R}{G}" "R" "R" "{G}"
      ["{G", ""]
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_startsWith_lbrace_mt _ _ rfl)
      (str_drop1_eq_mt _ _ rfl)
      ((splitOn_rbrace_eq_mt _).trans (by decide))
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_map_toUpper_eq_mt _ _ rfl)
      (trimAscii_copy_eq_self_mt _ (by decide))]
    decide
  have hG : parseManaTypeSymbol? "{G}" = some (.colored .green, "") :=
    parseManaTypeSymbol?_roundtrip (.colored .green)
  unfold parseManaTypeSeq?
  dsimp only
  rw [trimAscii_copy_eq_self_mt "{W}{U}{B}{R}{G}" (by decide),
    str_startsWith_lbrace_mt "{W}{U}{B}{R}{G}" _ rfl]
  simp only [show ("{W}{U}{B}{R}{G}").isEmpty = false from rfl, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  unfold parseManaTypeSeq?.go; simp only [show ("{W}{U}{B}{R}{G}").isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hW, show ("{U}{B}{R}{G}").length < ("{W}{U}{B}{R}{G}").length from by decide, ↓reduceIte]
  unfold parseManaTypeSeq?.go; simp only [show ("{U}{B}{R}{G}").isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hU, show ("{B}{R}{G}").length < ("{U}{B}{R}{G}").length from by decide, ↓reduceIte]
  unfold parseManaTypeSeq?.go; simp only [show ("{B}{R}{G}").isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hB, show ("{R}{G}").length < ("{B}{R}{G}").length from by decide, ↓reduceIte]
  unfold parseManaTypeSeq?.go; simp only [show ("{R}{G}").isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hR, show ("{G}").length < ("{R}{G}").length from by decide, ↓reduceIte]
  unfold parseManaTypeSeq?.go; simp only [show ("{G}").isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hG, show ("").length < ("{G}").length from by decide, ↓reduceIte]
  unfold parseManaTypeSeq?.go
  rfl

theorem parseManaTypeSeq?_allSix :
    parseManaTypeSeq? "{W}{U}{B}{R}{G}{C}" = some allManaTypes := by
  have hW : parseManaTypeSymbol? "{W}{U}{B}{R}{G}{C}" = some (.colored .white, "{U}{B}{R}{G}{C}") := by
    unfold parseManaTypeSymbol?
    rw [parseManaSymbol?_eval_mt "{W}{U}{B}{R}{G}{C}" "W}{U}{B}{R}{G}{C}" "W" "W" "{U}{B}{R}{G}{C}"
      ["{U", "{B", "{R", "{G", "{C", ""]
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_startsWith_lbrace_mt _ _ rfl)
      (str_drop1_eq_mt _ _ rfl)
      ((splitOn_rbrace_eq_mt _).trans (by decide))
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_map_toUpper_eq_mt _ _ rfl)
      (trimAscii_copy_eq_self_mt _ (by decide))]
    decide
  have hU : parseManaTypeSymbol? "{U}{B}{R}{G}{C}" = some (.colored .blue, "{B}{R}{G}{C}") := by
    unfold parseManaTypeSymbol?
    rw [parseManaSymbol?_eval_mt "{U}{B}{R}{G}{C}" "U}{B}{R}{G}{C}" "U" "U" "{B}{R}{G}{C}"
      ["{B", "{R", "{G", "{C", ""]
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_startsWith_lbrace_mt _ _ rfl)
      (str_drop1_eq_mt _ _ rfl)
      ((splitOn_rbrace_eq_mt _).trans (by decide))
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_map_toUpper_eq_mt _ _ rfl)
      (trimAscii_copy_eq_self_mt _ (by decide))]
    decide
  have hB : parseManaTypeSymbol? "{B}{R}{G}{C}" = some (.colored .black, "{R}{G}{C}") := by
    unfold parseManaTypeSymbol?
    rw [parseManaSymbol?_eval_mt "{B}{R}{G}{C}" "B}{R}{G}{C}" "B" "B" "{R}{G}{C}"
      ["{R", "{G", "{C", ""]
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_startsWith_lbrace_mt _ _ rfl)
      (str_drop1_eq_mt _ _ rfl)
      ((splitOn_rbrace_eq_mt _).trans (by decide))
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_map_toUpper_eq_mt _ _ rfl)
      (trimAscii_copy_eq_self_mt _ (by decide))]
    decide
  have hR : parseManaTypeSymbol? "{R}{G}{C}" = some (.colored .red, "{G}{C}") := by
    unfold parseManaTypeSymbol?
    rw [parseManaSymbol?_eval_mt "{R}{G}{C}" "R}{G}{C}" "R" "R" "{G}{C}"
      ["{G", "{C", ""]
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_startsWith_lbrace_mt _ _ rfl)
      (str_drop1_eq_mt _ _ rfl)
      ((splitOn_rbrace_eq_mt _).trans (by decide))
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_map_toUpper_eq_mt _ _ rfl)
      (trimAscii_copy_eq_self_mt _ (by decide))]
    decide
  have hG : parseManaTypeSymbol? "{G}{C}" = some (.colored .green, "{C}") := by
    unfold parseManaTypeSymbol?
    rw [parseManaSymbol?_eval_mt "{G}{C}" "G}{C}" "G" "G" "{C}"
      ["{C", ""]
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_startsWith_lbrace_mt _ _ rfl)
      (str_drop1_eq_mt _ _ rfl)
      ((splitOn_rbrace_eq_mt _).trans (by decide))
      (trimAscii_copy_eq_self_mt _ (by decide))
      (str_map_toUpper_eq_mt _ _ rfl)
      (trimAscii_copy_eq_self_mt _ (by decide))]
    decide
  have hC : parseManaTypeSymbol? "{C}" = some (.colorless, "") :=
    parseManaTypeSymbol?_roundtrip .colorless
  unfold parseManaTypeSeq?
  dsimp only
  rw [trimAscii_copy_eq_self_mt "{W}{U}{B}{R}{G}{C}" (by decide),
    str_startsWith_lbrace_mt "{W}{U}{B}{R}{G}{C}" _ rfl]
  simp only [show ("{W}{U}{B}{R}{G}{C}").isEmpty = false from rfl, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  unfold parseManaTypeSeq?.go; simp only [show ("{W}{U}{B}{R}{G}{C}").isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hW, show ("{U}{B}{R}{G}{C}").length < ("{W}{U}{B}{R}{G}{C}").length from by decide, ↓reduceIte]
  unfold parseManaTypeSeq?.go; simp only [show ("{U}{B}{R}{G}{C}").isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hU, show ("{B}{R}{G}{C}").length < ("{U}{B}{R}{G}{C}").length from by decide, ↓reduceIte]
  unfold parseManaTypeSeq?.go; simp only [show ("{B}{R}{G}{C}").isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hB, show ("{R}{G}{C}").length < ("{B}{R}{G}{C}").length from by decide, ↓reduceIte]
  unfold parseManaTypeSeq?.go; simp only [show ("{R}{G}{C}").isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hR, show ("{G}{C}").length < ("{R}{G}{C}").length from by decide, ↓reduceIte]
  unfold parseManaTypeSeq?.go; simp only [show ("{G}{C}").isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hG, show ("{C}").length < ("{G}{C}").length from by decide, ↓reduceIte]
  unfold parseManaTypeSeq?.go; simp only [show ("{C}").isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hC, show ("").length < ("{C}").length from by decide, ↓reduceIte]
  unfold parseManaTypeSeq?.go
  rfl

end Parser

namespace ManaOutput

theorem filterAmong_true (allowed : Array ManaType) :
    filterAmong allowed true = allowed := rfl

theorem filterAmong_false_mem_iff (allowed : Array ManaType) (t : ManaType) :
    t ∈ (filterAmong allowed false).toList ↔
      t ∈ allowed.toList ∧ ∃ c : Color, t = .colored c := by
  unfold filterAmong
  simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_filter, List.mem_filter]
  constructor
  · rintro ⟨hm, hcol⟩
    cases t with
    | colored c => exact ⟨hm, c, rfl⟩
    | colorless => cases hcol
  · rintro ⟨hm, c, rfl⟩
    exact ⟨hm, rfl⟩

theorem filterAmong_false_not_mem_colorless (allowed : Array ManaType) :
    ManaType.colorless ∉ (filterAmong allowed false).toList := by
  rw [filterAmong_false_mem_iff]
  rintro ⟨_, c, hc⟩
  cases hc

/-- CR 106.1b: `.colorAmong allowed true` ("any type") exposes all six types
of mana (`allManaTypes`). -/
theorem types_colorAmong_true_eq_six (allowed : Array ManaType) :
    (ManaOutput.colorAmong allowed true).types = allManaTypes := rfl

theorem types_colorAmong_true_size (allowed : Array ManaType) :
    (ManaOutput.colorAmong allowed true).types.size = 6 := rfl

/-- CR 106.1a: `.colorAmong allowed false` ("any color") exposes only the five
colors of mana (`anyColorMana`). -/
theorem types_colorAmong_false_eq_five (allowed : Array ManaType) :
    (ManaOutput.colorAmong allowed false).types = anyColorMana := rfl

theorem types_colorAmong_false_size (allowed : Array ManaType) :
    (ManaOutput.colorAmong allowed false).types.size = 5 := rfl

/-- CR 106.1b: Naming any of the six mana types present in `allowed` on
`.colorAmong allowed true` produces `#[t]`. -/
theorem withType_colorAmong_true_mem (allowed : Array ManaType) (t : ManaType)
    (hmem : allowed.contains t = true) :
    (ManaOutput.colorAmong allowed true).withType t = some #[t] := by
  unfold ManaOutput.withType
  cases t with
  | colored c => simp only [hmem, ↓reduceIte]
  | colorless => simp only [↓reduceIte, hmem]

/-- CR 106.1b vs 106.1a: `.colorAmong allowed true` produces `#[.colorless]`
when `.colorless ∈ allowed` (contrasting with `withType_colorAmong_colorless_none`
when `includeColorless = false`). -/
theorem withType_colorAmong_true_colorless_mem (allowed : Array ManaType)
    (hmem : allowed.contains .colorless = true) :
    (ManaOutput.colorAmong allowed true).withType .colorless = some #[.colorless] :=
  withType_colorAmong_true_mem allowed .colorless hmem

/-- CR 106.1b: `.colorAmong allManaTypes true` allows producing a single unit of
any of the six types of mana. -/
theorem allows_colorAmong_true_all_six (t : ManaType) :
    (ManaOutput.colorAmong allManaTypes true).allows #[t] = true := by
  unfold ManaOutput.allows
  simp [filterAmong_true]
  exact Array.mem_toList_iff.mp (mem_allManaTypes t)

/-- CR 106.1a: `.colorAmong allowed false` ("any color") never allows producing
`#[.colorless]`, even when `.colorless ∈ allowed`. -/
theorem allows_colorAmong_false_rejects_colorless (allowed : Array ManaType) :
    (ManaOutput.colorAmong allowed false).allows #[.colorless] = false := by
  unfold ManaOutput.allows
  simp
  intro h
  exact filterAmong_false_not_mem_colorless allowed (Array.mem_toList_iff.mpr h)

/-- CR 107.4 / 612.2: Layer-3 text-changing effects never alter `ManaOutput`
mana symbols. -/
theorem applyTextChanges_eq_self (tcs : Array TextChange) (out : ManaOutput) :
    HasTextChange.applyTextChanges tcs out = out := rfl

end ManaOutput

namespace ManaSpec

theorem toConstantOutput?_fixedOne (t : ManaType) :
    (ManaSpec.fixedOne t).toConstantOutput? = some (.fixed #[t]) := rfl

theorem toConstantOutput?_oneOf_anyColor (n : Nat) :
    (ManaSpec.oneOf .anyColor (.const (Int.ofNat n))).toConstantOutput? =
      some (.oneOf anyColorMana n) := by
  simp [ManaSpec.toConstantOutput?, ValueExpr.evalConst?]

theorem toConstantOutput?_colorAmong_explicit (ts : Array ManaType) (incC : Bool) :
    (ManaSpec.colorAmong (.explicit ts) incC).toConstantOutput? =
      some (.colorAmong ts incC) := rfl

end ManaSpec

namespace EvalExpr

private theorem evalValueWith_const (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (k : Int) :
    evalValueWith ops g env (.const k) = k := rfl

theorem evalManaSpecWith_fixedOne (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (lcp : Game → Array GameObject → Array ManaType) (t : ManaType) :
    evalManaSpecWith ops g env lcp (.fixedOne t) = .fixed #[t] := by
  unfold evalManaSpecWith ManaSpec.fixedOne
  dsimp only
  rw [← Array.foldl_toList]
  simp [evalValueWith_const]

theorem evalManaSpecWith_oneOf_anyColor (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (lcp : Game → Array GameObject → Array ManaType) (n : Nat) :
    evalManaSpecWith ops g env lcp (.oneOf .anyColor (.const (Int.ofNat n))) =
      .oneOf anyColorMana n := by
  unfold evalManaSpecWith evalManaPaletteWith
  dsimp only
  rw [evalValueWith_const]
  rfl

theorem evalManaSpecWith_colorAmong_anyColor_false (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv)
    (lcp : Game → Array GameObject → Array ManaType) :
    evalManaSpecWith ops g env lcp (.colorAmong .anyColor false) =
      .colorAmong anyColorMana false := by
  simp [evalManaSpecWith, evalManaPaletteWith]

theorem evalManaSpecWith_colorAmong_allSix_true (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv)
    (lcp : Game → Array GameObject → Array ManaType) :
    evalManaSpecWith ops g env lcp (.colorAmong (.explicit allManaTypes) true) =
      .colorAmong allManaTypes true := by
  simp [evalManaSpecWith, evalManaPaletteWith]

end EvalExpr

/-! ## Section 3: Six-Type `ManaPool` Partition, `ManaVec` & Spending Semantics -/

private theorem list_foldl_countWhere (xs : List ManaUnit) (pred : ManaUnit → Bool) (init : Nat) :
    xs.foldl (fun acc u => if pred u then acc + 1 else acc) init =
      init + xs.countP pred := by
  induction xs generalizing init with
  | nil => simp
  | cons u rest ih =>
    simp only [List.foldl_cons, List.countP_cons, ih]
    cases pred u <;> simp <;> omega

private theorem list_length_eq_sum_six_manaTypes (xs : List ManaUnit) :
    xs.length =
      xs.countP (·.mana == .colored .white) +
      xs.countP (·.mana == .colored .blue) +
      xs.countP (·.mana == .colored .black) +
      xs.countP (·.mana == .colored .red) +
      xs.countP (·.mana == .colored .green) +
      xs.countP (·.mana == .colorless) := by
  induction xs with
  | nil => simp
  | cons u rest ih =>
    simp only [List.length_cons, List.countP_cons]
    cases u.mana with
    | colored c =>
      cases c <;> simp <;> omega
    | colorless =>
      simp
      omega

namespace ManaPool

theorem countWhere_eq_countP (p : ManaPool) (pred : ManaUnit → Bool) :
    p.countWhere pred = p.units.toList.countP pred := by
  unfold countWhere
  rw [← Array.foldl_toList, list_foldl_countWhere]
  omega

theorem countWhere_empty (pred : ManaUnit → Bool) :
    ManaPool.empty.countWhere pred = 0 := rfl

theorem countWhere_addUnit (p : ManaPool) (u : ManaUnit) (pred : ManaUnit → Bool) :
    (p.addUnit u).countWhere pred = p.countWhere pred + if pred u then 1 else 0 := by
  simp only [countWhere_eq_countP, addUnit, Array.toList_push, List.countP_append,
    List.countP_singleton]

theorem get_empty (t : ManaType) : ManaPool.empty.get t = 0 := rfl

theorem get_addUnit (p : ManaPool) (u : ManaUnit) (t : ManaType) :
    (p.addUnit u).get t = p.get t + if u.mana == t then 1 else 0 :=
  countWhere_addUnit p u (·.mana == t)

theorem get_addUnits (p : ManaPool) (units : Array ManaUnit) (t : ManaType) :
    (p.addUnits units).get t = p.get t + units.toList.countP (·.mana == t) := by
  unfold addUnits
  rw [← Array.foldl_toList]
  induction units.toList generalizing p with
  | nil => simp
  | cons u rest ih =>
    simp only [List.foldl_cons, List.countP_cons, ih, get_addUnit]
    cases (u.mana == t) <;> simp <;> omega

theorem get_add_same (p : ManaPool) (t : ManaType) (n : Nat)
    (restriction : Option ManaSpendRestriction := none)
    (source : Option ObjectId := none) (fromTreasure : Bool := false)
    (riders : Array SpellRiderSpec := #[]) (fromArtifact : Bool := false)
    (fromSnow : Bool := false) (fromLegendary : Bool := false) :
    (p.add t n restriction source fromTreasure riders fromArtifact fromSnow fromLegendary).get t =
      p.get t + n := by
  unfold add
  rw [get_addUnits, Array.toList_replicate, List.countP_replicate]
  simp

theorem get_add_ne (p : ManaPool) {t t' : ManaType} (hne : t ≠ t') (n : Nat)
    (restriction : Option ManaSpendRestriction := none)
    (source : Option ObjectId := none) (fromTreasure : Bool := false)
    (riders : Array SpellRiderSpec := #[]) (fromArtifact : Bool := false)
    (fromSnow : Bool := false) (fromLegendary : Bool := false) :
    (p.add t n restriction source fromTreasure riders fromArtifact fromSnow fromLegendary).get t' =
      p.get t' := by
  unfold add
  rw [get_addUnits, Array.toList_replicate, List.countP_replicate]
  simp [beq_false_of_ne hne]

/-- CR 106.1b: Every mana pool partitions cleanly across the six types of mana —
white, blue, black, red, green, and colorless — with no seventh type. -/
theorem total_eq_sum_six_types (p : ManaPool) :
    p.total = p.white + p.blue + p.black + p.red + p.green + p.colorless := by
  unfold total white blue black red green colorless get
  simp only [countWhere_eq_countP, ← Array.length_toList]
  exact list_length_eq_sum_six_manaTypes p.units.toList

private theorem manaVecAddAt_total (v : Game.ManaVec) (hv : v.Valid)
    (i : Nat) (hi : i < 6) (delta : Nat) :
    Game.manaVecTotal (Game.manaVecAddAt v hv i hi delta)
      (Game.manaVecAddAt_valid v hv i hi delta) =
      Game.manaVecTotal v hv + delta := by
  rcases v with ⟨vl⟩
  rcases vl with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp [Game.ManaVec.Valid] at hv
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    simp [Game.manaVecTotal, Game.manaVecAddAt]
    omega
  | _ + 6, h => omega

private theorem addSpendableUnitsToVec_total (us : Array ManaUnit) (spend : ManaSpend)
    (idx : Nat) (v : Game.ManaVec) (hv : v.Valid) :
    Game.manaVecTotal (Game.addSpendableUnitsToVec us spend idx v hv)
      (Game.addSpendableUnitsToVec_valid us spend idx v hv) =
      Game.manaVecTotal v hv +
        (us.toList.drop idx).countP (fun u => (u.spendPriorityTier spend).isSome) := by
  unfold Game.addSpendableUnitsToVec
  split
  · rename_i hlt
    have hdrop : us.toList.drop idx = us[idx]'hlt :: us.toList.drop (idx + 1) := by
      rw [← List.getElem_cons_drop (i := idx) (by simpa using hlt)]
      rfl
    rw [hdrop, List.countP_cons]
    dsimp only
    split
    · have hih := addSpendableUnitsToVec_total us spend (idx + 1)
        (Game.manaVecAddAt v hv (Game.manaTypeIdx (us[idx]'hlt).mana) (Game.manaTypeIdx_lt_six _) 1)
        (Game.manaVecAddAt_valid v hv (Game.manaTypeIdx (us[idx]'hlt).mana) (Game.manaTypeIdx_lt_six _) 1)
      rw [hih, manaVecAddAt_total]
      omega
    · have hih := addSpendableUnitsToVec_total us spend (idx + 1) v hv
      rw [hih]
      omega
  · rename_i hge
    have hdrop : us.toList.drop idx = [] := List.drop_eq_nil_of_le (by
      simp only [Array.length_toList]; omega)
    simp [hdrop]
termination_by us.size - idx

/-- CR 106.1b: The six-slot `[W, U, B, R, G, C]` solver vector `spendableVec`
accounts for every spendable unit in `p`. -/
theorem spendableVec_total_eq_countSpendable (p : ManaPool) (spend : ManaSpend) :
    Game.manaVecTotal (p.spendableVec spend) (p.spendableVec_valid spend) =
      p.countWhere (fun u => (u.spendPriorityTier spend).isSome) := by
  unfold spendableVec
  rw [addSpendableUnitsToVec_total, countWhere_eq_countP]
  simp [Game.manaVecTotal, Game.manaVecZero]

/-! #### Single-Unit & Universal Six-Type Cost Payment Semantics -/

private theorem empty_add_one_eq (t : ManaType) :
    ManaPool.empty.add t 1 = { units := #[{ mana := t }] } := by
  simp [ManaPool.add, ManaPool.addUnits, ManaPool.addUnit, ManaPool.empty]

private theorem eraseFirst?_empty {α : Type} (pred : α → Bool) :
    eraseFirst? (#[] : Array α) pred = none := by
  unfold eraseFirst?
  have h : (#[] : Array α).findIdx? pred = none :=
    Array.findIdx?_eq_none_iff.mpr (fun _ hx => by simp at hx)
  split
  · rename_i hsome; rw [h] at hsome; cases hsome
  · rfl

private theorem eraseFirst?_singleton {α : Type} (u : α) (pred : α → Bool) :
    eraseFirst? #[u] pred = if pred u then some (#[], u) else none := by
  unfold eraseFirst?
  cases hp : pred u with
  | false =>
    have h : (#[u] : Array α).findIdx? pred = none :=
      Array.findIdx?_eq_none_iff.mpr (fun x hx => by
        simp at hx; subst hx; simp [hp])
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hsome; rw [h] at hsome; cases hsome
    · rfl
  | true =>
    have h : (#[u] : Array α).findIdx? pred = some 0 :=
      Array.findIdx?_eq_some_iff_getElem.mpr ⟨by simp, by simp [hp], fun j hj => by omega⟩
    simp only [↓reduceIte]
    split
    · rename_i i hsome
      rw [h] at hsome
      cases hsome
      simp
    · rename_i hnone
      rw [h] at hnone
      cases hnone

private theorem eraseFirst?_pair {α : Type} (u1 u2 : α) (pred : α → Bool) :
    eraseFirst? #[u1, u2] pred =
      if pred u1 then some (#[u2], u1)
      else if pred u2 then some (#[u1], u2)
      else none := by
  unfold eraseFirst?
  cases hp1 : pred u1 with
  | true =>
    have h : (#[u1, u2] : Array α).findIdx? pred = some 0 :=
      Array.findIdx?_eq_some_iff_getElem.mpr ⟨by simp, by simp [hp1], fun j hj => by omega⟩
    simp only [↓reduceIte]
    split
    · rename_i i hsome; rw [h] at hsome; cases hsome; simp
    · rename_i hnone; rw [h] at hnone; cases hnone
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hp2 : pred u2 with
    | true =>
      have h : (#[u1, u2] : Array α).findIdx? pred = some 1 :=
        Array.findIdx?_eq_some_iff_getElem.mpr ⟨by simp, by simp [hp2], fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0
          simp [hp1]⟩
      simp only [↓reduceIte]
      split
      · rename_i i hsome; rw [h] at hsome; cases hsome; simp
      · rename_i hnone; rw [h] at hnone; cases hnone
    | false =>
      have h : (#[u1, u2] : Array α).findIdx? pred = none :=
        Array.findIdx?_eq_none_iff.mpr (fun x hx => by
          simp at hx
          rcases hx with rfl | rfl <;> simp [hp1, hp2])
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hsome; rw [h] at hsome; cases hsome
      · rfl

private theorem spendOneUnit?_empty (t : ManaType) (spend : ManaSpend) :
    ManaPool.empty.spendOneUnit? t spend = none := by
  unfold spendOneUnit?
  cases hallow : spend.allowsManaType t <;> simp [ManaPool.empty, eraseFirst?_empty]

private theorem spendAnyUnit?_empty (spend : ManaSpend) :
    ManaPool.empty.spendAnyUnit? spend = none := by
  unfold spendAnyUnit?
  simp [ManaPool.empty, eraseFirst?_empty]

private theorem spendOneOfColors?_empty (cs : ColorSet) (spend : ManaSpend) :
    ManaPool.empty.spendOneOfColors? cs spend = none := by
  unfold spendOneOfColors?
  simp [ManaPool.empty, eraseFirst?_empty]

private theorem spendOneUnit?_singleton (u : ManaUnit) (t : ManaType) (spend : ManaSpend)
    (hallow : spend.allowsManaType t = true)
    (hnone : u.restriction = none) (hriders : u.riders = #[]) (htreas : u.fromTreasure = false) :
    ({ units := #[u] } : ManaPool).spendOneUnit? t spend =
      if u.mana == t then some (ManaPool.empty, u) else none := by
  unfold spendOneUnit?
  simp only [hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eraseFirst?_singleton]
  cases h : (u.mana == t) with
  | false =>
    simp
  | true =>
    simp [hnone, hriders, htreas, ManaPool.empty]

private theorem spendAnyUnit?_singleton (u : ManaUnit) (spend : ManaSpend)
    (hallow : spend.allowsManaType u.mana = true)
    (hnone : u.restriction = none) (hriders : u.riders = #[]) (htreas : u.fromTreasure = false) :
    ({ units := #[u] } : ManaPool).spendAnyUnit? spend = some (ManaPool.empty, u) := by
  unfold spendAnyUnit?
  cases hm : u.mana with
  | colored c =>
    rw [hm] at hallow
    cases c <;>
      simp [hm, hnone, hriders, htreas, hallow, eraseFirst?_singleton, ManaPool.empty]
  | colorless =>
    rw [hm] at hallow
    simp [hm, hnone, hriders, htreas, hallow, eraseFirst?_singleton, ManaPool.empty]

private theorem spendOneWhereUnit?_singleton (u : ManaUnit) (extra : ManaUnit → Bool)
    (spend : ManaSpend) (hallow : spend.allowsManaType u.mana = true)
    (hnone : u.restriction = none) (hriders : u.riders = #[]) (htreas : u.fromTreasure = false) :
    ({ units := #[u] } : ManaPool).spendOneWhereUnit? extra spend =
      if extra u then some (ManaPool.empty, u) else none := by
  unfold spendOneWhereUnit?
  cases hex : extra u with
  | false =>
    cases hm : u.mana with
    | colored c => cases c <;> simp [hm, hex, eraseFirst?_singleton]
    | colorless => simp [hm, hex, eraseFirst?_singleton]
  | true =>
    cases hm : u.mana with
    | colored c =>
      rw [hm] at hallow
      cases c <;>
        simp [hm, hex, hnone, hriders, htreas, hallow, eraseFirst?_singleton, ManaPool.empty]
    | colorless =>
      rw [hm] at hallow
      simp [hm, hex, hnone, hriders, htreas, hallow, eraseFirst?_singleton, ManaPool.empty]

private theorem spendOneUnit?_pair_second (t1 t2 : ManaType) (hne : t1 ≠ t2) :
    ({ units := #[{ mana := t1 }, { mana := t2 }] } : ManaPool).spendOneUnit? t2 {} =
      some ({ units := #[{ mana := t1 }] }, { mana := t2 }) := by
  unfold spendOneUnit?
  have hallow : ({} : ManaSpend).allowsManaType t2 = true := by
    cases t2 with | colored c => cases c <;> rfl | colorless => rfl
  have hneq : (t1 == t2) = false := beq_false_of_ne hne
  simp [hallow, eraseFirst?_pair, hneq]

private theorem payUnits?_ofColor_singleton (t : ManaType) (c : Color) :
    (ManaPool.empty.add t 1).payUnits? (ManaCost.ofColor c) =
      if t == .colored c then some (ManaPool.empty, #[{ mana := t }]) else none := by
  rw [empty_add_one_eq]
  unfold payUnits?
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsl : snowAndLegendaryCounts (ManaCost.ofColor c).symbols = (0, 0) := by cases c <;> rfl
  have hflex : groupFlexibleSymbols (ManaCost.ofColor c) = (#[], #[], 0) := by cases c <;> rfl
  rw [hsl]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold payUnitsNormalNoSL?
  have hfix : payFixedPass (ManaCost.ofColor c).symbols 0 {} { units := #[{ mana := t }] } #[] =
      if t == .colored c then some (ManaPool.empty, #[{ mana := t }]) else none := by
    unfold payFixedPass
    simp only [ManaCost.ofColor, Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte,
      Array.getElem_singleton]
    rw [spendOneUnit?_singleton { mana := t } (.colored c) {} (by cases c <;> rfl) rfl rfl rfl]
    cases h : (t == .colored c) with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold payFixedPass
      simp
  rw [hfix]
  cases h : (t == .colored c) with
  | false => rfl
  | true => simp [hflex, payGenericPass]

/-- CR 106.1 / 106.1a: A single unrestricted unit of mana pays a colored symbol
`{c}` under normal spending iff its type is `.colored c`. -/
theorem canPay_ofColor_single_iff (t : ManaType) (c : Color) :
    (ManaPool.empty.add t 1).canPay (ManaCost.ofColor c) = true ↔ t = .colored c := by
  unfold canPay pay?
  rw [payUnits?_ofColor_singleton]
  cases h : (t == .colored c) with
  | true => simp [eq_of_beq h]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.isSome_none, false_iff]
    intro heq; subst heq; simp at h

theorem payUnits?_ofColor_single_same (c : Color) :
    (ManaPool.empty.add (.colored c) 1).payUnits? (ManaCost.ofColor c) =
      some (ManaPool.empty, #[{ mana := .colored c }]) := by
  rw [payUnits?_ofColor_singleton]
  simp

theorem payUnits?_ofColor_single_colorless_none (c : Color) :
    (ManaPool.empty.add .colorless 1).payUnits? (ManaCost.ofColor c) = none := by
  rw [payUnits?_ofColor_singleton]
  have hne : (ManaType.colorless == .colored c) = false := by cases c <;> rfl
  simp [hne]

private theorem payUnits?_colorless_singleton (t : ManaType) :
    (ManaPool.empty.add t 1).payUnits? { symbols := #[.colorless] } =
      if t == .colorless then some (ManaPool.empty, #[{ mana := t }]) else none := by
  rw [empty_add_one_eq]
  unfold payUnits?
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsl : snowAndLegendaryCounts #[ManaSymbol.colorless] = (0, 0) := rfl
  have hflex : groupFlexibleSymbols { symbols := #[.colorless] } = (#[], #[], 0) := rfl
  rw [hsl]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold payUnitsNormalNoSL?
  have hfix : payFixedPass #[ManaSymbol.colorless] 0 {} { units := #[{ mana := t }] } #[] =
      if t == .colorless then some (ManaPool.empty, #[{ mana := t }]) else none := by
    unfold payFixedPass
    simp only [Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton]
    rw [spendOneUnit?_singleton { mana := t } .colorless {} rfl rfl rfl rfl]
    cases h : (t == .colorless) with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold payFixedPass
      simp
  rw [hfix]
  cases h : (t == .colorless) with
  | false => rfl
  | true => simp [hflex, payGenericPass]

/-- CR 106.1 / 106.1b: A single unrestricted unit of mana pays `{C}` under
normal spending iff its type is `.colorless`. -/
theorem canPay_colorless_single_iff (t : ManaType) :
    (ManaPool.empty.add t 1).canPay { symbols := #[.colorless] } = true ↔ t = .colorless := by
  unfold canPay pay?
  rw [payUnits?_colorless_singleton]
  cases h : (t == .colorless) with
  | true => simp [eq_of_beq h]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.isSome_none, false_iff]
    intro heq; subst heq; simp at h

theorem payUnits?_colorless_single_same :
    (ManaPool.empty.add .colorless 1).payUnits? { symbols := #[.colorless] } =
      some (ManaPool.empty, #[{ mana := .colorless }]) := by
  rw [payUnits?_colorless_singleton]
  rfl

theorem payUnits?_colorless_single_colored_none (c : Color) :
    (ManaPool.empty.add (.colored c) 1).payUnits? { symbols := #[.colorless] } = none := by
  rw [payUnits?_colorless_singleton]
  have hne : (ManaType.colored c == .colorless) = false := by cases c <;> rfl
  simp [hne]

/-- CR 106.1 / 106.1b / 107.4b: Any of the six types of mana can pay `{1}`
generic mana. -/
theorem payUnits?_generic_one_all_six (t : ManaType) :
    (ManaPool.empty.add t 1).payUnits? (ManaCost.ofGeneric 1) =
      some (ManaPool.empty, #[{ mana := t }]) := by
  rw [empty_add_one_eq]
  have hcost : ManaCost.ofGeneric 1 = { symbols := #[.generic 1] } := rfl
  rw [hcost]
  unfold payUnits?
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsl : snowAndLegendaryCounts #[ManaSymbol.generic 1] = (0, 0) := rfl
  have hflex : groupFlexibleSymbols { symbols := #[.generic 1] } = (#[], #[], 1) := rfl
  rw [hsl]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold payUnitsNormalNoSL?
  have hfix : payFixedPass #[ManaSymbol.generic 1] 0 {} { units := #[{ mana := t }] } #[] =
      some ({ units := #[{ mana := t }] }, #[]) := by
    unfold payFixedPass
    simp only [Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton]
    unfold payFixedPass; simp
  rw [hfix]
  simp only [hflex, Array.isEmpty_empty, Bool.and_self, ↓reduceIte, bind, Option.bind, payGenericPass]
  have hallow : ({ forGeneric := true } : ManaSpend).allowsManaType t = true := by
    cases t with | colored c => cases c <;> rfl | colorless => rfl
  rw [spendAnyUnit?_singleton { mana := t } { forGeneric := true } hallow rfl rfl rfl]
  rfl

theorem canPay_generic_one_all_six (t : ManaType) :
    (ManaPool.empty.add t 1).canPay (ManaCost.ofGeneric 1) = true := by
  unfold canPay pay?
  rw [payUnits?_generic_one_all_six]
  rfl

theorem payUnits?_empty_ofColor_none (c : Color) :
    ManaPool.empty.payUnits? (ManaCost.ofColor c) = none := by
  unfold payUnits?
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsl : snowAndLegendaryCounts (ManaCost.ofColor c).symbols = (0, 0) := by cases c <;> rfl
  rw [hsl]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold payUnitsNormalNoSL? payFixedPass
  simp [ManaCost.ofColor, spendOneUnit?_empty]

theorem payUnits?_empty_colorless_none :
    ManaPool.empty.payUnits? { symbols := #[.colorless] } = none := by
  unfold payUnits?
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsl : snowAndLegendaryCounts #[ManaSymbol.colorless] = (0, 0) := rfl
  rw [hsl]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold payUnitsNormalNoSL? payFixedPass
  simp [spendOneUnit?_empty]

theorem payUnits?_empty_generic_succ_none (n : Nat) :
    ManaPool.empty.payUnits? (ManaCost.ofGeneric (n + 1)) = none := by
  have hne : (n + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero n)
  unfold ManaCost.ofGeneric
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  unfold payUnits?
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsl : snowAndLegendaryCounts #[ManaSymbol.generic (n + 1)] = (0, 0) := rfl
  have hflex : groupFlexibleSymbols { symbols := #[.generic (n + 1)] } = (#[], #[], n + 1) := by
    simp [groupFlexibleSymbols]
  rw [hsl]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold payUnitsNormalNoSL?
  have hfix : payFixedPass #[ManaSymbol.generic (n + 1)] 0 {} ManaPool.empty #[] =
      some (ManaPool.empty, #[]) := by
    unfold payFixedPass
    simp only [Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton]
    unfold payFixedPass; simp
  rw [hfix]
  simp [hflex, payGenericPass, spendAnyUnit?_empty]

/-- CR 106.1 / 106.1a: An empty mana pool cannot pay a colored symbol `{c}`
under any `ManaSpend` mode (normal, wild, `spendAsAnyColor`, or `spendAsAnyType`). -/
theorem payUnits?_empty_ofColor_any_spend_none (c : Color) (spend : ManaSpend) :
    ManaPool.empty.payUnits? (ManaCost.ofColor c) spend = none := by
  unfold payUnits?
  by_cases h1 : spend.spendAsAnyType = true
  · simp only [h1, ↓reduceIte, payUnitsWithAnyType?]
    have hsl : paySnowAndLegendaryPass (ManaCost.ofColor c).symbols spend ManaPool.empty #[] =
        some (ManaPool.empty, #[]) := by
      unfold paySnowAndLegendaryPass
      have hc : snowAndLegendaryCounts (ManaCost.ofColor c).symbols = (0, 0) := by cases c <;> rfl
      rw [hc]; rfl
    have hng : anyTypeNonGenericCount (ManaCost.ofColor c) = 1 := by cases c <;> rfl
    rw [hsl, hng]
    simp [bind, Option.bind, payAnyNonGenericPass, spendAnyUnit?_empty]
  · have h1f : spend.spendAsAnyType = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : spend.spendAsAnyColor = true
    · simp only [h2, ↓reduceIte, payUnitsWithAnyColor?]
      have hsl : snowAndLegendaryCounts (ManaCost.ofColor c).symbols = (0, 0) := by cases c <;> rfl
      rw [hsl]
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, payUnitsWithAnyColorNoSL?]
      have hc : payColorlessPass (ManaCost.ofColor c).symbols 0 spend ManaPool.empty #[] =
          some (ManaPool.empty, #[]) := by
        unfold payColorlessPass
        simp only [ManaCost.ofColor, Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte,
          Array.getElem_singleton]
        unfold payColorlessPass; simp
      have hng : anyColorNonGenericNonColorlessCount (ManaCost.ofColor c) = 1 := by cases c <;> rfl
      rw [hc, hng]
      simp [bind, Option.bind, payAnyNonGenericPass, spendAnyUnit?_empty]
    · have h2f : spend.spendAsAnyColor = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      have hsl : snowAndLegendaryCounts (ManaCost.ofColor c).symbols = (0, 0) := by cases c <;> rfl
      by_cases h3 : (!spend.spendColorAsAny.isColorless) = true
      · simp only [h3, ↓reduceIte, payUnitsWithWild?]
        rw [hsl]
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, payUnitsWithWildNoSL?]
        have hw : payWildFixedPass (ManaCost.ofColor c).symbols 0 spend.spendColorAsAny spend
            ManaPool.empty #[] 0 = some (ManaPool.empty, #[], 1) := by
          unfold payWildFixedPass
          simp only [ManaCost.ofColor, Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte,
            Array.getElem_singleton, spendOneUnit?_empty]
          unfold payWildFixedPass; simp
        rw [hw]
        simp [bind, Option.bind, payWildPass, spendOneOfColors?_empty]
      · have h3f : (!spend.spendColorAsAny.isColorless) = false := Bool.eq_false_iff.mpr h3
        simp only [h3f, Bool.false_eq_true, ↓reduceIte]
        rw [hsl]
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, payUnitsNormalNoSL?]
        unfold payFixedPass
        simp [ManaCost.ofColor, spendOneUnit?_empty]

/-- CR 106.1 / 106.1b: An empty mana pool cannot pay `{C}` under any
`ManaSpend` mode (normal, wild, `spendAsAnyColor`, or `spendAsAnyType`). -/
theorem payUnits?_empty_colorless_any_spend_none (spend : ManaSpend) :
    ManaPool.empty.payUnits? { symbols := #[.colorless] } spend = none := by
  unfold payUnits?
  by_cases h1 : spend.spendAsAnyType = true
  · simp only [h1, ↓reduceIte, payUnitsWithAnyType?]
    have hsl : paySnowAndLegendaryPass #[ManaSymbol.colorless] spend ManaPool.empty #[] =
        some (ManaPool.empty, #[]) := by
      unfold paySnowAndLegendaryPass
      have hc : snowAndLegendaryCounts #[ManaSymbol.colorless] = (0, 0) := rfl
      rw [hc]; rfl
    have hng : anyTypeNonGenericCount { symbols := #[.colorless] } = 1 := rfl
    rw [hsl, hng]
    simp [bind, Option.bind, payAnyNonGenericPass, spendAnyUnit?_empty]
  · have h1f : spend.spendAsAnyType = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : spend.spendAsAnyColor = true
    · simp only [h2, ↓reduceIte, payUnitsWithAnyColor?]
      have hsl : snowAndLegendaryCounts #[ManaSymbol.colorless] = (0, 0) := rfl
      rw [hsl]
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, payUnitsWithAnyColorNoSL?]
      unfold payColorlessPass
      simp [spendOneUnit?_empty]
    · have h2f : spend.spendAsAnyColor = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      have hsl : snowAndLegendaryCounts #[ManaSymbol.colorless] = (0, 0) := rfl
      by_cases h3 : (!spend.spendColorAsAny.isColorless) = true
      · simp only [h3, ↓reduceIte, payUnitsWithWild?]
        rw [hsl]
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, payUnitsWithWildNoSL?]
        unfold payWildFixedPass
        simp [spendOneUnit?_empty]
      · have h3f : (!spend.spendColorAsAny.isColorless) = false := Bool.eq_false_iff.mpr h3
        simp only [h3f, Bool.false_eq_true, ↓reduceIte]
        rw [hsl]
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, payUnitsNormalNoSL?]
        unfold payFixedPass
        simp [spendOneUnit?_empty]

/-- CR 106.1 / 106.1a (arbitrary `ManaPool`): Paying `{c}` under normal
spending spends exactly one unit of color `c` and conserves pool total. -/
theorem payUnits?_ofColor_requires_color (p : ManaPool) (c : Color)
    (p' : ManaPool) (units : Array ManaUnit)
    (h : p.payUnits? (ManaCost.ofColor c) = some (p', units)) :
    p'.total + 1 = p.total ∧ ∃ u : ManaUnit, units = #[u] ∧ u.mana = .colored c := by
  have hcons := payUnits?_conservation p (ManaCost.ofColor c) {} p' units h
  unfold payUnits? at h
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hsl : snowAndLegendaryCounts (ManaCost.ofColor c).symbols = (0, 0) := by
    cases c <;> rfl
  rw [hsl] at h
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
  unfold payUnitsNormalNoSL? at h
  have hflex : groupFlexibleSymbols (ManaCost.ofColor c) = (#[], #[], 0) := by
    cases c <;> rfl
  have hstep :
      payFixedPass (ManaCost.ofColor c).symbols 0 {} p #[] =
        match p.spendOneUnit? (.colored c) {} with
        | some (p1, u) => some (p1, #[u])
        | none => none := by
    unfold payFixedPass
    simp only [ManaCost.ofColor, Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte,
      Array.getElem_singleton]
    cases hsp : p.spendOneUnit? (.colored c) {} with
    | none => rfl
    | some pu =>
      rcases pu with ⟨p1, u⟩
      simp only []
      unfold payFixedPass
      simp
  rw [hstep] at h
  cases hsp : p.spendOneUnit? (.colored c) {} with
  | none => rw [hsp] at h; cases h
  | some pu =>
    rcases pu with ⟨p1, u⟩
    rw [hsp] at h
    have hsound := spendOneUnit?_sound p (.colored c) {} p1 u hsp
    simp only [hflex, Array.isEmpty_empty, Bool.and_self, ↓reduceIte, bind, Option.bind,
      payGenericPass, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simpa using hcons.1, u, rfl, hsound.1⟩

/-- CR 106.1 / 106.1b (arbitrary `ManaPool`): Paying `{C}` under normal
spending spends exactly one `.colorless` unit and conserves pool total. -/
theorem payUnits?_colorless_requires_colorless (p : ManaPool)
    (p' : ManaPool) (units : Array ManaUnit)
    (h : p.payUnits? { symbols := #[.colorless] } = some (p', units)) :
    p'.total + 1 = p.total ∧ ∃ u : ManaUnit, units = #[u] ∧ u.mana = .colorless := by
  have hcons := payUnits?_conservation p { symbols := #[.colorless] } {} p' units h
  unfold payUnits? at h
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hsl : snowAndLegendaryCounts #[ManaSymbol.colorless] = (0, 0) := rfl
  rw [hsl] at h
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
  unfold payUnitsNormalNoSL? at h
  have hflex : groupFlexibleSymbols { symbols := #[.colorless] } = (#[], #[], 0) := rfl
  have hstep :
      payFixedPass #[ManaSymbol.colorless] 0 {} p #[] =
        match p.spendOneUnit? .colorless {} with
        | some (p1, u) => some (p1, #[u])
        | none => none := by
    unfold payFixedPass
    simp only [Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton]
    cases hsp : p.spendOneUnit? .colorless {} with
    | none => rfl
    | some pu =>
      rcases pu with ⟨p1, u⟩
      simp only []
      unfold payFixedPass
      simp
  rw [hstep] at h
  cases hsp : p.spendOneUnit? .colorless {} with
  | none => rw [hsp] at h; cases h
  | some pu =>
    rcases pu with ⟨p1, u⟩
    rw [hsp] at h
    have hsound := spendOneUnit?_sound p .colorless {} p1 u hsp
    simp only [hflex, Array.isEmpty_empty, Bool.and_self, ↓reduceIte, bind, Option.bind,
      payGenericPass, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simpa using hcons.1, u, rfl, hsound.1⟩

/-- CR 106.1a vs 106.1b (arbitrary `ManaPool`): Even under `spendAsAnyColor = true`
(when `spendAsAnyType = false`), paying `{C}` STILL spends an actual `.colorless`
unit, because colorless is a type of mana, not a color of mana. -/
theorem payUnits?_colorless_anyColor_requires_colorless (p : ManaPool) (spend : ManaSpend)
    (hnotType : spend.spendAsAnyType = false)
    (hanyColor : spend.spendAsAnyColor = true)
    (p' : ManaPool) (units : Array ManaUnit)
    (h : p.payUnits? { symbols := #[.colorless] } spend = some (p', units)) :
    p'.total + 1 = p.total ∧ ∃ u : ManaUnit, units = #[u] ∧ u.mana = .colorless := by
  have hcons := payUnits?_conservation p { symbols := #[.colorless] } spend p' units h
  unfold payUnits? at h
  simp only [hnotType, hanyColor, Bool.false_eq_true, ↓reduceIte] at h
  unfold payUnitsWithAnyColor? at h
  have hsl : snowAndLegendaryCounts #[ManaSymbol.colorless] = (0, 0) := rfl
  rw [hsl] at h
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
  unfold payUnitsWithAnyColorNoSL? at h
  have hstep :
      payColorlessPass #[ManaSymbol.colorless] 0 spend p #[] =
        match p.spendOneUnit? .colorless spend with
        | some (p1, u) => some (p1, #[u])
        | none => none := by
    unfold payColorlessPass
    simp only [Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton]
    cases hsp : p.spendOneUnit? .colorless spend with
    | none => rfl
    | some pu =>
      rcases pu with ⟨p1, u⟩
      simp only []
      unfold payColorlessPass
      simp
  have hng : anyColorNonGenericNonColorlessCount { symbols := #[.colorless] } = 0 := rfl
  have hgen : ManaCost.genericCount { symbols := #[.colorless] } = 0 := rfl
  rw [hstep, hng, hgen] at h
  cases hsp : p.spendOneUnit? .colorless spend with
  | none => rw [hsp] at h; cases h
  | some pu =>
    rcases pu with ⟨p1, u⟩
    rw [hsp] at h
    have hsound := spendOneUnit?_sound p .colorless spend p1 u hsp
    simp only [bind, Option.bind, payAnyNonGenericPass, payGenericPass,
      Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simpa using hcons.1, u, rfl, hsound.1⟩

private theorem payGenericPass_one_size (spend : ManaSpend) (p p' : ManaPool)
    (units : Array ManaUnit)
    (h : payGenericPass 1 spend p #[] = some (p', units)) : units.size = 1 := by
  unfold payGenericPass at h
  cases hsp : p.spendAnyUnit? { spend with forGeneric := true } with
  | none => rw [hsp] at h; cases h
  | some pu =>
    rcases pu with ⟨p1, u⟩
    rw [hsp] at h
    simp [payGenericPass] at h
    rcases h with ⟨_, rfl⟩
    rfl

/-- CR 106.1 (arbitrary `ManaPool`): Paying `{1}` generic mana spends exactly
one unit and conserves pool total. -/
theorem payUnits?_generic_one_conservation (p : ManaPool) (spend : ManaSpend)
    (p' : ManaPool) (units : Array ManaUnit)
    (h : p.payUnits? (ManaCost.ofGeneric 1) spend = some (p', units)) :
    p'.total + 1 = p.total ∧ units.size = 1 := by
  have hcons := payUnits?_conservation p (ManaCost.ofGeneric 1) spend p' units h
  have hsz : units.size = 1 := by
    have hcost : ManaCost.ofGeneric 1 = { symbols := #[.generic 1] } := rfl
    rw [hcost] at h
    unfold payUnits? at h
    by_cases h1 : spend.spendAsAnyType = true
    · simp only [h1, ↓reduceIte, payUnitsWithAnyType?] at h
      have hsl : paySnowAndLegendaryPass #[ManaSymbol.generic 1] spend p #[] = some (p, #[]) := by
        unfold paySnowAndLegendaryPass
        have hc : snowAndLegendaryCounts #[ManaSymbol.generic 1] = (0, 0) := rfl
        rw [hc]; rfl
      have hng : anyTypeNonGenericCount { symbols := #[.generic 1] } = 0 := rfl
      have hgen : ManaCost.genericCount { symbols := #[.generic 1] } = 1 := rfl
      rw [hsl, hng, hgen] at h
      simp only [bind, Option.bind, payAnyNonGenericPass] at h
      exact payGenericPass_one_size spend p p' units h
    · have h1f : spend.spendAsAnyType = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : spend.spendAsAnyColor = true
      · simp only [h2, ↓reduceIte, payUnitsWithAnyColor?] at h
        have hsl : snowAndLegendaryCounts #[ManaSymbol.generic 1] = (0, 0) := rfl
        rw [hsl] at h
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, payUnitsWithAnyColorNoSL?] at h
        have hc : payColorlessPass #[ManaSymbol.generic 1] 0 spend p #[] = some (p, #[]) := by
          unfold payColorlessPass
          simp only [Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton]
          unfold payColorlessPass; simp
        have hng : anyColorNonGenericNonColorlessCount { symbols := #[.generic 1] } = 0 := rfl
        have hgen : ManaCost.genericCount { symbols := #[.generic 1] } = 1 := rfl
        rw [hc, hng, hgen] at h
        simp only [bind, Option.bind, payAnyNonGenericPass] at h
        exact payGenericPass_one_size spend p p' units h
      · have h2f : spend.spendAsAnyColor = false := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : (!spend.spendColorAsAny.isColorless) = true
        · simp only [h3, ↓reduceIte, payUnitsWithWild?] at h
          have hsl : snowAndLegendaryCounts #[ManaSymbol.generic 1] = (0, 0) := rfl
          rw [hsl] at h
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, payUnitsWithWildNoSL?] at h
          have hw : payWildFixedPass #[ManaSymbol.generic 1] 0 spend.spendColorAsAny spend p #[] 0 =
              some (p, #[], 0) := by
            unfold payWildFixedPass
            simp only [Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton]
            unfold payWildFixedPass; simp
          have hflex : groupFlexibleSymbols { symbols := #[.generic 1] } = (#[], #[], 1) := rfl
          rw [hw] at h
          simp only [bind, Option.bind, payWildPass, hflex, Array.isEmpty_empty, Bool.and_self,
            ↓reduceIte] at h
          exact payGenericPass_one_size spend p p' units h
        · have h3f : (!spend.spendColorAsAny.isColorless) = false := Bool.eq_false_iff.mpr h3
          simp only [h3f, Bool.false_eq_true, ↓reduceIte] at h
          have hsl : snowAndLegendaryCounts #[ManaSymbol.generic 1] = (0, 0) := rfl
          rw [hsl] at h
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, payUnitsNormalNoSL?] at h
          have hf : payFixedPass #[ManaSymbol.generic 1] 0 spend p #[] = some (p, #[]) := by
            unfold payFixedPass
            simp only [Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton]
            unfold payFixedPass; simp
          have hflex : groupFlexibleSymbols { symbols := #[.generic 1] } = (#[], #[], 1) := rfl
          rw [hf] at h
          simp only [bind, Option.bind, hflex, Array.isEmpty_empty, Bool.and_self,
            ↓reduceIte] at h
          exact payGenericPass_one_size spend p p' units h
  exact ⟨by omega, hsz⟩

/-! #### Sharp CR 106.1a vs. 106.1b vs. Snow Boundaries -/

/-- CR 106.1a / 609.4b: Under `spendAsAnyColor = true`, any of the six mana
types can pay any of the five colored symbols. -/
theorem canPay_ofColor_single_anyColor (t : ManaType) (c : Color) :
    (ManaPool.empty.add t 1).canPay (ManaCost.ofColor c) { spendAsAnyColor := true } = true := by
  unfold canPay pay?
  rw [empty_add_one_eq]
  unfold payUnits?
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold payUnitsWithAnyColor?
  have hsl : snowAndLegendaryCounts (ManaCost.ofColor c).symbols = (0, 0) := by cases c <;> rfl
  rw [hsl]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold payUnitsWithAnyColorNoSL?
  have hcp : payColorlessPass (ManaCost.ofColor c).symbols 0 { spendAsAnyColor := true }
      { units := #[{ mana := t }] } #[] = some ({ units := #[{ mana := t }] }, #[]) := by
    unfold payColorlessPass
    simp only [ManaCost.ofColor, Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte,
      Array.getElem_singleton]
    unfold payColorlessPass; simp
  have hng : anyColorNonGenericNonColorlessCount (ManaCost.ofColor c) = 1 := by cases c <;> rfl
  have hgen : (ManaCost.ofColor c).genericCount = 0 := by cases c <;> rfl
  rw [hcp, hng, hgen]
  simp only [bind, Option.bind, payAnyNonGenericPass]
  have hallow : ({ spendAsAnyColor := true } : ManaSpend).allowsManaType t = true := by
    cases t with | colored d => cases d <;> rfl | colorless => rfl
  rw [spendAnyUnit?_singleton { mana := t } { spendAsAnyColor := true } hallow rfl rfl rfl]
  rfl

private theorem payUnits?_colorless_singleton_anyColor (t : ManaType) :
    (ManaPool.empty.add t 1).payUnits? { symbols := #[.colorless] }
      { spendAsAnyColor := true } =
      if t == .colorless then some (ManaPool.empty, #[{ mana := t }]) else none := by
  rw [empty_add_one_eq]
  unfold payUnits?
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold payUnitsWithAnyColor?
  have hsl : snowAndLegendaryCounts #[ManaSymbol.colorless] = (0, 0) := rfl
  rw [hsl]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold payUnitsWithAnyColorNoSL?
  have hcp : payColorlessPass #[ManaSymbol.colorless] 0 { spendAsAnyColor := true }
      { units := #[{ mana := t }] } #[] =
      if t == .colorless then some (ManaPool.empty, #[{ mana := t }]) else none := by
    unfold payColorlessPass
    simp only [Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton]
    rw [spendOneUnit?_singleton { mana := t } .colorless { spendAsAnyColor := true } rfl rfl rfl rfl]
    cases h : (t == .colorless) with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold payColorlessPass; simp
  have hng : anyColorNonGenericNonColorlessCount { symbols := #[.colorless] } = 0 := rfl
  have hgen : ManaCost.genericCount { symbols := #[.colorless] } = 0 := rfl
  rw [hcp, hng, hgen]
  cases h : (t == .colorless) with
  | false => rfl
  | true => rfl

/-- CR 106.1a vs 106.1b / 609.4b: Under `spendAsAnyColor = true` (without
`spendAsAnyType`), a single mana unit pays `{C}` iff it is `.colorless`. -/
theorem canPay_colorless_single_anyColor_iff (t : ManaType) :
    (ManaPool.empty.add t 1).canPay { symbols := #[.colorless] }
      { spendAsAnyColor := true } = true ↔ t = .colorless := by
  unfold canPay pay?
  rw [payUnits?_colorless_singleton_anyColor]
  cases h : (t == .colorless) with
  | true => simp [eq_of_beq h]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.isSome_none, false_iff]
    intro heq; subst heq; simp at h

theorem payUnits?_colorless_single_colored_anyColor_none (c : Color) :
    (ManaPool.empty.add (.colored c) 1).payUnits? { symbols := #[.colorless] }
      { spendAsAnyColor := true } = none := by
  rw [payUnits?_colorless_singleton_anyColor]
  have hne : (ManaType.colored c == .colorless) = false := by cases c <;> rfl
  simp [hne]

/-- CR 106.1b / 609.4b: Under `spendAsAnyType = true`, any of the six mana types
can pay any of the five colored symbols. -/
theorem canPay_ofColor_single_anyType (t : ManaType) (c : Color) :
    (ManaPool.empty.add t 1).canPay (ManaCost.ofColor c) { spendAsAnyType := true } = true := by
  unfold canPay pay?
  rw [empty_add_one_eq]
  unfold payUnits?
  simp only [↓reduceIte]
  unfold payUnitsWithAnyType?
  have hsl : paySnowAndLegendaryPass (ManaCost.ofColor c).symbols { spendAsAnyType := true }
      { units := #[{ mana := t }] } #[] = some ({ units := #[{ mana := t }] }, #[]) := by
    unfold paySnowAndLegendaryPass
    have hc : snowAndLegendaryCounts (ManaCost.ofColor c).symbols = (0, 0) := by cases c <;> rfl
    rw [hc]; rfl
  have hng : anyTypeNonGenericCount (ManaCost.ofColor c) = 1 := by cases c <;> rfl
  have hgen : (ManaCost.ofColor c).genericCount = 0 := by cases c <;> rfl
  rw [hsl, hng, hgen]
  simp only [bind, Option.bind, payAnyNonGenericPass]
  have hallow : ({ spendAsAnyType := true } : ManaSpend).allowsManaType t = true := by
    cases t with | colored d => cases d <;> rfl | colorless => rfl
  rw [spendAnyUnit?_singleton { mana := t } { spendAsAnyType := true } hallow rfl rfl rfl]
  rfl

/-- CR 106.1b / 609.4b: Under `spendAsAnyType = true`, any of the six mana types
(including colored mana) can pay `{C}`, because colorless IS one of the six
types of mana. -/
theorem canPay_colorless_single_anyType (t : ManaType) :
    (ManaPool.empty.add t 1).canPay { symbols := #[.colorless] }
      { spendAsAnyType := true } = true := by
  unfold canPay pay?
  rw [empty_add_one_eq]
  unfold payUnits?
  simp only [↓reduceIte]
  unfold payUnitsWithAnyType?
  have hsl : paySnowAndLegendaryPass #[ManaSymbol.colorless] { spendAsAnyType := true }
      { units := #[{ mana := t }] } #[] = some ({ units := #[{ mana := t }] }, #[]) := by
    unfold paySnowAndLegendaryPass
    have hc : snowAndLegendaryCounts #[ManaSymbol.colorless] = (0, 0) := rfl
    rw [hc]; rfl
  have hng : anyTypeNonGenericCount { symbols := #[.colorless] } = 1 := rfl
  have hgen : ManaCost.genericCount { symbols := #[.colorless] } = 0 := rfl
  rw [hsl, hng, hgen]
  simp only [bind, Option.bind, payAnyNonGenericPass]
  have hallow : ({ spendAsAnyType := true } : ManaSpend).allowsManaType t = true := by
    cases t with | colored d => cases d <;> rfl | colorless => rfl
  rw [spendAnyUnit?_singleton { mana := t } { spendAsAnyType := true } hallow rfl rfl rfl]
  rfl

private theorem paySnowAndLegendaryCounts_one_zero_singleton (u : ManaUnit) (spend : ManaSpend)
    (hallow : spend.allowsManaType u.mana = true)
    (hnone : u.restriction = none) (hriders : u.riders = #[]) (htreas : u.fromTreasure = false) :
    paySnowAndLegendaryCounts 1 0 spend { units := #[u] } #[] =
      if u.fromSnow then some (ManaPool.empty, #[u]) else none := by
  unfold paySnowAndLegendaryCounts payWhereCountPassPrefer payWhereUpTo
  simp only [show ((0 : Nat) == 0) = true from rfl, ↓reduceIte]
  rw [spendOneWhereUnit?_singleton u (fun x => x.fromSnow && true) spend hallow hnone hriders htreas]
  cases hs : u.fromSnow with
  | true =>
    simp [payWhereUpTo, payWhereCountPass]
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, payWhereCountPass]
    rw [spendOneWhereUnit?_singleton u (·.fromSnow) spend hallow hnone hriders htreas]
    simp [hs]

private theorem paySnowAndLegendaryCounts_one_zero_sound (pool : ManaPool) (spend : ManaSpend)
    (p' : ManaPool) (units : Array ManaUnit)
    (h : paySnowAndLegendaryCounts 1 0 spend pool #[] = some (p', units)) :
    ∃ u : ManaUnit, units = #[u] ∧ u.fromSnow = true := by
  unfold paySnowAndLegendaryCounts payWhereCountPassPrefer payWhereUpTo at h
  simp only [show ((0 : Nat) == 0) = true from rfl, ↓reduceIte] at h
  cases hsp1 : pool.spendOneWhereUnit? (fun u => u.fromSnow && true) spend with
  | some pu =>
    rcases pu with ⟨p1, u⟩
    rw [hsp1] at h
    have hsound := spendOneWhereUnit?_sound pool (fun u => u.fromSnow && true) spend p1 u hsp1
    simp only [payWhereUpTo, show ((1 : Nat) == 0 && true) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at h
    cases h
    exact ⟨u, rfl, by simpa using hsound.1⟩
  | none =>
    rw [hsp1] at h
    simp only [Nat.sub_zero, payWhereCountPass] at h
    cases hsp2 : pool.spendOneWhereUnit? (·.fromSnow) spend with
    | none => rw [hsp2] at h; cases h
    | some pu =>
      rcases pu with ⟨p1, u⟩
      rw [hsp2] at h
      have hsound := spendOneWhereUnit?_sound pool (·.fromSnow) spend p1 u hsp2
      simp only [show ((1 : Nat) == 0 && true) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at h
      cases h
      exact ⟨u, rfl, hsound.1⟩

/-- CR 106.1b / 107.4h / 609.4b: Snow is NOT a type of mana, so non-snow mana
of any of the six types cannot pay `{S}` even under `spendAsAnyType = true`. -/
theorem canPay_snow_single_nonsnow_anyType (t : ManaType) :
    (ManaPool.empty.add t 1).canPay { symbols := #[.snow] }
      { spendAsAnyType := true } = false := by
  unfold canPay pay?
  rw [empty_add_one_eq]
  unfold payUnits?
  simp only [↓reduceIte]
  unfold payUnitsWithAnyType? paySnowAndLegendaryPass
  have hsl : snowAndLegendaryCounts #[ManaSymbol.snow] = (1, 0) := rfl
  rw [hsl]
  dsimp only
  have hallow : ({ spendAsAnyType := true } : ManaSpend).allowsManaType t = true := by
    cases t with | colored d => cases d <;> rfl | colorless => rfl
  rw [paySnowAndLegendaryCounts_one_zero_singleton { mana := t } { spendAsAnyType := true }
    hallow rfl rfl rfl]
  rfl

/-- CR 106.1b / 107.4h: Any of the six types of mana produced by a snow source
(`fromSnow = true`) can pay `{S}`. -/
theorem canPay_snow_single_fromSnow (t : ManaType) :
    ({ units := #[{ mana := t, fromSnow := true }] } : ManaPool).canPay
      { symbols := #[.snow] } = true := by
  unfold canPay pay? payUnits?
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsl : snowAndLegendaryCounts #[ManaSymbol.snow] = (1, 0) := rfl
  rw [hsl]
  simp only [show ((1 : Nat) == 0 && (0 : Nat) == 0) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  have hrem : ({ symbols := #[ManaSymbol.snow] } : ManaCost).withoutSnowAndLegendary = ManaCost.empty := by
    simp [ManaCost.withoutSnowAndLegendary, ManaCost.empty]
  rw [hrem]
  unfold findSnowLegExactPayment?
  have hpref : (fun u : ManaUnit => !remCostDemandsType ManaCost.empty {} u.mana) = fun _ => true := by
    funext u
    cases u.mana with
    | colored d => cases d <;> simp [remCostDemandsType, ManaCost.empty, ColorSet.contains, ColorSet.empty]
    | colorless => simp [remCostDemandsType, ManaCost.empty]
  rw [hpref]
  have hallow : ({} : ManaSpend).allowsManaType t = true := by
    cases t with | colored d => cases d <;> rfl | colorless => rfl
  have hfast : paySnowAndLegendaryCounts 1 0 {} { units := #[{ mana := t, fromSnow := true }] } #[] =
      some (ManaPool.empty, #[{ mana := t, fromSnow := true }]) := by
    rw [paySnowAndLegendaryCounts_one_zero_singleton { mana := t, fromSnow := true } {}
      hallow rfl rfl rfl]
    rfl
  rw [hfast]
  have hcont : payUnitsNormalNoSL? ManaPool.empty ManaCost.empty {} #[{ mana := t, fromSnow := true }] =
      some (ManaPool.empty, #[{ mana := t, fromSnow := true }]) := by
    unfold payUnitsNormalNoSL? payFixedPass
    simp [ManaCost.empty, groupFlexibleSymbols, payGenericPass]
  simp [hcont]

/-- CR 106.1b / 107.4h (arbitrary `ManaPool`): Even under `spendAsAnyType = true`,
paying `{S}` spends a `fromSnow = true` unit, because snow is not a mana type. -/
theorem payUnits?_snow_anyType_requires_fromSnow (p : ManaPool) (spend : ManaSpend)
    (hanyType : spend.spendAsAnyType = true)
    (p' : ManaPool) (units : Array ManaUnit)
    (h : p.payUnits? { symbols := #[.snow] } spend = some (p', units)) :
    p'.total + 1 = p.total ∧ ∃ u : ManaUnit, units = #[u] ∧ u.fromSnow = true := by
  have hcons := payUnits?_conservation p { symbols := #[.snow] } spend p' units h
  unfold payUnits? at h
  simp only [hanyType, ↓reduceIte, payUnitsWithAnyType?] at h
  have hng : anyTypeNonGenericCount { symbols := #[.snow] } = 0 := rfl
  have hgen : ManaCost.genericCount { symbols := #[.snow] } = 0 := rfl
  rw [hng, hgen] at h
  unfold paySnowAndLegendaryPass at h
  have hsl : snowAndLegendaryCounts #[ManaSymbol.snow] = (1, 0) := rfl
  rw [hsl] at h
  dsimp only at h
  cases hsp : paySnowAndLegendaryCounts 1 0 spend p #[] with
  | none => rw [hsp] at h; cases h
  | some pu =>
    rcases pu with ⟨p1, u1⟩
    rw [hsp] at h
    rcases paySnowAndLegendaryCounts_one_zero_sound p spend p1 u1 hsp with ⟨u, rfl, hsnow⟩
    simp only [bind, Option.bind, payAnyNonGenericPass, payGenericPass,
      Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simpa using hcons.1, u, rfl, hsnow⟩

end ManaPool

namespace ManaCost

/-- CR 106.1b / 118.14: `asAnyMana` converts every colored mana symbol to `{1}`. -/
theorem asAnyMana_ofColor (c : Color) :
    (ManaCost.ofColor c).asAnyMana = { symbols := #[.generic 1] } := by
  cases c <;> decide

/-- CR 106.1b / 118.14: `asAnyMana` converts `{C}` (colorless type) to `{1}`. -/
theorem asAnyMana_colorless :
    ({ symbols := #[.colorless] } : ManaCost).asAnyMana = { symbols := #[.generic 1] } := by
  decide

/-- CR 106.1b / 107.4h / 118.14: `asAnyMana` preserves `{S}` because snow is
not a type of mana. -/
theorem asAnyMana_snow :
    ({ symbols := #[.snow] } : ManaCost).asAnyMana = { symbols := #[.snow] } := by
  decide

end ManaCost

namespace Game

/-- CR 106.1b: `parseManaCost` always produces a 6-slot `fixedNeed` vector
(one slot for each of the five colors plus colorless). -/
theorem parseManaCost_fixedNeed_size (cost : ManaCost) (spend : ManaSpend := {}) :
    (parseManaCost cost spend).fixedNeed.size = 6 :=
  (parseManaCost_valid cost spend).1

/-- CR 106.1a–b: `parseManaCost` enables the wildcard color/type edge iff
`spendAsAnyType` or `spendAsAnyColor` holds. -/
theorem parseManaCost_anyColor (cost : ManaCost) (spend : ManaSpend := {}) :
    (parseManaCost cost spend).anyColor = (spend.spendAsAnyType || spend.spendAsAnyColor) := rfl

/-- CR 106.1a vs 106.1b: Every `wildMask` bit computed by `parseManaCost` lies
strictly in the five color slots `0..4` (`wildMask < 32`); bit `5` (colorless)
is never set by `spendColorAsAny`. -/
theorem parseManaCost_wildMask_lt_32 (cost : ManaCost) (spend : ManaSpend := {}) :
    (parseManaCost cost spend).wildMask < 32 := by
  unfold parseManaCost
  dsimp only
  split
  · decide
  · have hall : Color.all = [.white, .blue, .black, .red, .green] := rfl
    rw [hall]
    simp only [List.foldl_cons, List.foldl_nil, manaTypeIdx]
    cases spend.spendColorAsAny.contains .white <;>
    cases spend.spendColorAsAny.contains .blue <;>
    cases spend.spendColorAsAny.contains .black <;>
    cases spend.spendColorAsAny.contains .red <;>
    cases spend.spendColorAsAny.contains .green <;>
    decide

/-- CR 106.1a vs 106.1b: The colorless slot bit `1 <<< manaTypeIdx .colorless`
is always zero in `(parseManaCost cost spend).wildMask`. -/
theorem parseManaCost_wildMask_colorless_bit_zero (cost : ManaCost) (spend : ManaSpend := {}) :
    (parseManaCost cost spend).wildMask &&& (1 <<< manaTypeIdx .colorless) = 0 := by
  unfold parseManaCost
  dsimp only
  split
  · decide
  · have hall : Color.all = [.white, .blue, .black, .red, .green] := rfl
    rw [hall]
    simp only [List.foldl_cons, List.foldl_nil, manaTypeIdx]
    cases spend.spendColorAsAny.contains .white <;>
    cases spend.spendColorAsAny.contains .blue <;>
    cases spend.spendColorAsAny.contains .black <;>
    cases spend.spendColorAsAny.contains .red <;>
    cases spend.spendColorAsAny.contains .green <;>
    decide

/-! ## Section 4: Runtime Player Mana Pools & Paying Spell/Ability Costs (CR 106.1) -/

theorem applyPlayerManaEvent_manaAdded_players_size (g : Game) (p : PlayerId)
    (units : Array ManaUnit) :
    (applyPlayerManaEvent g (.manaAdded p units)).players.size = g.players.size := by
  dsimp only [applyPlayerManaEvent]
  split <;> simp

theorem applyPlayerManaEvent_manaAdded_pool (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (hp : p.idx < g.players.size) :
    ((applyPlayerManaEvent g (.manaAdded p units)).players[p.idx]'(by
      rw [applyPlayerManaEvent_manaAdded_players_size]; exact hp)).manaPool =
      (g.players[p.idx]'hp).manaPool.addUnits units := by
  dsimp only [applyPlayerManaEvent]
  simp [hp]

theorem applyPlayerManaEvent_manaAdded_total (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (hp : p.idx < g.players.size) :
    ((applyPlayerManaEvent g (.manaAdded p units)).players[p.idx]'(by
      rw [applyPlayerManaEvent_manaAdded_players_size]; exact hp)).manaPool.total =
      (g.players[p.idx]'hp).manaPool.total + units.size := by
  rw [applyPlayerManaEvent_manaAdded_pool g p units hp, ManaPool.total_addUnits]

theorem applyPlayerManaEvent_manaAdded_other_player (g : Game) (p q : PlayerId)
    (units : Array ManaUnit) (hne : p.idx ≠ q.idx) (hq : q.idx < g.players.size) :
    ((applyPlayerManaEvent g (.manaAdded p units)).players[q.idx]'(by
      rw [applyPlayerManaEvent_manaAdded_players_size]; exact hq)) =
      g.players[q.idx]'hq := by
  dsimp only [applyPlayerManaEvent]
  split
  · simp [Array.getElem_set, hne]
  · rfl

theorem applyPlayerManaEvent_manaSpent_players_size (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (forObj? : Option ObjectId) :
    (applyPlayerManaEvent g (.manaSpent p units forObj?)).players.size = g.players.size := by
  dsimp only [applyPlayerManaEvent]
  split <;> simp

theorem applyPlayerManaEvent_manaSpent_pool (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (forObj? : Option ObjectId) (hp : p.idx < g.players.size) :
    ((applyPlayerManaEvent g (.manaSpent p units forObj?)).players[p.idx]'(by
      rw [applyPlayerManaEvent_manaSpent_players_size]; exact hp)).manaPool =
      (g.players[p.idx]'hp).manaPool.removeUnits units := by
  dsimp only [applyPlayerManaEvent]
  simp [hp]

theorem applyPlayerManaEvent_manaSpent_other_player (g : Game) (p q : PlayerId)
    (units : Array ManaUnit) (forObj? : Option ObjectId)
    (hne : p.idx ≠ q.idx) (hq : q.idx < g.players.size) :
    ((applyPlayerManaEvent g (.manaSpent p units forObj?)).players[q.idx]'(by
      rw [applyPlayerManaEvent_manaSpent_players_size]; exact hq)) =
      g.players[q.idx]'hq := by
  dsimp only [applyPlayerManaEvent]
  split
  · simp [Array.getElem_set, hne]
  · rfl

theorem applyRulesEvent_manaAdded_pool (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (hp : p.idx < g.players.size) :
    let g' := g.applyRulesEvent (.player (.manaAdded p units))
    ∃ hp' : p.idx < g'.players.size,
      (g'.players[p.idx]'hp').manaPool = (g.players[p.idx]'hp).manaPool.addUnits units := by
  have heq : g.applyRulesEvent (.player (.manaAdded p units)) =
      applyPlayerManaEvent g (.manaAdded p units) := rfl
  refine ⟨by rw [heq, applyPlayerManaEvent_manaAdded_players_size]; exact hp, ?_⟩
  simp only [heq]
  exact applyPlayerManaEvent_manaAdded_pool g p units hp

theorem applyRulesEvent_manaSpent_pool (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (forObj? : Option ObjectId) (hp : p.idx < g.players.size) :
    let g' := g.applyRulesEvent (.player (.manaSpent p units forObj?))
    ∃ hp' : p.idx < g'.players.size,
      (g'.players[p.idx]'hp').manaPool = (g.players[p.idx]'hp).manaPool.removeUnits units := by
  have heq : g.applyRulesEvent (.player (.manaSpent p units forObj?)) =
      applyPlayerManaEvent g (.manaSpent p units forObj?) := rfl
  refine ⟨by rw [heq, applyPlayerManaEvent_manaSpent_players_size]; exact hp, ?_⟩
  simp only [heq]
  exact applyPlayerManaEvent_manaSpent_pool g p units forObj? hp

theorem addMana_zero (g : Game) (p : PlayerId) (t : ManaType) :
    g.addMana p t 0 = g := by
  simp [addMana]

theorem addMana_departed (g : Game) (p : PlayerId) (t : ManaType) (n : Nat)
    (hdep : g.stillInGame p = false) :
    g.addMana p t n = g := by
  unfold addMana
  split
  · rfl
  · simp [addManaUnits, hdep]

theorem canPayCostNow_no_player (g : Game) (p : PlayerId) (cost : ManaCost)
    (spend : ManaSpend := {}) (forSource? : Option ObjectId := none)
    (allowLifeSub : Bool := false)
    (hnone : g.findPlayer? p = none) :
    g.canPayCostNow p cost spend forSource? allowLifeSub = false := by
  simp [canPayCostNow, hnone]

theorem payCost_no_player_error (g : Game) (p : PlayerId) (cost : ManaCost)
    (spend : ManaSpend := {}) (forObject : Option ObjectId := none)
    (forSource? : Option ObjectId := none) (allowLifeSub : Bool := false)
    (isSpellCast : Bool := false)
    (hnone : g.findPlayer? p = none) :
    g.payCost p cost spend forObject forSource? allowLifeSub isSpellCast =
      .error "no such player" := by
  unfold payCost
  simp [hnone]
  rfl

/-- CR 106.1: `Game.payCost` (without life substitution) rejects payment when
the player's mana pool cannot pay `cost` under `withSpendAsAnyColor`. -/
theorem payCost_error_of_payUnits?_none (g : Game) (p : PlayerId) (pl : Player)
    (cost : ManaCost) (spend : ManaSpend := {})
    (forObject : Option ObjectId := none) (forSource? : Option ObjectId := none)
    (isSpellCast : Bool := false)
    (hpl : g.findPlayer? p = some pl)
    (hpay : pl.manaPool.payUnits? cost (g.withSpendAsAnyColor p spend (forSource? := forSource?)) = none) :
    g.payCost p cost spend forObject forSource? false isSpellCast =
      .error s!"{pl.name} cannot pay {cost}" := by
  unfold payCost
  simp [hpl, hpay]
  rfl

/-- CR 106.1: Whenever `pl.manaPool.payUnits?` succeeds with `(rem, spentUnits)`,
`Game.payCost` succeeds, records `GameEvent.manaSpent` with `spentUnits`, and
preserves `ManaPool` conservation (`rem.total + spentUnits.size = pl.manaPool.total`)
and unit spendability. -/
theorem payCost_ok_of_payUnits?_some (g : Game) (p : PlayerId) (pl : Player)
    (cost : ManaCost) (spend : ManaSpend := {})
    (forObject : Option ObjectId := none) (forSource? : Option ObjectId := none)
    (allowLifeSub : Bool := false) (isSpellCast : Bool := false)
    (rem : ManaPool) (spentUnits : Array ManaUnit)
    (hpl : g.findPlayer? p = some pl)
    (hpay : pl.manaPool.payUnits? cost (g.withSpendAsAnyColor p spend (forSource? := forSource?)) =
      some (rem, spentUnits)) :
    let g1 := g.record
      (GameEvent.manaSpent g.turnNumber p spentUnits forObject
        (cause := some (.costPayment .mana p forObject)))
    rem.total + spentUnits.size = pl.manaPool.total ∧
    (∀ u ∈ spentUnits,
      (u.spendPriorityTier (g.withSpendAsAnyColor p spend (forSource? := forSource?))).isSome = true) ∧
    g.payCost p cost spend forObject forSource? allowLifeSub isSpellCast =
      .ok (if isSpellCast && spentUnits.size > 0 then
        let (lo, hi) := g1.turnEventRange g1.turnNumber
        let prevSpent := GameEvent.spellManaSpentThisTurn g1.events g1.turnNumber p lo hi
        g1.record (GameEvent.expended g1.turnNumber p prevSpent (prevSpent + spentUnits.size)
          (cause := some (.costPayment .mana p forObject)))
      else g1) := by
  have hcons := ManaPool.payUnits?_conservation pl.manaPool cost
    (g.withSpendAsAnyColor p spend (forSource? := forSource?)) rem spentUnits hpay
  refine ⟨hcons.1, hcons.2, ?_⟩
  unfold payCost
  simp [hpl, hpay, pure, Except.pure]

/-- CR 106.1: `Game.canPayCostNow` (without life substitution) agrees exactly
with `Game.payCost` succeeding. -/
theorem canPayCostNow_iff_payCost_isOk (g : Game) (p : PlayerId) (cost : ManaCost)
    (spend : ManaSpend := {}) (forObject : Option ObjectId := none)
    (forSource? : Option ObjectId := none) (isSpellCast : Bool := false) :
    g.canPayCostNow p cost spend forSource? false = true ↔
      (g.payCost p cost spend forObject forSource? false isSpellCast).isOk = true := by
  cases hpl : g.findPlayer? p with
  | none =>
    rw [canPayCostNow_no_player g p cost spend forSource? false hpl,
      payCost_no_player_error g p cost spend forObject forSource? false isSpellCast hpl]
    simp [Except.isOk, Except.toBool]
  | some pl =>
    cases hpay : pl.manaPool.payUnits? cost (g.withSpendAsAnyColor p spend (forSource? := forSource?)) with
    | none =>
      have hcan : pl.manaPool.canPay cost (g.withSpendAsAnyColor p spend (forSource? := forSource?)) = false := by
        simp [ManaPool.canPay, ManaPool.pay?, hpay]
      have hnow : g.canPayCostNow p cost spend forSource? false = false := by
        simp [canPayCostNow, hpl, hcan]
      rw [hnow, payCost_error_of_payUnits?_none g p pl cost spend forObject forSource? isSpellCast hpl hpay]
      simp [Except.isOk, Except.toBool]
    | some pu =>
      rcases pu with ⟨rem, spentUnits⟩
      have hcan : pl.manaPool.canPay cost (g.withSpendAsAnyColor p spend (forSource? := forSource?)) = true := by
        simp [ManaPool.canPay, ManaPool.pay?, hpay]
      have hnow : g.canPayCostNow p cost spend forSource? false = true := by
        simp [canPayCostNow, hpl, hcan]
      have hok := (payCost_ok_of_payUnits?_some g p pl cost spend forObject forSource? false isSpellCast
        rem spentUnits hpl hpay).2.2
      rw [hnow, hok]
      simp [Except.isOk, Except.toBool]

/-! #### Spell Casting & Ability Activation Mana-Payment Gates (`Actions.lean`, `PriorityActions.lean`, `ProposalResume.lean`) -/

theorem applyActionFor_pay (g : Game) (p : PlayerId) :
    g.applyActionFor p .pay = g.pay p := rfl

theorem applyActionFor_tapForMana (g : Game) (p : PlayerId) (id : ObjectId) (m : ManaType) :
    g.applyActionFor p (.tapForMana id m) = g.tapForMana p id m := rfl

theorem withSpendAsAnyColor_eq_self_of_no_effects (g : Game) (p : PlayerId)
    (spend : ManaSpend) (forSource? : Option ObjectId)
    (heff : g.activeEffects = #[]) (hbf : g.battlefieldAndEmblems = #[]) :
    g.withSpendAsAnyColor p spend forSource? = spend := by
  have htype : g.playerCanSpendManaAsAnyType p forSource? = false := by
    simp [playerCanSpendManaAsAnyType, heff, hbf]
  have hcol : ∀ mc, g.playerCanSpendManaAsAnyColor p mc forSource? = false := by
    intro mc
    simp [playerCanSpendManaAsAnyColor, heff, hbf]
  unfold withSpendAsAnyColor
  simp only [htype, hcol, Bool.false_eq_true, ↓reduceIte]
  have hall : Color.all = [.white, .blue, .black, .red, .green] := rfl
  rw [hall]
  simp only [List.foldl_cons, List.foldl_nil]

theorem pay_activateManaAbilities_wrong_player_error (g : Game) (caster p : PlayerId)
    (hpending : g.pending = .activateManaAbilities caster) (hne : caster ≠ p) :
    g.pay p = .error s!"Only {g.playerName caster} may pay (CR 601.2h)" := by
  unfold pay
  have hbeq : (caster != p) = true := by
    rcases caster with ⟨ci⟩
    rcases p with ⟨pi⟩
    have hneq : ci ≠ pi := fun h => hne (by subst h; rfl)
    have hfalse : (({ idx := ci } : PlayerId) == { idx := pi }) = false := by
      change (ci == pi) = false
      exact beq_false_of_ne hneq
    simp [bne, hfalse]
  simp only [hpending, hbeq, ↓reduceIte]
  rfl

theorem pay_activateManaAbilities_eq_finishProposedSpell (g : Game) (p : PlayerId)
    (hpending : g.pending = .activateManaAbilities p) :
    g.pay p = g.finishProposedSpell := by
  unfold pay
  have hne : (p != p) = false := by
    rcases p with ⟨pi⟩
    have htrue : (({ idx := pi } : PlayerId) == { idx := pi }) = true := by
      change (pi == pi) = true
      exact beq_self_eq_true pi
    simp [bne, htrue]
  simp [hpending, hne]

theorem finishProposedSpell_no_proposal_error (g : Game)
    (hnone : g.proposedSpell = none) :
    g.finishProposedSpell = .error "No spell or ability is waiting to be paid for" := by
  unfold finishProposedSpell
  simp [hnone]
  rfl

/-- CR 106.1 / 601.2h / 734.1: When a proposed spell's caster lacks the mana to
pay `prop.cost` under `proposedManaSpend prop`, `payAndFinishProposedSpellWith`
reverses the proposed spell instead of completing the cast. -/
theorem payAndFinishProposedSpellWith_unpayable_reverses (g : Game)
    (drain : TrampolineDrain) (prop : ProposedSpell)
    (hunpayable : (g.findPlayer? prop.caster).any (fun pl => pl.manaPool.canPay prop.cost (g.proposedManaSpend prop)) = false) :
    g.payAndFinishProposedSpellWith drain prop false =
      g.reverseProposedSpell?With drain (resumeContinuation := true) := by
  unfold payAndFinishProposedSpellWith
  simp [hunpayable]

/-- CR 106.1 / 601.2h / 734.1: `finishProposedSpell` for a spell (`prop.kind = .spell`,
no Assist helper) reverses the cast when the caster's mana pool cannot pay `prop.cost`. -/
theorem finishProposedSpell_spell_unpayable_reverses (g : Game) (prop : ProposedSpell)
    (hprop : g.proposedSpell = some prop)
    (hkind : prop.kind = .spell)
    (hnoAssist : prop.assistedBy? = none)
    (hunpayable : (g.findPlayer? prop.caster).any (fun pl => pl.manaPool.canPay prop.cost (g.proposedManaSpend prop)) = false) :
    g.finishProposedSpell = g.reverseProposedSpell? (resumeContinuation := true) := by
  unfold finishProposedSpell
  simp only [hprop, hkind, show (ProposalKind.spell == ProposalKind.spell) = true from rfl,
    ↓reduceIte, hnoAssist]
  cases prop.assistPaymentDone <;>
    simp [payAndFinishProposedSpell, payAndFinishProposedSpellWith_unpayable_reverses g trampolineDrain prop hunpayable,
      reverseProposedSpell?]

/-- CR 106.1 / 602.2b / 734.1: `finishProposedSpell` for an activated ability
(`prop.kind = .activatedAbility`) reverses the activation when the activator's
mana pool cannot pay `prop.cost`. -/
theorem finishProposedSpell_ability_unpayable_reverses (g : Game) (prop : ProposedSpell)
    (hprop : g.proposedSpell = some prop)
    (hkind : prop.kind = .activatedAbility)
    (hunpayable : (g.findPlayer? prop.caster).any (fun pl => pl.manaPool.canPay prop.cost (g.proposedManaSpend prop)) = false) :
    g.finishProposedSpell = g.reverseProposedSpell? (resumeContinuation := true) := by
  unfold finishProposedSpell
  simp [hprop, hkind, show (ProposalKind.activatedAbility == ProposalKind.spell) = false from rfl,
    hunpayable]

/-- CR 106.1 / 601.2h: When a proposed spell's caster has the required mana (and
no secondary non-mana/teamwork/behold blockers), `payAndFinishProposedSpellWith`
spends the mana from `pl.manaPool` via `Game.payCost ... (isSpellCast := true)`. -/
theorem payAndFinishProposedSpellWith_spends_mana (g : Game)
    (drain : TrampolineDrain) (prop : ProposedSpell) (pl : Player)
    (rem : ManaPool) (spentUnits : Array ManaUnit)
    (hkind : prop.kind = .spell)
    (hpl : g.findPlayer? prop.caster = some pl)
    (hpay : pl.manaPool.payUnits? prop.cost
      (g.withSpendAsAnyColor prop.caster (g.proposedManaSpend prop) (forSource? := prop.sourceId)) =
      some (rem, spentUnits))
    (hcan : pl.manaPool.canPay prop.cost (g.proposedManaSpend prop) = true)
    (hsrc : g.sourceStillPayable prop = true)
    (hlife : g.canPayLife prop.caster prop.payLife = true)
    (hnoSac : prop.needsSacrificeOther = false)
    (hdisc : (g.probeAfterUnpaidSneak prop).proposalDiscardPayable prop.caster prop = true)
    (hnoTeam : prop.teamworkPaid = false)
    (hnoBehold : prop.needsBehold = none)
    (hnoLife : prop.payLife = 0) :
    let spend := g.proposedManaSpend prop
    g.payAndFinishProposedSpellWith drain prop false =
      (do
        let g' ← g.withProposalActionM .costAction fun g0 => do
          let paid ← g0.payCost prop.caster prop.cost spend (forObject := some prop.spellId)
            (forSource? := prop.sourceId) (isSpellCast := true)
          let paid ← paid.payLifeCost prop.caster 0 (forObject := some prop.spellId)
          pure <|
            match paid.findObject? prop.spellId with
            | some o =>
              if ((paid.findPlayer? prop.caster).map (fun pl' =>
                    (pl'.manaPool.units.filter (fun u => u.allRiders.any (fun r =>
                      match r with
                      | .cantBeCountered => true
                      | .cantBeCounteredIf pred =>
                        pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander
                          spend.manaValue spend.hasXInManaCost spend.spellIsColorless
                          spend.spellHasFreerunning spend.spellHasDevoid spend.spellNotOwnedByCaster
                          spend.spellIsFaceDown spend.spellIsMulticolored
                      | _ => false))).size)).getD 0 <
                  ((g0.findPlayer? prop.caster).map (fun pl' =>
                    (pl'.manaPool.units.filter (fun u => u.allRiders.any (fun r =>
                      match r with
                      | .cantBeCountered => true
                      | .cantBeCounteredIf pred =>
                        pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander
                          spend.manaValue spend.hasXInManaCost spend.spellIsColorless
                          spend.spellHasFreerunning spend.spellHasDevoid spend.spellNotOwnedByCaster
                          spend.spellIsFaceDown spend.spellIsMulticolored
                      | _ => false))).size)).getD 0 then
                paid.createEffect (.uncounterableThisCast o.id)
                  |>.logMsg s!"{paid.name o} can't be countered (Delighted Halfling)"
              else paid
            | none => paid
        g'.finishProposedSpellCostsWith drain .teamwork (!prop.resolutionCast)) ∧
    rem.total + spentUnits.size = pl.manaPool.total := by
  have hcons := ManaPool.payUnits?_conservation pl.manaPool prop.cost
    (g.withSpendAsAnyColor prop.caster (g.proposedManaSpend prop) (forSource? := prop.sourceId))
    rem spentUnits hpay
  refine ⟨?_, hcons.1⟩
  rw [hnoLife] at hlife
  unfold payAndFinishProposedSpellWith
  simp [hkind, show (ProposalKind.spell == ProposalKind.spell) = true from rfl,
    hpl, hcan, hsrc, hlife, hnoSac, hdisc, hnoTeam, hnoBehold, hnoLife]
  rfl

/-- CR 106.1 / 602.2b: When a proposed activated ability's activator has the
required mana (and source/life/sacrifice/discard checks pass), `finishProposedSpell`
spends the mana via `Game.payCost ... (isSpellCast := false)` and proceeds to
`beginActivationPayment`. -/
theorem finishProposedSpell_ability_spends_mana (g : Game) (prop : ProposedSpell) (pl : Player)
    (rem : ManaPool) (spentUnits : Array ManaUnit)
    (hprop : g.proposedSpell = some prop)
    (hkind : prop.kind = .activatedAbility)
    (hpl : g.findPlayer? prop.caster = some pl)
    (hpay : pl.manaPool.payUnits? prop.cost
      (g.withSpendAsAnyColor prop.caster (g.proposedManaSpend prop) (forSource? := prop.sourceId)) =
      some (rem, spentUnits))
    (hcan : pl.manaPool.canPay prop.cost (g.proposedManaSpend prop) = true)
    (hsrc : g.sourceStillPayable prop = true)
    (hlife : g.canPayLife prop.caster prop.payLife = true)
    (hnoSac : prop.needsSacrificeOther = false)
    (hdisc : g.proposalDiscardPayable prop.caster prop = true) :
    g.finishProposedSpell =
      (do
        let g' ← g.withProposalActionM .costAction fun g0 =>
          g0.payCost prop.caster prop.cost (g.proposedManaSpend prop)
            (forObject := some prop.spellId) (forSource? := prop.sourceId) (isSpellCast := false)
        g'.beginActivationPayment prop) ∧
    rem.total + spentUnits.size = pl.manaPool.total := by
  have hcons := ManaPool.payUnits?_conservation pl.manaPool prop.cost
    (g.withSpendAsAnyColor prop.caster (g.proposedManaSpend prop) (forSource? := prop.sourceId))
    rem spentUnits hpay
  refine ⟨?_, hcons.1⟩
  unfold finishProposedSpell
  simp [hprop, hkind,
    show (ProposalKind.activatedAbility == ProposalKind.spell) = false from rfl,
    show (ProposalKind.activatedAbility == ProposalKind.activatedAbility) = true from rfl,
    show (ProposalKind.activatedAbility == ProposalKind.turnFaceUp) = false from rfl,
    hpl, hcan, hsrc, hlife, hnoSac, hdisc]

/-! ## Section 5: Concrete End-to-End Non-Vacuity Witnesses (CR 106.1, 106.1a–b) -/

private def concreteBearCard : CardDef :=
  { name := "Grizzly Bears"
    manaCost := ManaCost.ofGenericAndColor 1 .green
    types := #[.creature]
    subtypes := #[.bear]
    power := some (.fixed 2)
    toughness := some (.fixed 2) }

private def concreteColorlessAbilityCard : CardDef :=
  { name := "Eldrazi Conduit"
    manaCost := ManaCost.ofGeneric 2
    types := #[.artifact]
    activatedAbilities := #[
      { cost := { items := #[.mana { symbols := #[.colorless] }] }
        effect := { body := .player (.drawCards .you (.const 1)) } }
    ] }

private def concreteBearObj : GameObject :=
  { id := ⟨2⟩, printed := concreteBearCard, owner := ⟨0⟩,
    controller := none, defaultController := none,
    zone := .hand ⟨0⟩, timestamp := 3 }

private def concreteConduitObj : GameObject :=
  { id := ⟨3⟩, printed := concreteColorlessAbilityCard, owner := ⟨0⟩,
    controller := some ⟨0⟩, defaultController := some ⟨0⟩,
    zone := .battlefield, timestamp := 4 }

private def concreteManaBaseGame : Game :=
  { players := #[
      { id := ⟨0⟩, name := "Alice", hand := #[⟨2⟩] },
      { id := ⟨1⟩, name := "Bob" }
    ]
    objects := #[concreteBearObj]
    nextObjectId := 4
    startingPlayer := ⟨0⟩
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .precombatMain }

private theorem applyRulesEvent_manaAdded_activeEffects (g : Game) (p : PlayerId)
    (units : Array ManaUnit) :
    (g.applyRulesEvent (.player (.manaAdded p units))).activeEffects = g.activeEffects := by
  change (applyPlayerManaEvent g (.manaAdded p units)).activeEffects = g.activeEffects
  dsimp only [applyPlayerManaEvent]
  split <;> rfl

private theorem applyRulesEvent_manaAdded_objects (g : Game) (p : PlayerId)
    (units : Array ManaUnit) :
    (g.applyRulesEvent (.player (.manaAdded p units))).objects = g.objects := by
  change (applyPlayerManaEvent g (.manaAdded p units)).objects = g.objects
  dsimp only [applyPlayerManaEvent]
  split <;> rfl

private theorem applyRulesEvent_manaAdded_stateIndex (g : Game) (p : PlayerId)
    (units : Array ManaUnit) :
    (g.applyRulesEvent (.player (.manaAdded p units))).stateIndex = g.stateIndex := by
  change (applyPlayerManaEvent g (.manaAdded p units)).stateIndex = g.stateIndex
  dsimp only [applyPlayerManaEvent]
  split <;> rfl

private theorem battlefieldAndEmblems_eq_empty_of_concreteBear (g : Game)
    (hidx : g.stateIndex = {}) (hobjs : g.objects = #[concreteBearObj]) :
    g.battlefieldAndEmblems = #[] := by
  unfold battlefieldAndEmblems battlefield zoneObjects
  rw [hidx, hobjs]
  have hzkC : (concreteBearObj.zone.kind == ZoneKind.command) = false := rfl
  have hzkB : (concreteBearObj.zone.kind == ZoneKind.battlefield) = false := rfl
  simp [hzkC, hzkB]

private theorem findPlayer?_eq_of_lt (g : Game) (p : PlayerId) (hp : p.idx < g.players.size) :
    g.findPlayer? p = some (g.players[p.idx]'hp) := by
  unfold findPlayer?
  simp [Game.playerOf, Game.HasPlayer, hp]
  rfl

/-- Concrete CR 106.1a–b witness: Adding one mana of each of the six types
(white, blue, black, red, green, colorless) via `Game.applyRulesEvent`
(`PlayerEvent.manaAdded`) yields a pool of total 6 with exact count 1 for every
type and `total = W + U + B + R + G + C`. -/
theorem concrete_six_mana_types_pool_witness :
    let p0 : PlayerId := ⟨0⟩
    let add1 (g : Game) (t : ManaType) : Game :=
      g.applyRulesEvent (.player (.manaAdded p0 #[{ mana := t }]))
    let g :=
      add1 (add1 (add1 (add1 (add1 (add1 concreteManaBaseGame (.colored .white))
        (.colored .blue)) (.colored .black)) (.colored .red)) (.colored .green)) .colorless
    ∃ pl : Player,
      g.findPlayer? p0 = some pl ∧
      pl.manaPool.total = 6 ∧
      pl.manaPool.white = 1 ∧
      pl.manaPool.blue = 1 ∧
      pl.manaPool.black = 1 ∧
      pl.manaPool.red = 1 ∧
      pl.manaPool.green = 1 ∧
      pl.manaPool.colorless = 1 ∧
      pl.manaPool.total =
        pl.manaPool.white + pl.manaPool.blue + pl.manaPool.black +
        pl.manaPool.red + pl.manaPool.green + pl.manaPool.colorless := by
  dsimp only
  let p0 : PlayerId := ⟨0⟩
  have h0 : p0.idx < concreteManaBaseGame.players.size := by decide
  rcases applyRulesEvent_manaAdded_pool concreteManaBaseGame p0 #[{ mana := .colored .white }] h0 with ⟨h1, hp1⟩
  rcases applyRulesEvent_manaAdded_pool _ p0 #[{ mana := .colored .blue }] h1 with ⟨h2, hp2⟩
  rcases applyRulesEvent_manaAdded_pool _ p0 #[{ mana := .colored .black }] h2 with ⟨h3, hp3⟩
  rcases applyRulesEvent_manaAdded_pool _ p0 #[{ mana := .colored .red }] h3 with ⟨h4, hp4⟩
  rcases applyRulesEvent_manaAdded_pool _ p0 #[{ mana := .colored .green }] h4 with ⟨h5, hp5⟩
  rcases applyRulesEvent_manaAdded_pool _ p0 #[{ mana := .colorless }] h5 with ⟨h6, hp6⟩
  have hbase : (concreteManaBaseGame.players[p0.idx]'h0).manaPool = ManaPool.empty := rfl
  have hpool :
      ((((((((concreteManaBaseGame.applyRulesEvent (.player (.manaAdded p0 #[{ mana := .colored .white }]))).applyRulesEvent
        (.player (.manaAdded p0 #[{ mana := .colored .blue }]))).applyRulesEvent
        (.player (.manaAdded p0 #[{ mana := .colored .black }]))).applyRulesEvent
        (.player (.manaAdded p0 #[{ mana := .colored .red }]))).applyRulesEvent
        (.player (.manaAdded p0 #[{ mana := .colored .green }]))).applyRulesEvent
        (.player (.manaAdded p0 #[{ mana := .colorless }]))).players[p0.idx]'h6).manaPool) =
      { units := #[{ mana := .colored .white }, { mana := .colored .blue },
          { mana := .colored .black }, { mana := .colored .red },
          { mana := .colored .green }, { mana := .colorless }] } := by
    rw [hp6, hp5, hp4, hp3, hp2, hp1, hbase]
    rfl
  refine ⟨_, findPlayer?_eq_of_lt _ p0 h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ManaPool.total_eq_sum_six_types _⟩ <;>
    rw [hpool] <;> rfl

private theorem payUnits?_bearCost_empty :
    ManaPool.empty.payUnits? concreteBearCard.manaCost = none := by
  have hcost : concreteBearCard.manaCost = { symbols := #[.generic 1, .colored .green] } := rfl
  rw [hcost]
  unfold ManaPool.payUnits?
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsl : ManaPool.snowAndLegendaryCounts #[ManaSymbol.generic 1, .colored .green] = (0, 0) := rfl
  rw [hsl]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold ManaPool.payUnitsNormalNoSL?
  have hfix : ManaPool.payFixedPass #[ManaSymbol.generic 1, .colored .green] 0 {} ManaPool.empty #[] = none := by
    unfold ManaPool.payFixedPass
    simp only [show (0 : Nat) < (#[ManaSymbol.generic 1, .colored .green]).size by decide, ↓reduceDIte]
    change ManaPool.payFixedPass #[ManaSymbol.generic 1, .colored .green] 1 {} ManaPool.empty #[] = none
    unfold ManaPool.payFixedPass
    simp only [show (1 : Nat) < (#[ManaSymbol.generic 1, .colored .green]).size by decide, ↓reduceDIte]
    change (match ManaPool.empty.spendOneUnit? (.colored .green) {} with
      | some (p', u) => ManaPool.payFixedPass #[ManaSymbol.generic 1, .colored .green] 2 {} p' #[u]
      | none => none) = none
    simp [ManaPool.spendOneUnit?_empty]
  rw [hfix]
  rfl

private theorem payUnits?_bearCost_only_colorless :
    ({ units := #[{ mana := .colorless }] } : ManaPool).payUnits? concreteBearCard.manaCost = none := by
  have hcost : concreteBearCard.manaCost = { symbols := #[.generic 1, .colored .green] } := rfl
  rw [hcost]
  unfold ManaPool.payUnits?
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsl : ManaPool.snowAndLegendaryCounts #[ManaSymbol.generic 1, .colored .green] = (0, 0) := rfl
  rw [hsl]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold ManaPool.payUnitsNormalNoSL?
  have hfix : ManaPool.payFixedPass #[ManaSymbol.generic 1, .colored .green] 0 {}
      { units := #[{ mana := .colorless }] } #[] = none := by
    unfold ManaPool.payFixedPass
    simp only [show (0 : Nat) < (#[ManaSymbol.generic 1, .colored .green]).size by decide, ↓reduceDIte]
    change ManaPool.payFixedPass #[ManaSymbol.generic 1, .colored .green] 1 {}
      { units := #[{ mana := .colorless }] } #[] = none
    unfold ManaPool.payFixedPass
    simp only [show (1 : Nat) < (#[ManaSymbol.generic 1, .colored .green]).size by decide, ↓reduceDIte]
    change (match ({ units := #[{ mana := .colorless }] } : ManaPool).spendOneUnit? (.colored .green) {} with
      | some (p', u) => ManaPool.payFixedPass #[ManaSymbol.generic 1, .colored .green] 2 {} p' #[u]
      | none => none) = none
    rw [ManaPool.spendOneUnit?_singleton { mana := .colorless } (.colored .green) {} rfl rfl rfl rfl]
    rfl
  rw [hfix]
  rfl

private theorem payUnits?_bearCost_colorless_and_green :
    ({ units := #[{ mana := .colorless }, { mana := .colored .green }] } : ManaPool).payUnits?
      concreteBearCard.manaCost =
      some (ManaPool.empty, #[{ mana := .colored .green }, { mana := .colorless }]) := by
  have hcost : concreteBearCard.manaCost = { symbols := #[.generic 1, .colored .green] } := rfl
  rw [hcost]
  unfold ManaPool.payUnits?
  simp only [show ({} : ManaSpend).spendColorAsAny.isColorless = true from rfl,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsl : ManaPool.snowAndLegendaryCounts #[ManaSymbol.generic 1, .colored .green] = (0, 0) := rfl
  have hflex : ManaPool.groupFlexibleSymbols { symbols := #[.generic 1, .colored .green] } = (#[], #[], 1) := rfl
  rw [hsl]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold ManaPool.payUnitsNormalNoSL?
  have hfix : ManaPool.payFixedPass #[ManaSymbol.generic 1, .colored .green] 0 {}
      { units := #[{ mana := .colorless }, { mana := .colored .green }] } #[] =
      some ({ units := #[{ mana := .colorless }] }, #[{ mana := .colored .green }]) := by
    unfold ManaPool.payFixedPass
    simp only [show (0 : Nat) < (#[ManaSymbol.generic 1, .colored .green]).size by decide, ↓reduceDIte]
    change ManaPool.payFixedPass #[ManaSymbol.generic 1, .colored .green] 1 {}
      { units := #[{ mana := .colorless }, { mana := .colored .green }] } #[] = _
    unfold ManaPool.payFixedPass
    simp only [show (1 : Nat) < (#[ManaSymbol.generic 1, .colored .green]).size by decide, ↓reduceDIte]
    change (match ({ units := #[{ mana := .colorless }, { mana := .colored .green }] } : ManaPool).spendOneUnit? (.colored .green) {} with
      | some (p', u) => ManaPool.payFixedPass #[ManaSymbol.generic 1, .colored .green] 2 {} p' #[u]
      | none => none) = _
    rw [ManaPool.spendOneUnit?_pair_second .colorless (.colored .green) (by decide)]
    dsimp only
    unfold ManaPool.payFixedPass
    simp
  rw [hfix]
  simp only [hflex, Array.isEmpty_empty, Bool.and_self, ↓reduceIte, bind, Option.bind,
    ManaPool.payGenericPass]
  rw [ManaPool.spendAnyUnit?_singleton { mana := .colorless } { forGeneric := true } rfl rfl rfl rfl]
  rfl

/-- Concrete CR 106.1 spell-payment witness: Adding `{C}` alone leaves `{1}{G}`
(Grizzly Bears) unpayable; adding `{G}` makes `{1}{G}` payable, `Game.payCost`
succeeds for the spell cast (`isSpellCast := true`), and applying the emitted
`PlayerEvent.manaSpent` empties Alice's mana pool (`total = 0`). -/
theorem concrete_cast_spell_spends_mana_witness :
    let p0 : PlayerId := ⟨0⟩
    let cost := concreteBearCard.manaCost
    let gC := concreteManaBaseGame.applyRulesEvent (.player (.manaAdded p0 #[{ mana := .colorless }]))
    let gBoth := gC.applyRulesEvent (.player (.manaAdded p0 #[{ mana := .colored .green }]))
    let spent : Array ManaUnit := #[{ mana := .colored .green }, { mana := .colorless }]
    let gAfterSpend := gBoth.applyRulesEvent (.player (.manaSpent p0 spent (some ⟨2⟩)))
    concreteManaBaseGame.canPayCostNow p0 cost = false ∧
    gC.canPayCostNow p0 cost = false ∧
    gBoth.canPayCostNow p0 cost = true ∧
    ((gBoth.findPlayer? p0).map (fun pl => (pl.manaPool.green, pl.manaPool.colorless, pl.manaPool.total))) =
      some (1, 1, 2) ∧
    (∃ gPaid : Game,
      gBoth.payCost p0 cost {} (forObject := some ⟨2⟩) (isSpellCast := true) = .ok gPaid) ∧
    ((gAfterSpend.findPlayer? p0).map (·.manaPool.total)) = some 0 := by
  dsimp only
  let p0 : PlayerId := ⟨0⟩
  let cost := concreteBearCard.manaCost
  let gC := concreteManaBaseGame.applyRulesEvent (.player (.manaAdded p0 #[{ mana := .colorless }]))
  let gBoth := gC.applyRulesEvent (.player (.manaAdded p0 #[{ mana := .colored .green }]))
  let spent : Array ManaUnit := #[{ mana := .colored .green }, { mana := .colorless }]
  let gAfterSpend := gBoth.applyRulesEvent (.player (.manaSpent p0 spent (some ⟨2⟩)))
  have h0 : p0.idx < concreteManaBaseGame.players.size := by decide
  rcases applyRulesEvent_manaAdded_pool concreteManaBaseGame p0 #[{ mana := .colorless }] h0 with ⟨hC, hpC⟩
  rcases applyRulesEvent_manaAdded_pool gC p0 #[{ mana := .colored .green }] hC with ⟨hB, hpB⟩
  rcases applyRulesEvent_manaSpent_pool gBoth p0 spent (some ⟨2⟩) hB with ⟨hA, hpA⟩
  have hpl0 : concreteManaBaseGame.findPlayer? p0 = some (concreteManaBaseGame.players[p0.idx]'h0) :=
    findPlayer?_eq_of_lt concreteManaBaseGame p0 h0
  have hplC : gC.findPlayer? p0 = some (gC.players[p0.idx]'hC) := findPlayer?_eq_of_lt gC p0 hC
  have hplB : gBoth.findPlayer? p0 = some (gBoth.players[p0.idx]'hB) := findPlayer?_eq_of_lt gBoth p0 hB
  have hplA : gAfterSpend.findPlayer? p0 = some (gAfterSpend.players[p0.idx]'hA) :=
    findPlayer?_eq_of_lt gAfterSpend p0 hA
  have heff0 : concreteManaBaseGame.activeEffects = #[] := rfl
  have hidx0 : concreteManaBaseGame.stateIndex = {} := rfl
  have hobjs0 : concreteManaBaseGame.objects = #[concreteBearObj] := rfl
  have hbf0 : concreteManaBaseGame.battlefieldAndEmblems = #[] :=
    battlefieldAndEmblems_eq_empty_of_concreteBear concreteManaBaseGame hidx0 hobjs0
  have heffC : gC.activeEffects = #[] :=
    (applyRulesEvent_manaAdded_activeEffects concreteManaBaseGame p0 _).trans heff0
  have hidxC : gC.stateIndex = {} :=
    (applyRulesEvent_manaAdded_stateIndex concreteManaBaseGame p0 _).trans hidx0
  have hobjsC : gC.objects = #[concreteBearObj] :=
    (applyRulesEvent_manaAdded_objects concreteManaBaseGame p0 _).trans hobjs0
  have hbfC : gC.battlefieldAndEmblems = #[] :=
    battlefieldAndEmblems_eq_empty_of_concreteBear gC hidxC hobjsC
  have heffB : gBoth.activeEffects = #[] :=
    (applyRulesEvent_manaAdded_activeEffects gC p0 _).trans heffC
  have hidxB : gBoth.stateIndex = {} :=
    (applyRulesEvent_manaAdded_stateIndex gC p0 _).trans hidxC
  have hobjsB : gBoth.objects = #[concreteBearObj] :=
    (applyRulesEvent_manaAdded_objects gC p0 _).trans hobjsC
  have hbfB : gBoth.battlefieldAndEmblems = #[] :=
    battlefieldAndEmblems_eq_empty_of_concreteBear gBoth hidxB hobjsB
  have hsp0 : concreteManaBaseGame.withSpendAsAnyColor p0 {} none = {} :=
    withSpendAsAnyColor_eq_self_of_no_effects concreteManaBaseGame p0 {} none heff0 hbf0
  have hspC : gC.withSpendAsAnyColor p0 {} none = {} :=
    withSpendAsAnyColor_eq_self_of_no_effects gC p0 {} none heffC hbfC
  have hspB : gBoth.withSpendAsAnyColor p0 {} none = {} :=
    withSpendAsAnyColor_eq_self_of_no_effects gBoth p0 {} none heffB hbfB
  have hpool0 : (concreteManaBaseGame.players[p0.idx]'h0).manaPool = ManaPool.empty := rfl
  have hpoolC : (gC.players[p0.idx]'hC).manaPool = { units := #[{ mana := .colorless }] } := by
    rw [hpC, hpool0]; rfl
  have hpoolB : (gBoth.players[p0.idx]'hB).manaPool =
      { units := #[{ mana := .colorless }, { mana := .colored .green }] } := by
    rw [hpB, hpoolC]; rfl
  have hpoolA : (gAfterSpend.players[p0.idx]'hA).manaPool = ManaPool.empty := by
    rw [hpA, hpoolB]
    dsimp only [spent]
    unfold ManaPool.removeUnits
    rw [← Array.foldl_toList]
    have hneq : (({ mana := ManaType.colorless } : ManaUnit) == { mana := .colored .green }) = false := by decide
    have hgg : (({ mana := ManaType.colored .green } : ManaUnit) == { mana := .colored .green }) = true := by decide
    have hcc : (({ mana := ManaType.colorless } : ManaUnit) == { mana := .colorless }) = true := by decide
    dsimp only
    simp only [List.foldl_cons, List.foldl_nil, ManaPool.removeUnit,
      ManaPool.eraseFirst?_pair, hneq, hgg, Bool.false_eq_true, ↓reduceIte,
      ManaPool.eraseFirst?_singleton, hcc]
    rfl
  have hpay0 : (concreteManaBaseGame.players[p0.idx]'h0).manaPool.payUnits? cost
      (concreteManaBaseGame.withSpendAsAnyColor p0 {} none) = none := by
    rw [hpool0, hsp0]; exact payUnits?_bearCost_empty
  have hpayC : (gC.players[p0.idx]'hC).manaPool.payUnits? cost
      (gC.withSpendAsAnyColor p0 {} none) = none := by
    rw [hpoolC, hspC]; exact payUnits?_bearCost_only_colorless
  have hpayB : (gBoth.players[p0.idx]'hB).manaPool.payUnits? cost
      (gBoth.withSpendAsAnyColor p0 {} none) =
      some (ManaPool.empty, #[{ mana := .colored .green }, { mana := .colorless }]) := by
    rw [hpoolB, hspB]; exact payUnits?_bearCost_colorless_and_green
  have hcan0 : concreteManaBaseGame.canPayCostNow p0 cost = false := by
    have h1 := canPayCostNow_iff_payCost_isOk concreteManaBaseGame p0 cost {} (some ⟨2⟩) none true
    rw [payCost_error_of_payUnits?_none concreteManaBaseGame p0 _ cost {} (some ⟨2⟩) none true hpl0 hpay0] at h1
    cases hc : concreteManaBaseGame.canPayCostNow p0 cost <;>
      simp [hc, Except.isOk, Except.toBool] at h1 ⊢
  have hcanC : gC.canPayCostNow p0 cost = false := by
    have h1 := canPayCostNow_iff_payCost_isOk gC p0 cost {} (some ⟨2⟩) none true
    rw [payCost_error_of_payUnits?_none gC p0 _ cost {} (some ⟨2⟩) none true hplC hpayC] at h1
    cases hc : gC.canPayCostNow p0 cost <;>
      simp [hc, Except.isOk, Except.toBool] at h1 ⊢
  have hokB := (payCost_ok_of_payUnits?_some gBoth p0 _ cost {} (some ⟨2⟩) none false true
    ManaPool.empty #[{ mana := .colored .green }, { mana := .colorless }] hplB hpayB).2.2
  have hcanB : gBoth.canPayCostNow p0 cost = true := by
    have h1 := canPayCostNow_iff_payCost_isOk gBoth p0 cost {} (some ⟨2⟩) none true
    rw [hokB] at h1
    exact h1.mpr rfl
  refine ⟨hcan0, hcanC, hcanB, ?_, ⟨_, hokB⟩, ?_⟩
  · rw [hplB]; simp only [Option.map_some, hpoolB]; rfl
  · rw [hplA]; simp only [Option.map_some, hpoolA]; rfl

/-- Concrete CR 106.1 / 106.1b ability-payment witness: An activated ability
costing `{C}` cannot be paid with `{G}` alone; adding `{C}` makes `{C}` payable,
`Game.payCost ... (isSpellCast := false)` succeeds for the ability, and applying
the emitted `PlayerEvent.manaSpent` empties Alice's pool (`total = 0`). -/
theorem concrete_activate_ability_spends_mana_witness :
    let p0 : PlayerId := ⟨0⟩
    let abCost : ManaCost := { symbols := #[.colorless] }
    let gGreen := concreteManaBaseGame.applyRulesEvent (.player (.manaAdded p0 #[{ mana := .colored .green }]))
    let gColorless := concreteManaBaseGame.applyRulesEvent (.player (.manaAdded p0 #[{ mana := .colorless }]))
    let gAfterSpend := gColorless.applyRulesEvent (.player (.manaSpent p0 #[{ mana := .colorless }] none))
    gGreen.canPayCostNow p0 abCost = false ∧
    gColorless.canPayCostNow p0 abCost = true ∧
    (∃ gPaid : Game,
      gColorless.payCost p0 abCost {} (forSource? := some ⟨3⟩) (isSpellCast := false) = .ok gPaid) ∧
    ((gAfterSpend.findPlayer? p0).map (·.manaPool.total)) = some 0 := by
  dsimp only
  let p0 : PlayerId := ⟨0⟩
  let abCost : ManaCost := { symbols := #[.colorless] }
  let gGreen := concreteManaBaseGame.applyRulesEvent (.player (.manaAdded p0 #[{ mana := .colored .green }]))
  let gColorless := concreteManaBaseGame.applyRulesEvent (.player (.manaAdded p0 #[{ mana := .colorless }]))
  let gAfterSpend := gColorless.applyRulesEvent (.player (.manaSpent p0 #[{ mana := .colorless }] none))
  have h0 : p0.idx < concreteManaBaseGame.players.size := by decide
  rcases applyRulesEvent_manaAdded_pool concreteManaBaseGame p0 #[{ mana := .colored .green }] h0 with ⟨hG, hpG⟩
  rcases applyRulesEvent_manaAdded_pool concreteManaBaseGame p0 #[{ mana := .colorless }] h0 with ⟨hC, hpC⟩
  rcases applyRulesEvent_manaSpent_pool gColorless p0 #[{ mana := .colorless }] none hC with ⟨hA, hpA⟩
  have hplG : gGreen.findPlayer? p0 = some (gGreen.players[p0.idx]'hG) := findPlayer?_eq_of_lt gGreen p0 hG
  have hplC : gColorless.findPlayer? p0 = some (gColorless.players[p0.idx]'hC) :=
    findPlayer?_eq_of_lt gColorless p0 hC
  have hplA : gAfterSpend.findPlayer? p0 = some (gAfterSpend.players[p0.idx]'hA) :=
    findPlayer?_eq_of_lt gAfterSpend p0 hA
  have heff0 : concreteManaBaseGame.activeEffects = #[] := rfl
  have hidx0 : concreteManaBaseGame.stateIndex = {} := rfl
  have hobjs0 : concreteManaBaseGame.objects = #[concreteBearObj] := rfl
  have heffG : gGreen.activeEffects = #[] :=
    (applyRulesEvent_manaAdded_activeEffects concreteManaBaseGame p0 _).trans heff0
  have hidxG : gGreen.stateIndex = {} :=
    (applyRulesEvent_manaAdded_stateIndex concreteManaBaseGame p0 _).trans hidx0
  have hobjsG : gGreen.objects = #[concreteBearObj] :=
    (applyRulesEvent_manaAdded_objects concreteManaBaseGame p0 _).trans hobjs0
  have hbfG : gGreen.battlefieldAndEmblems = #[] :=
    battlefieldAndEmblems_eq_empty_of_concreteBear gGreen hidxG hobjsG
  have heffC : gColorless.activeEffects = #[] :=
    (applyRulesEvent_manaAdded_activeEffects concreteManaBaseGame p0 _).trans heff0
  have hidxC : gColorless.stateIndex = {} :=
    (applyRulesEvent_manaAdded_stateIndex concreteManaBaseGame p0 _).trans hidx0
  have hobjsC : gColorless.objects = #[concreteBearObj] :=
    (applyRulesEvent_manaAdded_objects concreteManaBaseGame p0 _).trans hobjs0
  have hbfC : gColorless.battlefieldAndEmblems = #[] :=
    battlefieldAndEmblems_eq_empty_of_concreteBear gColorless hidxC hobjsC
  have hspG : gGreen.withSpendAsAnyColor p0 {} none = {} :=
    withSpendAsAnyColor_eq_self_of_no_effects gGreen p0 {} none heffG hbfG
  have hspC : gColorless.withSpendAsAnyColor p0 {} none = {} :=
    withSpendAsAnyColor_eq_self_of_no_effects gColorless p0 {} none heffC hbfC
  have hspC3 : gColorless.withSpendAsAnyColor p0 {} (some ⟨3⟩) = {} :=
    withSpendAsAnyColor_eq_self_of_no_effects gColorless p0 {} (some ⟨3⟩) heffC hbfC
  have hpool0 : (concreteManaBaseGame.players[p0.idx]'h0).manaPool = ManaPool.empty := rfl
  have hpoolG : (gGreen.players[p0.idx]'hG).manaPool = ManaPool.empty.add (.colored .green) 1 := by
    rw [hpG, hpool0]; rfl
  have hpoolC : (gColorless.players[p0.idx]'hC).manaPool = ManaPool.empty.add .colorless 1 := by
    rw [hpC, hpool0]; rfl
  have hpoolA : (gAfterSpend.players[p0.idx]'hA).manaPool = ManaPool.empty := by
    rw [hpA, hpoolC, ManaPool.empty_add_one_eq]
    unfold ManaPool.removeUnits
    rw [← Array.foldl_toList]
    have hcc : (({ mana := ManaType.colorless } : ManaUnit) == { mana := .colorless }) = true := by decide
    dsimp only
    simp only [List.foldl_cons, List.foldl_nil, ManaPool.removeUnit,
      ManaPool.eraseFirst?_singleton, hcc, ↓reduceIte]
    rfl
  have hpayG : (gGreen.players[p0.idx]'hG).manaPool.payUnits? abCost
      (gGreen.withSpendAsAnyColor p0 {} none) = none := by
    rw [hpoolG, hspG]; exact ManaPool.payUnits?_colorless_single_colored_none .green
  have hpayC : (gColorless.players[p0.idx]'hC).manaPool.payUnits? abCost
      (gColorless.withSpendAsAnyColor p0 {} none) =
      some (ManaPool.empty, #[{ mana := .colorless }]) := by
    rw [hpoolC, hspC]; exact ManaPool.payUnits?_colorless_single_same
  have hpayC3 : (gColorless.players[p0.idx]'hC).manaPool.payUnits? abCost
      (gColorless.withSpendAsAnyColor p0 {} (some ⟨3⟩)) =
      some (ManaPool.empty, #[{ mana := .colorless }]) := by
    rw [hpoolC, hspC3]; exact ManaPool.payUnits?_colorless_single_same
  have hcanG : gGreen.canPayCostNow p0 abCost = false := by
    have h1 := canPayCostNow_iff_payCost_isOk gGreen p0 abCost {} none none false
    rw [payCost_error_of_payUnits?_none gGreen p0 _ abCost {} none none false hplG hpayG] at h1
    cases hc : gGreen.canPayCostNow p0 abCost <;>
      simp [hc, Except.isOk, Except.toBool] at h1 ⊢
  have hokC0 := (payCost_ok_of_payUnits?_some gColorless p0 _ abCost {} none none false false
    ManaPool.empty #[{ mana := .colorless }] hplC hpayC).2.2
  have hcanC : gColorless.canPayCostNow p0 abCost = true := by
    have h1 := canPayCostNow_iff_payCost_isOk gColorless p0 abCost {} none none false
    rw [hokC0] at h1
    exact h1.mpr rfl
  have hokC3 := (payCost_ok_of_payUnits?_some gColorless p0 _ abCost {} none (some ⟨3⟩) false false
    ManaPool.empty #[{ mana := .colorless }] hplC hpayC3).2.2
  refine ⟨hcanG, hcanC, ⟨_, hokC3⟩, ?_⟩
  rw [hplA]; simp only [Option.map_some, hpoolA]; rfl

private def concreteBearProposal : ProposedSpell :=
  { caster := ⟨0⟩, spellId := ⟨2⟩, original := concreteBearObj,
    kind := .spell, cost := ManaCost.ofColor .green }

private def concreteProposedSpellGame : Game :=
  { concreteManaBaseGame with
    pending := .activateManaAbilities ⟨0⟩
    proposedSpell := some concreteBearProposal }

/-- Concrete CR 106.1 / 601.2h / 734.1 proposal-reversal witness: When Alice
attempts `.pay` via `Game.applyActionFor` for a proposed `{G}` spell with an
empty mana pool, the engine reverses the proposed spell. -/
theorem concrete_proposed_spell_unpayable_reverses_witness :
    concreteProposedSpellGame.applyActionFor ⟨0⟩ .pay =
      concreteProposedSpellGame.reverseProposedSpell? (resumeContinuation := true) := by
  rw [applyActionFor_pay,
    pay_activateManaAbilities_eq_finishProposedSpell concreteProposedSpellGame ⟨0⟩ rfl]
  refine finishProposedSpell_spell_unpayable_reverses concreteProposedSpellGame
    concreteBearProposal rfl rfl rfl ?_
  have h0 : (⟨0⟩ : PlayerId).idx < concreteProposedSpellGame.players.size := by decide
  have hpl : concreteProposedSpellGame.findPlayer? ⟨0⟩ =
      some (concreteProposedSpellGame.players[0]'h0) :=
    findPlayer?_eq_of_lt concreteProposedSpellGame ⟨0⟩ h0
  have hpool : (concreteProposedSpellGame.players[0]'h0).manaPool = ManaPool.empty := rfl
  have hcan : ManaPool.empty.canPay (ManaCost.ofColor .green)
      (concreteProposedSpellGame.proposedManaSpend concreteBearProposal) = false := by
    simp [ManaPool.canPay, ManaPool.pay?, ManaPool.payUnits?_empty_ofColor_any_spend_none]
  change (concreteProposedSpellGame.findPlayer? ⟨0⟩).any
    (fun pl => pl.manaPool.canPay (ManaCost.ofColor .green)
      (concreteProposedSpellGame.proposedManaSpend concreteBearProposal)) = false
  simp [hpl, hpool, hcan]

private def concreteAbilityProposal : ProposedSpell :=
  { caster := ⟨0⟩, spellId := ⟨4⟩, original := concreteConduitObj,
    kind := .activatedAbility, sourceId := some ⟨3⟩,
    cost := { symbols := #[.colorless] } }

private def concreteProposedAbilityGame : Game :=
  { concreteManaBaseGame with
    pending := .activateManaAbilities ⟨0⟩
    proposedSpell := some concreteAbilityProposal }

/-- Concrete CR 106.1 / 106.1b / 602.2b / 734.1 proposal-reversal witness: When
Alice attempts `.pay` via `Game.applyActionFor` for a proposed activated ability
costing `{C}` with an empty mana pool, the engine reverses the activation. -/
theorem concrete_proposed_ability_unpayable_reverses_witness :
    concreteProposedAbilityGame.applyActionFor ⟨0⟩ .pay =
      concreteProposedAbilityGame.reverseProposedSpell? (resumeContinuation := true) := by
  rw [applyActionFor_pay,
    pay_activateManaAbilities_eq_finishProposedSpell concreteProposedAbilityGame ⟨0⟩ rfl]
  refine finishProposedSpell_ability_unpayable_reverses concreteProposedAbilityGame
    concreteAbilityProposal rfl rfl ?_
  have h0 : (⟨0⟩ : PlayerId).idx < concreteProposedAbilityGame.players.size := by decide
  have hpl : concreteProposedAbilityGame.findPlayer? ⟨0⟩ =
      some (concreteProposedAbilityGame.players[0]'h0) :=
    findPlayer?_eq_of_lt concreteProposedAbilityGame ⟨0⟩ h0
  have hpool : (concreteProposedAbilityGame.players[0]'h0).manaPool = ManaPool.empty := rfl
  have hcan : ManaPool.empty.canPay { symbols := #[.colorless] }
      (concreteProposedAbilityGame.proposedManaSpend concreteAbilityProposal) = false := by
    simp [ManaPool.canPay, ManaPool.pay?, ManaPool.payUnits?_empty_colorless_any_spend_none]
  change (concreteProposedAbilityGame.findPlayer? ⟨0⟩).any
    (fun pl => pl.manaPool.canPay { symbols := #[.colorless] }
      (concreteProposedAbilityGame.proposedManaSpend concreteAbilityProposal)) = false
  simp [hpl, hpool, hcan]

/-- Concrete CR 106.1a / 106.1b / 107.4h boundary witness:
- `{W}` alone cannot pay `{C}` under `spendAsAnyColor := true` (colorless is not a color);
- `{W}` alone CAN pay `{C}` under `spendAsAnyType := true` (colorless IS a type);
- non-snow `{W}` cannot pay `{S}` even under `spendAsAnyType := true` (snow is not a type);
- snow `{W}` CAN pay `{S}`. -/
theorem concrete_anyColor_vs_anyType_vs_snow_witness :
    (ManaPool.empty.add (.colored .white) 1).canPay { symbols := #[.colorless] }
      { spendAsAnyColor := true } = false ∧
    (ManaPool.empty.add (.colored .white) 1).canPay { symbols := #[.colorless] }
      { spendAsAnyType := true } = true ∧
    (ManaPool.empty.add (.colored .white) 1).canPay { symbols := #[.snow] }
      { spendAsAnyType := true } = false ∧
    ({ units := #[{ mana := .colored .white, fromSnow := true }] } : ManaPool).canPay
      { symbols := #[.snow] } = true := by
  refine ⟨?_, ManaPool.canPay_colorless_single_anyType (.colored .white),
    ManaPool.canPay_snow_single_nonsnow_anyType (.colored .white),
    ManaPool.canPay_snow_single_fromSnow (.colored .white)⟩
  have h := ManaPool.canPay_colorless_single_anyColor_iff (.colored .white)
  cases hc : (ManaPool.empty.add (.colored .white) 1).canPay { symbols := #[.colorless] }
      { spendAsAnyColor := true } with
  | false => rfl
  | true =>
    have hcontra := h.mp hc
    cases hcontra

end Game

end Mtg.Engine
