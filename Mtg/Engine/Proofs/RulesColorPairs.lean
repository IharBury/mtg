import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.Primitives

/-!
# CR 105.5 Color Pairs Formal Proofs (`Mtg.Engine.Proofs.RulesColorPairs`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 105.5**
(6 November 2026 Comprehensive Rules):

> **105.5.** If an effect refers to a color pair, it means exactly two of the
> five colors. There are ten color pairs: white and blue, white and black, blue
> and black, blue and red, black and red, black and green, red and green, red
> and white, green and white, and green and blue.

The suite is organized into seven sections:

1. **Core Color-Pair Domain, Exact Ten-Pair Enumeration & Partition Properties
   (`Color.lean`, CR 105.5 / 105.1 / 105.2a–c)**:
   - `ColorSet.colorPairs_eq`, `ColorSet.ofList_pair_comm`,
     `ColorSet.ofList_pair_contains_iff`, `ColorSet.ofList_pair_isColorPair_iff`,
     `ColorSet.ofList_pair_self_eq_singleton`,
     `ColorSet.ofList_pair_self_not_isColorPair`,
     `ColorSet.isColorPair_iff_exists_distinct_pair`,
     `ColorSet.isColorPair_iff_toList_length_two`,
     `ColorSet.isColorPair_iff_exact_two`,
     `ColorSet.isColorPair_implies_multicolored`,
     `ColorSet.isColorPair_implies_not_colorless`,
     `ColorSet.isColorPair_implies_not_monocolored`,
     `ColorSet.not_isColorPair_of_count_ne_two`,
     `ColorSet.empty_not_isColorPair`, `ColorSet.singleton_not_isColorPair`,
     `ColorSet.allColors_not_isColorPair`, `ColorSet.cr105_5_ten_pairs`,
     `ColorSet.cr105_5_ten_pairs_length`, `ColorSet.cr105_5_ten_pairs_nodup`,
     `ColorSet.mem_cr105_5_ten_pairs_iff`,
     `ColorSet.cr105_5_ten_pairs_equiv_colorPairs`,
     `ColorSet.isColorPair_iff_one_of_ten`,
     `ColorSet.colorPair_toList_distinct`,
     `ColorSet.isColorPair_nodup_length_le_ten`.

2. **Mana Costs, Hybrid Symbols & Layer-3 Text Changes on Color Pairs
   (`Mana.lean`, `Card/Primitives.lean`, CR 105.5 / 202.2 / 612.2 / 613.1c)**:
   - `ManaSymbol.colorContribution_hybrid_isColorPair_iff`,
     `ManaCost.colors_ofColors_pair_isColorPair_iff`,
     `ManaCost.colors_ofColor_not_isColorPair`,
     `ManaCost.colors_empty_not_isColorPair`,
     `ManaCost.colors_zero_not_isColorPair`,
     `ManaCost.colors_ofColors_all_not_isColorPair`,
     `ColorSet.applyTextChanges_replaceCreatureType_preserves_isColorPair`,
     `ColorSet.applyTextChanges_replaceColorWord_preserves_isColorPair_of_disjoint`,
     `ColorSet.applyTextChanges_replaceColorWord_collapses_pair`,
     `ColorSet.applyTextChanges_empty_not_isColorPair`.

3. **Color-Pair AST, Traversal & Layer-3 Text-Change Invariance
   (`Card/Expr.lean`, `Card/AbilityTypes.lean`, `Card/AstFold.lean`,
   `Card/AstTransform.lean`, CR 105.5 / 612.2 / 613.1c)**:
   - `ObjectPred.applyTextChanges_empty_colorCount_eq_two`,
     `ValueExpr.applyTextChanges_empty_distinctExactTwoColorPairs`,
     `ValueExpr.applyTextChanges_empty_chosenColorsMatchingCount`,
     `StaticReplacementSpec.applyTextChanges_empty_asEntersChoose_twoColors`,
     `InspectAction.applyTextChanges_takeOnePerExactColorPair`,
     `ExprTransform.mapObjectPred_colorCount_eq_two`,
     `ExprTransform.mapValueExpr_distinctExactTwoColorPairs`,
     `ExprTransform.mapValueExpr_chosenColorsMatchingCount`,
     `AstTransform.id_mapInspectAction_takeOnePerExactColorPair`,
     `ExprTransform.id_mapValueExpr_distinctExactTwoColorPairs`,
     `ExprTransform.id_mapValueExpr_chosenColorsMatchingCount`.

4. **Runtime Expression & Layer-4 Color-Pair Evaluation
   (`Layers/EvalExprCore.lean`, `Layers/Layer4.lean`, CR 105.5 / 105.2 / 608.2h /
   708.2a)**:
   - `EvalExpr.evalObjectPredWith_colorCount_eq_two`,
     `EvalExpr.evalObjectPredWith_colorCount_eq_two_false_of_not_pair`,
     `Game.evalObjPredL4With_colorCount_eq_two`,
     `EvalExpr.distinctColorPairsOfViews`,
     `EvalExpr.evalValueFromObjViews_distinctExactTwoColorPairs`,
     `EvalExpr.evalValueWith_distinctExactTwoColorPairs`,
     `EvalExpr.distinctColorPairsOfViews_nodup`,
     `EvalExpr.distinctColorPairsOfViews_mem_iff`,
     `EvalExpr.distinctColorPairsOfViews_all_isColorPair`,
     `EvalExpr.distinctColorPairsOfViews_size_le_ten`,
     `EvalExpr.evalValueWith_distinctExactTwoColorPairs_bounds`,
     `EvalExpr.distinctColorPairsOfViews_eq_zero_of_no_pair`,
     `EvalExpr.distinctColorPairsOfViews_dedup_same_pair`,
     `EvalExpr.distinctColorPairsOfViews_all_ten_eq_ten`,
     `EvalExpr.evalValueFromObjViews_chosenColorsMatchingCount_colorless_zero`,
     `EvalExpr.evalValueFromObjViews_chosenColorsMatchingCount_empty_views_zero`,
     `EvalExpr.evalValueFromObjViews_chosenColorsMatchingCount_pair`,
     `EvalExpr.evalValueFromObjViews_chosenColorsMatchingCount_pair_bounds`,
     `EvalExpr.evalValueFromObjViews_chosenColorsMatchingCount_pair_eq_two_iff`,
     `EvalExpr.evalValueFromObjViews_chosenColorsMatchingCount_pair_colorless_zero`.

5. **Runtime Ten-Pair Selection (`allTenColorPairs`,
   `finishRevealUntilAction` / `execInspectTopCards` / `execInspectLibrary` /
   `execPlayer (.inspectLibrary ...)`, `stepTakeOnePerExactColorPair`,
   `answerChooseObjects` / `answerResolutionChoice` / `applyActionFor` —
   *Niv-Mizzet Reborn*, CR 105.5)**:
   - `Game.allTenColorPairs_size`, `Game.allTenColorPairs_distinct_colors`,
     `Game.allTenColorPairs_all_isColorPair`,
     `Game.allTenColorPairs_map_ofList_eq_colorPairs`,
     `Game.allTenColorPairs_toList_nodup`,
     `Game.mem_allTenColorPairs_iff_colorPair`,
     `Game.finishRevealUntilAction_takeOnePerExactColorPair`,
     `Game.execInspectTopCards_takeOnePerExactColorPair`,
     `Game.execInspectLibrary_topCards_takeOnePerExactColorPair`,
     `Game.execPlayer_inspectLibrary_topCards_takeOnePerExactColorPair`,
     `ColorSet.matchesExactColorPair`, `ColorSet.matchesExactColorPair_iff`,
     `ColorSet.matchesExactColorPair_isColorPair`,
     `ColorSet.matchesExactColorPair_unique_pair`,
     `ColorSet.matchesExactColorPair_false_of_not_isColorPair`,
     `Game.exactColorPairCands`, `Game.exactColorPairCands_mem_spec`,
     `Game.exactColorPairCands_empty_of_no_pair`,
     `Game.stepTakeOnePerExactColorPair_departed`,
     `Game.stepTakeOnePerExactColorPair_empty_noop`,
     `Game.stepTakeOnePerExactColorPair_head_prompt`,
     `Game.stepTakeOnePerExactColorPair_single_none_skips`,
     `Game.stepTakeOnePerExactColorPair_single_one_takes`,
     `Game.answerChooseObjects_takeOnePerExactColorPair_decline_error`,
     `Game.answerChooseObjects_takeOnePerExactColorPair_empty_error`,
     `Game.answerChooseObjects_takeOnePerExactColorPair_tooMany_error`,
     `Game.answerChooseObjects_takeOnePerExactColorPair_dup_error`,
     `Game.answerChooseObjects_takeOnePerExactColorPair_nonCandidate_error`,
     `Game.answerChooseObjects_takeOnePerExactColorPair_valid_ok`,
     `Game.answerResolutionChoice_takeOnePerExactColorPair_decline_error`,
     `Game.answerResolutionChoice_takeOnePerExactColorPair_valid_ok`,
     `Game.applyActionFor_decline_takeOnePerExactColorPair_error`,
     `Game.applyActionFor_choosePermanents_takeOnePerExactColorPair_valid_ok`.

6. **As-Enters Two-Colors (`AsEntersChoiceKind.twoColors` /
   `ReplacementKind.asEntersChooseTwoColors`), Player-Facing
   `Pending.chooseReplacement` (`Action.chooseMode` / `Action.decline` /
   `Action.chooseReplacement` → `Game.chooseReplacement` → `runReplacementLoop`),
   Tier/Remap, Zone-Change Reset & Face-Down Masking (`EtbReplacements.lean`,
   `ReplacementLoop.lean`, `Decisions.lean`, `Actions.lean`,
   `ProposalReversal/Remap.lean`, `State/ZoneReducers.lean`,
   `Layers/Snapshot.lean`, CR 105.5 / 400.7 / 614.1c / 616.1e / 708.2a /
   734.1)**:
   - `Game.applyEtbCandidateChoice_asEntersChooseTwoColors_isColorPair`,
     `Game.asEntersTwoColorsSpecs`, `Game.asEntersTwoColorsChoices`,
     `Game.asEntersTwoColorsCandidates`, `Game.asEntersTwoColorsSpecs_map_id`,
     `Game.asEntersTwoColorsChoices_size`,
     `Game.asEntersTwoColorsChoices_getElem?_lt`,
     `Game.asEntersTwoColorsChoices_getElem?_ge`,
     `Game.asEntersTwoColorsChoices_contains_getElem`,
     `Game.asEntersTwoColorsChoices_not_contains_same_color`,
     `Game.collectEtbSelfInteractive_twoColors_eq_specs`,
     `Game.collectEtbSelfInteractive_twoColors_all_isColorPair`,
     `Game.collectEtbSelfInteractive_twoColors_alreadyChosen_noop`,
     `Game.collectEtbSelfInteractive_twoColors_alreadyApplied_noop`,
     `Game.classifyReplKind_asEntersChooseTwoColors`,
     `Game.selectNextReplacementStep_twoColors_no_order_needChoice`,
     `Game.selectNextReplacementStep_twoColors_with_order_chosen`,
     `Game.runReplacementLoop_twoColors_no_order_needChoice`,
     `Game.runReplacementLoop_twoColors_with_order_applies_colorPair`,
     `Game.resolveReplacementChoiceId_twoColors_valid`,
     `Game.resolveReplacementChoiceId_twoColors_not_offered_error`,
     `Game.chooseReplacement_twoColors_wrong_player_error`,
     `Game.chooseReplacement_twoColors_not_offered_error`,
     `Game.chooseReplacement_twoColors_same_color_error`,
     `Game.chooseReplacement_twoColors_valid_ok`,
     `Game.chooseReplacement_twoColors_valid_idle_order`,
     `Game.applyActionFor_chooseMode_twoColors_lt_ten`,
     `Game.applyActionFor_chooseMode_twoColors_lt_ten_ok`,
     `Game.applyActionFor_chooseMode_twoColors_ge_ten_error`,
     `Game.applyActionFor_decline_twoColors_error`,
     `Game.applyActionFor_chooseReplacement_twoColors_not_offered_error`,
     `Game.applyActionFor_chooseReplacement_twoColors_same_color_error`,
     `Game.applyAction_chooseMode_twoColors_lt_ten_ok`,
     `Game.applyAction_chooseMode_twoColors_ge_ten_error`,
     `Game.applyAction_decline_twoColors_error`,
     `Game.applyAction_chooseReplacement_twoColors_not_offered_error`,
     `Game.applyActionFor_chooseMode_twoColors_applies_colorPair`,
     `Game.remapProposalRepKind_asEntersChooseTwoColors`,
     `Game.materializeMovedObject_battlefield_faceUp_chosenColors`,
     `Game.materializeMovedObject_battlefield_faceDown_chosenColors`,
     `Game.materializeMovedObject_nonBattlefield_chosenColors`,
     `Game.snapshot_chosenColors`.

7. **Concrete End-to-End Non-Vacuity Witnesses**:
   - `Game.concrete_distinctExactTwoColorPairs_witness`,
     `Game.concrete_stepTakeOnePerExactColorPair_witness`,
     `Game.concrete_chosenColorsMatchingCount_witness`,
     `Game.concrete_inspectLibrary_takeOnePerExactColorPair_witness`,
     `Game.concrete_asEntersTwoColors_chooseMode_witness`.
-/

namespace Mtg.Engine

/-! ### 1. Core Color-Pair Domain, Exact Ten-Pair Enumeration & Partition Properties (CR 105.5) -/

namespace ColorSet

/-- CR 105.5: Exact canonical enumeration of `ColorSet.colorPairs`. -/
theorem colorPairs_eq :
    ColorSet.colorPairs =
      [ ColorSet.ofList [.white, .blue],
        ColorSet.ofList [.white, .black],
        ColorSet.ofList [.white, .red],
        ColorSet.ofList [.white, .green],
        ColorSet.ofList [.blue, .black],
        ColorSet.ofList [.blue, .red],
        ColorSet.ofList [.blue, .green],
        ColorSet.ofList [.black, .red],
        ColorSet.ofList [.black, .green],
        ColorSet.ofList [.red, .green] ] := rfl

/-- CR 105.5: A color pair is an unordered combination of two colors (`{c1, c2} = {c2, c1}`). -/
theorem ofList_pair_comm (c1 c2 : Color) :
    ColorSet.ofList [c1, c2] = ColorSet.ofList [c2, c1] := by
  cases c1 <;> cases c2 <;> rfl

/-- CR 105.5: Membership characterization of `ColorSet.ofList [c1, c2]`. -/
theorem ofList_pair_contains_iff (c1 c2 d : Color) :
    (ColorSet.ofList [c1, c2]).contains d = (d == c1 || d == c2) := by
  cases c1 <;> cases c2 <;> cases d <;> rfl

/-- CR 105.5: `ColorSet.ofList [c1, c2]` is a color pair if and only if `c1` and
`c2` are two distinct colors. -/
theorem ofList_pair_isColorPair_iff (c1 c2 : Color) :
    (ColorSet.ofList [c1, c2]).isColorPair = true ↔ c1 ≠ c2 := by
  cases c1 <;> cases c2 <;> decide

/-- Pairing a color with itself produces the monocolored singleton set, not a color pair. -/
theorem ofList_pair_self_eq_singleton (c : Color) :
    ColorSet.ofList [c, c] = ColorSet.singleton c := by
  cases c <;> rfl

/-- CR 105.5: Pairing a color with itself is never a color pair. -/
theorem ofList_pair_self_not_isColorPair (c : Color) :
    (ColorSet.ofList [c, c]).isColorPair = false := by
  cases c <;> rfl

/-- CR 105.5: A `ColorSet` is a color pair iff it equals `ColorSet.ofList [c1, c2]`
for two distinct colors `c1 ≠ c2`. -/
theorem isColorPair_iff_exists_distinct_pair (s : ColorSet) :
    s.isColorPair = true ↔ ∃ c1 c2 : Color, c1 ≠ c2 ∧ s = ColorSet.ofList [c1, c2] := by
  constructor
  · intro h
    cases s with
    | mk w u b r g =>
      cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
        simp [isColorPair, count] at h
      · exact ⟨.red, .green, by decide, rfl⟩
      · exact ⟨.black, .green, by decide, rfl⟩
      · exact ⟨.black, .red, by decide, rfl⟩
      · exact ⟨.blue, .green, by decide, rfl⟩
      · exact ⟨.blue, .red, by decide, rfl⟩
      · exact ⟨.blue, .black, by decide, rfl⟩
      · exact ⟨.white, .green, by decide, rfl⟩
      · exact ⟨.white, .red, by decide, rfl⟩
      · exact ⟨.white, .black, by decide, rfl⟩
      · exact ⟨.white, .blue, by decide, rfl⟩
  · rintro ⟨c1, c2, hne, rfl⟩
    exact (ofList_pair_isColorPair_iff c1 c2).mpr hne

/-- CR 105.5: `s.isColorPair = true` iff `s.toList` has length 2. -/
theorem isColorPair_iff_toList_length_two (s : ColorSet) :
    s.isColorPair = true ↔ s.toList.length = 2 := by
  rw [isColorPair_iff, toList_length]

/-- CR 105.5: "exactly two of the five colors" — `s.isColorPair = true` iff there
exist two distinct colors `c1 ≠ c2` contained in `s` and no other color is in `s`. -/
theorem isColorPair_iff_exact_two (s : ColorSet) :
    s.isColorPair = true ↔
      ∃ c1 c2 : Color, c1 ≠ c2 ∧
        s.contains c1 = true ∧ s.contains c2 = true ∧
        ∀ c : Color, s.contains c = true → c = c1 ∨ c = c2 := by
  rw [isColorPair_iff_exists_distinct_pair]
  constructor
  · rintro ⟨c1, c2, hne, rfl⟩
    refine ⟨c1, c2, hne, ?_, ?_, ?_⟩
    · rw [ofList_pair_contains_iff]; simp
    · rw [ofList_pair_contains_iff]; simp
    · intro c hc
      rw [ofList_pair_contains_iff] at hc
      simpa using hc
  · rintro ⟨c1, c2, hne, hc1, hc2, honly⟩
    refine ⟨c1, c2, hne, ?_⟩
    cases s with
    | mk w u b r g =>
      have ext : ∀ d : Color, (ColorSet.mk w u b r g).contains d = (ColorSet.ofList [c1, c2]).contains d := by
        intro d
        rw [ofList_pair_contains_iff]
        cases hd : (ColorSet.mk w u b r g).contains d with
        | true =>
          rcases honly d hd with rfl | rfl <;> simp
        | false =>
          symm
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          constructor
          · intro heq; subst heq; simp [hc1] at hd
          · intro heq; subst heq; simp [hc2] at hd
      have hw := ext .white
      have hu := ext .blue
      have hb := ext .black
      have hr := ext .red
      have hg := ext .green
      cases c1 <;> cases c2 <;> simp_all [contains, ofList, insert, empty]

/-- CR 105.5 / 105.2b: Every color pair is multicolored (`count = 2 ≥ 2`). -/
theorem isColorPair_implies_multicolored (s : ColorSet) (h : s.isColorPair = true) :
    s.isMulticolored = true := by
  rw [isMulticolored_iff]
  have hc := (isColorPair_iff s).mp h
  omega

/-- CR 105.5 / 105.2c: No color pair is colorless. -/
theorem isColorPair_implies_not_colorless (s : ColorSet) (h : s.isColorPair = true) :
    s.isColorless = false := by
  have hc := (isColorPair_iff s).mp h
  simp [isColorless, hc]

/-- CR 105.5 / 105.2a: No color pair is monocolored. -/
theorem isColorPair_implies_not_monocolored (s : ColorSet) (h : s.isColorPair = true) :
    s.isMonocolored = false := by
  have hc := (isColorPair_iff s).mp h
  simp [isMonocolored, hc]

/-- CR 105.5: Any `ColorSet` whose color count is not 2 (0, 1, 3, 4, or 5 colors)
is not a color pair. -/
theorem not_isColorPair_of_count_ne_two (s : ColorSet) (hne : s.count ≠ 2) :
    s.isColorPair = false := by
  simp [isColorPair, hne]

/-- CR 105.5: Colorless (`ColorSet.empty`) is not a color pair. -/
theorem empty_not_isColorPair : ColorSet.empty.isColorPair = false := rfl

/-- CR 105.5: No monocolored `ColorSet.singleton c` is a color pair. -/
theorem singleton_not_isColorPair (c : Color) : (ColorSet.singleton c).isColorPair = false := by
  cases c <;> rfl

/-- CR 105.5: The five-color set is not a color pair (`count = 5 ≠ 2`). -/
theorem allColors_not_isColorPair : (ColorSet.ofList Color.all).isColorPair = false := rfl

/-- CR 105.5: The ten color pairs listed in the exact textual order of CR 105.5:
white and blue, white and black, blue and black, blue and red, black and red,
black and green, red and green, red and white, green and white, and green and blue. -/
def cr105_5_ten_pairs : List ColorSet :=
  [ ColorSet.ofList [.white, .blue],
    ColorSet.ofList [.white, .black],
    ColorSet.ofList [.blue, .black],
    ColorSet.ofList [.blue, .red],
    ColorSet.ofList [.black, .red],
    ColorSet.ofList [.black, .green],
    ColorSet.ofList [.red, .green],
    ColorSet.ofList [.red, .white],
    ColorSet.ofList [.green, .white],
    ColorSet.ofList [.green, .blue] ]

/-- CR 105.5: There are ten color pairs. -/
theorem cr105_5_ten_pairs_length : cr105_5_ten_pairs.length = 10 := rfl

/-- CR 105.5: The ten color pairs listed in CR 105.5 are pairwise distinct. -/
theorem cr105_5_ten_pairs_nodup : cr105_5_ten_pairs.Nodup := by
  decide

/-- CR 105.5: Membership in `cr105_5_ten_pairs` coincides exactly with `isColorPair`. -/
theorem mem_cr105_5_ten_pairs_iff (s : ColorSet) :
    s ∈ cr105_5_ten_pairs ↔ s.isColorPair = true := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
      simp [cr105_5_ten_pairs, ofList, insert, empty, isColorPair, count]

/-- CR 105.5: `cr105_5_ten_pairs` and `ColorSet.colorPairs` represent the exact
same ten color pairs. -/
theorem cr105_5_ten_pairs_equiv_colorPairs (s : ColorSet) :
    s ∈ cr105_5_ten_pairs ↔ s ∈ ColorSet.colorPairs := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
      simp [cr105_5_ten_pairs, colorPairs, colorPairs.pairs, Color.all, ofList, insert, empty]

/-- CR 105.5: Exhaustive disjunction — a `ColorSet` is a color pair iff it is one
of the ten CR 105.5 pairs. -/
theorem isColorPair_iff_one_of_ten (s : ColorSet) :
    s.isColorPair = true ↔
      s = ColorSet.ofList [.white, .blue] ∨
      s = ColorSet.ofList [.white, .black] ∨
      s = ColorSet.ofList [.blue, .black] ∨
      s = ColorSet.ofList [.blue, .red] ∨
      s = ColorSet.ofList [.black, .red] ∨
      s = ColorSet.ofList [.black, .green] ∨
      s = ColorSet.ofList [.red, .green] ∨
      s = ColorSet.ofList [.red, .white] ∨
      s = ColorSet.ofList [.green, .white] ∨
      s = ColorSet.ofList [.green, .blue] := by
  rw [← mem_cr105_5_ten_pairs_iff]
  simp [cr105_5_ten_pairs]

/-- CR 105.5: Every color pair's canonical `toList` consists of two distinct colors
reconstructing the pair via `ColorSet.ofList`. -/
theorem colorPair_toList_distinct (s : ColorSet) (h : s.isColorPair = true) :
    ∃ c1 c2 : Color, c1 ≠ c2 ∧ s.toList = [c1, c2] ∧ s = ColorSet.ofList [c1, c2] := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
      simp [isColorPair, count] at h
    · exact ⟨.red, .green, by decide, rfl, rfl⟩
    · exact ⟨.black, .green, by decide, rfl, rfl⟩
    · exact ⟨.black, .red, by decide, rfl, rfl⟩
    · exact ⟨.blue, .green, by decide, rfl, rfl⟩
    · exact ⟨.blue, .red, by decide, rfl, rfl⟩
    · exact ⟨.blue, .black, by decide, rfl, rfl⟩
    · exact ⟨.white, .green, by decide, rfl, rfl⟩
    · exact ⟨.white, .red, by decide, rfl, rfl⟩
    · exact ⟨.white, .black, by decide, rfl, rfl⟩
    · exact ⟨.white, .blue, by decide, rfl, rfl⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, ys, hnodup, hsub => by
    have hnotmem : x ∉ rest := (List.nodup_cons.mp hnodup).1
    have hrestNodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hxmem : x ∈ ys := hsub x (by simp)
    have hsubErase : ∀ z ∈ rest, z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun h => hnotmem (h ▸ hz)
      have hzmem : z ∈ ys := hsub z (by simp [hz])
      exact (List.mem_erase_of_ne hne).mpr hzmem
    have ih := nodup_length_le_of_subset rest (ys.erase x) hrestNodup hsubErase
    have heraseLen : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hxmem]
      have hpos : 0 < ys.length := List.length_pos_of_mem hxmem
      omega
    simp only [List.length_cons]
    omega

/-- CR 105.5: Any duplicate-free list of color pairs has length at most 10 (since
there are exactly ten color pairs). -/
theorem isColorPair_nodup_length_le_ten (xs : List ColorSet)
    (hnodup : xs.Nodup) (hpairs : ∀ s ∈ xs, s.isColorPair = true) :
    xs.length ≤ 10 := by
  have hsub : ∀ s ∈ xs, s ∈ cr105_5_ten_pairs := fun s hs =>
    (mem_cr105_5_ten_pairs_iff s).mpr (hpairs s hs)
  have hle := nodup_length_le_of_subset xs cr105_5_ten_pairs hnodup hsub
  simpa [cr105_5_ten_pairs_length] using hle

end ColorSet

/-! ### 2. Mana Costs, Hybrid Symbols & Layer-3 Text Changes on Color Pairs (CR 105.5 / 202.2 / 612.2 / 613.1c) -/

/-- CR 105.5 / 107.4e / 202.2: A two-color hybrid mana symbol `{a/b}` contributes
a color pair iff `a` and `b` are distinct colors. -/
theorem ManaSymbol.colorContribution_hybrid_isColorPair_iff (a b : Color) :
    (ManaSymbol.hybrid a b).colorContribution.isColorPair = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- CR 105.5 / 202.2: A mana cost consisting of two colored mana symbols `[a, b]`
yields a color pair iff `a ≠ b`. -/
theorem ManaCost.colors_ofColors_pair_isColorPair_iff (a b : Color) :
    (ManaCost.ofColors [a, b]).colors.isColorPair = true ↔ a ≠ b := by
  cases a <;> cases b <;>
    simp [ManaCost.colors, ManaCost.ofColors, ManaSymbol.colorContribution,
      ColorSet.union, ColorSet.singleton, ColorSet.empty, ColorSet.isColorPair, ColorSet.count]

/-- CR 105.5 / 202.2: A monocolored mana cost is not a color pair. -/
theorem ManaCost.colors_ofColor_not_isColorPair (c : Color) :
    (ManaCost.ofColor c).colors.isColorPair = false := by
  cases c <;> rfl

/-- CR 105.5 / 202.1b / 202.2: An absent mana cost (`ManaCost.empty`) is colorless,
not a color pair. -/
theorem ManaCost.colors_empty_not_isColorPair :
    ManaCost.empty.colors.isColorPair = false := rfl

/-- CR 105.5 / 202.2: A zero mana cost (`{0}`) is colorless, not a color pair. -/
theorem ManaCost.colors_zero_not_isColorPair :
    ManaCost.zero.colors.isColorPair = false := rfl

/-- CR 105.5 / 202.2: A five-color mana cost (`{W}{U}{B}{R}{G}`, e.g. *Niv-Mizzet Reborn*)
has five colors and is not a color pair. -/
theorem ManaCost.colors_ofColors_all_not_isColorPair :
    (ManaCost.ofColors Color.all).colors.isColorPair = false := by
  simp [ManaCost.colors, ManaCost.ofColors, Color.all, ManaSymbol.colorContribution,
    ColorSet.union, ColorSet.singleton, ColorSet.empty, ColorSet.isColorPair, ColorSet.count]

private theorem applyColor_singleton_replaceCreatureType (fromS toS : CardSubtype) (c : Color) :
    TextChange.applyColor #[.replaceCreatureType fromS toS] c = c := by
  cases c <;> rfl

private theorem applyColor_singleton_replaceColorWord (fromC toC c : Color) :
    TextChange.applyColor #[.replaceColorWord fromC toC] c =
      if c == fromC then toC else c := by
  cases fromC <;> cases toC <;> cases c <;> decide

/-- CR 105.5 / 612.2 / 613.1c: Creature-type Layer-3 text changes preserve color-pair
membership identically. -/
theorem ColorSet.applyTextChanges_replaceCreatureType_preserves_isColorPair
    (fromS toS : CardSubtype) (s : ColorSet) :
    (HasTextChange.applyTextChanges #[.replaceCreatureType fromS toS] s).isColorPair = s.isColorPair := by
  change (if (#[TextChange.replaceCreatureType fromS toS]).isEmpty || s.isColorless then s
    else ColorSet.ofList (s.toList.map (TextChange.applyColor #[.replaceCreatureType fromS toS]))).isColorPair = _
  have hmap : s.toList.map (TextChange.applyColor #[.replaceCreatureType fromS toS]) = s.toList := by
    conv => rhs; rw [← List.map_id s.toList]
    exact List.map_congr_left (fun c _ => applyColor_singleton_replaceCreatureType fromS toS c)
  rw [hmap, ColorSet.ofList_toList]
  split <;> rfl

/-- CR 105.5 / 612.2 / 613.1c: Replacing color word `fromC` with a color `toC` not
already in color pair `s` preserves `isColorPair = true`. -/
theorem ColorSet.applyTextChanges_replaceColorWord_preserves_isColorPair_of_disjoint
    (fromC toC : Color) (s : ColorSet)
    (hpair : s.isColorPair = true) (hnot : s.contains toC = false) :
    (HasTextChange.applyTextChanges #[.replaceColorWord fromC toC] s).isColorPair = true := by
  have hnc : s.isColorless = false := ColorSet.isColorPair_implies_not_colorless s hpair
  change (if (#[TextChange.replaceColorWord fromC toC]).isEmpty || s.isColorless then s
    else ColorSet.ofList (s.toList.map (TextChange.applyColor #[.replaceColorWord fromC toC]))).isColorPair = true
  have hemp : (#[TextChange.replaceColorWord fromC toC]).isEmpty = false := rfl
  rw [hemp, hnc]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hmap : s.toList.map (TextChange.applyColor #[.replaceColorWord fromC toC]) =
      s.toList.map (fun c => if c == fromC then toC else c) :=
    List.map_congr_left (fun c _ => applyColor_singleton_replaceColorWord fromC toC c)
  rw [hmap]
  cases fromC <;> cases toC <;>
    cases s with
    | mk w u b r g =>
      cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
        first
        | (simp [ColorSet.isColorPair, ColorSet.count] at hpair; done)
        | (simp [ColorSet.contains] at hnot; done)
        | decide

/-- CR 105.5 / 612.2 / 613.1c: Replacing one color `c1` of a color pair `{c1, c2}`
with its partner `c2` collapses the color pair into the monocolored singleton `{c2}`
(`isColorPair = false`). -/
theorem ColorSet.applyTextChanges_replaceColorWord_collapses_pair
    (c1 c2 : Color) (hne : c1 ≠ c2) :
    HasTextChange.applyTextChanges #[.replaceColorWord c1 c2] (ColorSet.ofList [c1, c2]) =
      ColorSet.singleton c2 ∧
    (HasTextChange.applyTextChanges #[.replaceColorWord c1 c2] (ColorSet.ofList [c1, c2])).isColorPair = false := by
  have hpair : (ColorSet.ofList [c1, c2]).isColorPair = true :=
    (ColorSet.ofList_pair_isColorPair_iff c1 c2).mpr hne
  have hnc : (ColorSet.ofList [c1, c2]).isColorless = false :=
    ColorSet.isColorPair_implies_not_colorless _ hpair
  have hemp : (#[TextChange.replaceColorWord c1 c2]).isEmpty = false := rfl
  have hred :
      HasTextChange.applyTextChanges #[.replaceColorWord c1 c2] (ColorSet.ofList [c1, c2]) =
        ColorSet.singleton c2 := by
    change (if (#[TextChange.replaceColorWord c1 c2]).isEmpty || (ColorSet.ofList [c1, c2]).isColorless
      then ColorSet.ofList [c1, c2]
      else ColorSet.ofList ((ColorSet.ofList [c1, c2]).toList.map
        (TextChange.applyColor #[.replaceColorWord c1 c2]))) = ColorSet.singleton c2
    rw [hemp, hnc]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hmap : (ColorSet.ofList [c1, c2]).toList.map (TextChange.applyColor #[.replaceColorWord c1 c2]) =
        (ColorSet.ofList [c1, c2]).toList.map (fun c => if c == c1 then c2 else c) :=
      List.map_congr_left (fun c _ => applyColor_singleton_replaceColorWord c1 c2 c)
    rw [hmap]
    cases c1 <;> cases c2 <;> first | exact absurd rfl hne | decide
  exact ⟨hred, by rw [hred]; exact ColorSet.singleton_not_isColorPair c2⟩

/-- CR 105.5 / 612.2 / 613.1c: No Layer-3 text change turns colorless (`ColorSet.empty`)
into a color pair. -/
theorem ColorSet.applyTextChanges_empty_not_isColorPair (tcs : Array TextChange) :
    (HasTextChange.applyTextChanges tcs ColorSet.empty).isColorPair = false := by
  change (if tcs.isEmpty || ColorSet.empty.isColorless then ColorSet.empty
    else ColorSet.ofList (ColorSet.empty.toList.map (TextChange.applyColor tcs))).isColorPair = false
  simp [ColorSet.empty_isColorless, ColorSet.empty_not_isColorPair]

/-! ### 3. Color-Pair AST, Traversal & Layer-3 Text-Change Invariance (CR 105.5 / 612.2 / 613.1c) -/

/-- CR 105.5 / 612.2 / 613.1c: Empty Layer-3 text-change list preserves `"that's exactly two colors"`
(`ObjectPred.colorCount .eq 2`). -/
theorem ObjectPred.applyTextChanges_empty_colorCount_eq_two :
    HasTextChange.applyTextChanges #[] (ObjectPred.colorCount .eq 2) =
      ObjectPred.colorCount .eq 2 := rfl

/-- CR 105.5 / 612.2 / 613.1c: Empty Layer-3 text-change list preserves
`ValueExpr.distinctExactTwoColorPairs`. -/
theorem ValueExpr.applyTextChanges_empty_distinctExactTwoColorPairs (objs : ObjectExpr) :
    HasTextChange.applyTextChanges #[] (ValueExpr.distinctExactTwoColorPairs objs) =
      ValueExpr.distinctExactTwoColorPairs objs := rfl

/-- CR 105.5 / 612.2 / 613.1c: Empty Layer-3 text-change list preserves
`ValueExpr.chosenColorsMatchingCount`. -/
theorem ValueExpr.applyTextChanges_empty_chosenColorsMatchingCount (obj : ObjectExpr) :
    HasTextChange.applyTextChanges #[] (ValueExpr.chosenColorsMatchingCount obj) =
      ValueExpr.chosenColorsMatchingCount obj := rfl

/-- CR 105.5 / 612.2 / 613.1c: Empty Layer-3 text-change list leaves
`"As this enters, choose two colors"` (`StaticReplacementSpec.asEntersChoose .twoColors`) unchanged. -/
theorem StaticReplacementSpec.applyTextChanges_empty_asEntersChoose_twoColors :
    HasTextChange.applyTextChanges #[] (StaticReplacementSpec.asEntersChoose .twoColors) =
      StaticReplacementSpec.asEntersChoose .twoColors := rfl

/-- CR 105.5 / 612.2 / 613.1c: Layer-3 text changes on `InspectAction.takeOnePerExactColorPair`
preserve the exact-color-pair selection action and act only on `dest`. -/
theorem InspectAction.applyTextChanges_takeOnePerExactColorPair
    (tcs : Array TextChange) (dest : DestZoneSpec) :
    HasTextChange.applyTextChanges tcs (InspectAction.takeOnePerExactColorPair dest) =
      InspectAction.takeOnePerExactColorPair (HasTextChange.applyTextChanges tcs dest) := by
  cases h : tcs.isEmpty with
  | true =>
    have hempty : tcs = #[] := Array.isEmpty_iff.mp h
    subst hempty
    rfl
  | false =>
    change (if tcs.isEmpty then InspectAction.takeOnePerExactColorPair dest
      else InspectAction.takeOnePerExactColorPair (HasTextChange.applyTextChanges tcs dest)) = _
    simp [h]

/-- CR 105.5: Arbitrary `ExprTransform` preserves `ObjectPred.colorCount .eq 2` structurally. -/
theorem ExprTransform.mapObjectPred_colorCount_eq_two (tr : ExprTransform) :
    tr.mapObjectPred (.colorCount .eq 2) = tr.onObjectPred (.colorCount .eq 2) := by
  rw [ExprTransform.mapObjectPred.eq_def]
  rfl

/-- CR 105.5: Arbitrary `ExprTransform` preserves `ValueExpr.distinctExactTwoColorPairs`,
transforming only its underlying `objs`. -/
theorem ExprTransform.mapValueExpr_distinctExactTwoColorPairs
    (tr : ExprTransform) (objs : ObjectExpr) :
    tr.mapValueExpr (.distinctExactTwoColorPairs objs) =
      tr.onValueExpr (.distinctExactTwoColorPairs (tr.mapObjectExpr objs)) := by
  rw [ExprTransform.mapValueExpr]
  rfl

/-- CR 105.5: Arbitrary `ExprTransform` preserves `ValueExpr.chosenColorsMatchingCount`,
transforming only its underlying `obj`. -/
theorem ExprTransform.mapValueExpr_chosenColorsMatchingCount
    (tr : ExprTransform) (obj : ObjectExpr) :
    tr.mapValueExpr (.chosenColorsMatchingCount obj) =
      tr.onValueExpr (.chosenColorsMatchingCount (tr.mapObjectExpr obj)) := by
  rw [ExprTransform.mapValueExpr]
  rfl

/-- CR 105.5: Default `AstTransform` preserves `InspectAction.takeOnePerExactColorPair`. -/
theorem AstTransform.id_mapInspectAction_takeOnePerExactColorPair (dest : DestZoneSpec) :
    ({} : AstTransform).mapInspectAction (.takeOnePerExactColorPair dest) =
      .takeOnePerExactColorPair (({} : AstTransform).mapDestZoneSpec dest) := rfl

/-- CR 105.5: Default `ExprTransform` preserves `ValueExpr.distinctExactTwoColorPairs`. -/
theorem ExprTransform.id_mapValueExpr_distinctExactTwoColorPairs (objs : ObjectExpr) :
    ({} : ExprTransform).mapValueExpr (.distinctExactTwoColorPairs objs) =
      .distinctExactTwoColorPairs (({} : ExprTransform).mapObjectExpr objs) := by
  rw [ExprTransform.mapValueExpr_distinctExactTwoColorPairs]
  rfl

/-- CR 105.5: Default `ExprTransform` preserves `ValueExpr.chosenColorsMatchingCount`. -/
theorem ExprTransform.id_mapValueExpr_chosenColorsMatchingCount (obj : ObjectExpr) :
    ({} : ExprTransform).mapValueExpr (.chosenColorsMatchingCount obj) =
      .chosenColorsMatchingCount (({} : ExprTransform).mapObjectExpr obj) := by
  rw [ExprTransform.mapValueExpr_chosenColorsMatchingCount]
  rfl

/-! ### 4. Runtime Expression & Layer-4 Color-Pair Evaluation (CR 105.5 / 105.2 / 608.2h / 708.2a) -/

namespace EvalExpr

private theorem int_ofNat_beq_two (n : Nat) :
    (Int.ofNat n == Int.ofNat 2) = (n == 2) := by
  cases n with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      cases m <;> rfl

/-- CR 105.5: Evaluating `ObjectPred.colorCount .eq 2` ("that's exactly two colors")
via `EvalExpr.evalObjectPredWith` returns `true` iff `(viewColorsWith ops st v).isColorPair = true`. -/
theorem evalObjectPredWith_colorCount_eq_two (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx) :
    evalObjectPredWith ops g env v (.colorCount .eq 2) hoist =
      (viewColorsWith ops (boardState g env) v).isColorPair := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) v hoist (.colorCount .eq 2) = _
  unfold evalObjectPredLeaf CmpOp.eval ColorSet.isColorPair
  exact int_ofNat_beq_two (viewColorsWith ops (boardState g env) v).count

/-- CR 105.5 / 105.2a–c: Any object whose color count is not 2 (colorless, monocolored,
3-, 4-, or 5-colored, including face-down permanents) fails `ObjectPred.colorCount .eq 2`. -/
theorem evalObjectPredWith_colorCount_eq_two_false_of_not_pair (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx)
    (hnot : (viewColorsWith ops (boardState g env) v).isColorPair = false) :
    evalObjectPredWith ops g env v (.colorCount .eq 2) hoist = false := by
  rw [evalObjectPredWith_colorCount_eq_two, hnot]

/-- Pure specification of the distinct exact two-color pairs collected from `views`
by `ValueExpr.distinctExactTwoColorPairs` (*Niv-Mizzet, Guildpact*, CR 105.5). -/
def distinctColorPairsOfViews (ops : CharacteristicOps) (st : Game)
    (views : Array ObjectView) : Array ColorSet :=
  views.foldl (fun acc v =>
    let cs := viewColorsWith ops st v
    if cs.count == 2 && !acc.contains cs then acc.push cs else acc) #[]

/-- CR 105.5: `evalValueFromObjViews` on `ValueExpr.distinctExactTwoColorPairs`
equals `Int.ofNat (distinctColorPairsOfViews ops st views).size`. -/
theorem evalValueFromObjViews_distinctExactTwoColorPairs (ops : CharacteristicOps) (st : Game)
    (env : EvalEnv) (objs : ObjectExpr) (views : Array ObjectView) :
    evalValueFromObjViews ops st env (.distinctExactTwoColorPairs objs) views =
      Int.ofNat (distinctColorPairsOfViews ops st views).size := rfl

/-- CR 105.5: Top-level `evalValueWith` on `ValueExpr.distinctExactTwoColorPairs`
equals `Int.ofNat (distinctColorPairsOfViews ...).size`. -/
theorem evalValueWith_distinctExactTwoColorPairs (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (objs : ObjectExpr) :
    evalValueWith ops g env (.distinctExactTwoColorPairs objs) =
      Int.ofNat (distinctColorPairsOfViews ops (boardState g env)
        (evalObjectsFuel ops g env objs 4095)).size := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
      (.distinctExactTwoColorPairs objs) (evalObjectsFuel ops g env objs 4095) = _
  rfl

private theorem colorSet_beq_iff_cp (a b : ColorSet) : (a == b) = true ↔ a = b := by
  cases a with | mk w1 u1 b1 r1 g1 =>
  cases b with | mk w2 u2 b2 r2 g2 =>
  cases w1 <;> cases w2 <;> try exact ⟨by intro h; cases h, by intro h; cases h⟩
  all_goals cases u1 <;> cases u2 <;> try exact ⟨by intro h; cases h, by intro h; cases h⟩
  all_goals cases b1 <;> cases b2 <;> try exact ⟨by intro h; cases h, by intro h; cases h⟩
  all_goals cases r1 <;> cases r2 <;> try exact ⟨by intro h; cases h, by intro h; cases h⟩
  all_goals cases g1 <;> cases g2 <;> decide

private theorem array_contains_eq_any_cp {α : Type} [BEq α] (arr : Array α) (x : α) :
    arr.contains x = arr.any (x == ·) := rfl

private theorem array_contains_colorSet_iff_cp (arr : Array ColorSet) (x : ColorSet) :
    arr.contains x = true ↔ x ∈ arr.toList := by
  rw [array_contains_eq_any_cp, Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hbeq⟩
    have heq : x = arr[i] := (colorSet_beq_iff_cp x arr[i]).mp hbeq
    rw [heq]
    exact Array.mem_def.mp (Array.getElem_mem hi)
  · intro hmem
    obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hmem)
    exact ⟨i, hi, (colorSet_beq_iff_cp x arr[i]).mpr hget.symm⟩

private theorem distinctColorPairsOfViews_fold_inv (ops : CharacteristicOps) (st : Game)
    (vs : List ObjectView) :
    ∀ acc : Array ColorSet,
      acc.toList.Nodup →
      (∀ s ∈ acc.toList, s.isColorPair = true) →
      let out := vs.foldl (fun acc v =>
        let cs := viewColorsWith ops st v
        if cs.count == 2 && !acc.contains cs then acc.push cs else acc) acc
      out.toList.Nodup ∧
      (∀ s, s ∈ out.toList ↔
        s ∈ acc.toList ∨ (s.isColorPair = true ∧ ∃ v ∈ vs, viewColorsWith ops st v = s)) := by
  induction vs with
  | nil =>
    intro acc hnd _
    refine ⟨hnd, fun s => ?_⟩
    simp
  | cons v rest ih =>
    intro acc hnd hpairs
    dsimp only [List.foldl_cons]
    by_cases hcond : ((viewColorsWith ops st v).count == 2 && !acc.contains (viewColorsWith ops st v)) = true
    · simp only [hcond, ↓reduceIte]
      have hpairCs : (viewColorsWith ops st v).isColorPair = true := by
        simp only [Bool.and_eq_true] at hcond
        simpa [ColorSet.isColorPair] using hcond.1
      have hnotMem : (viewColorsWith ops st v) ∉ acc.toList := by
        intro hmem
        have hcont : acc.contains (viewColorsWith ops st v) = true :=
          (array_contains_colorSet_iff_cp acc _).mpr hmem
        simp [hcont] at hcond
      have hnd' : (acc.push (viewColorsWith ops st v)).toList.Nodup := by
        rw [Array.toList_push, List.nodup_append]
        refine ⟨hnd, by simp, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb
        subst hb; subst heq
        exact hnotMem ha
      have hpairs' : ∀ s ∈ (acc.push (viewColorsWith ops st v)).toList, s.isColorPair = true := by
        intro s hs
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hs
        rcases hs with h1 | rfl
        · exact hpairs s h1
        · exact hpairCs
      have hih := ih (acc.push (viewColorsWith ops st v)) hnd' hpairs'
      refine ⟨hih.1, fun s => ?_⟩
      rw [hih.2 s, Array.toList_push, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((hacc | rfl) | ⟨hp, w, hw, heq⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨hpairCs, v, by simp, rfl⟩
        · exact Or.inr ⟨hp, w, by simp [hw], heq⟩
      · rintro (hacc | ⟨hp, w, hw, heq⟩)
        · exact Or.inl (Or.inl hacc)
        · simp only [List.mem_cons] at hw
          rcases hw with rfl | hrest
          · exact Or.inl (Or.inr heq.symm)
          · exact Or.inr ⟨hp, w, hrest, heq⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hih := ih acc hnd hpairs
      refine ⟨hih.1, fun s => ?_⟩
      rw [hih.2 s]
      constructor
      · rintro (hacc | ⟨hp, w, hw, heq⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨hp, w, by simp [hw], heq⟩
      · rintro (hacc | ⟨hp, w, hw, heq⟩)
        · exact Or.inl hacc
        · simp only [List.mem_cons] at hw
          rcases hw with hweq | hrest
          · rw [hweq] at heq
            have hpairCs : (viewColorsWith ops st v).isColorPair = true := heq ▸ hp
            have hcnt : ((viewColorsWith ops st v).count == 2) = true := by
              simpa [ColorSet.isColorPair] using hpairCs
            have hcont : acc.contains (viewColorsWith ops st v) = true := by
              cases hca : acc.contains (viewColorsWith ops st v) with
              | true => rfl
              | false =>
                exfalso
                exact hcond (by simp [hcnt, hca])
            have hmem : viewColorsWith ops st v ∈ acc.toList :=
              (array_contains_colorSet_iff_cp acc _).mp hcont
            exact Or.inl (heq ▸ hmem)
          · exact Or.inr ⟨hp, w, hrest, heq⟩

/-- CR 105.5: The collected distinct color pairs are duplicate-free. -/
theorem distinctColorPairsOfViews_nodup (ops : CharacteristicOps) (st : Game)
    (views : Array ObjectView) :
    (distinctColorPairsOfViews ops st views).toList.Nodup := by
  unfold distinctColorPairsOfViews
  rw [← Array.foldl_toList]
  exact (distinctColorPairsOfViews_fold_inv ops st views.toList #[] (by simp) (by simp)).1

/-- CR 105.5: Exact membership characterization — `cs` is counted iff `cs` is a
color pair (`cs.isColorPair = true`) matching at least one view in `views`. -/
theorem distinctColorPairsOfViews_mem_iff (ops : CharacteristicOps) (st : Game)
    (views : Array ObjectView) (cs : ColorSet) :
    cs ∈ (distinctColorPairsOfViews ops st views).toList ↔
      cs.isColorPair = true ∧ ∃ v ∈ views.toList, viewColorsWith ops st v = cs := by
  unfold distinctColorPairsOfViews
  rw [← Array.foldl_toList]
  have h := (distinctColorPairsOfViews_fold_inv ops st views.toList #[] (by simp) (by simp)).2 cs
  simpa using h

/-- CR 105.5: Every `ColorSet` counted by `distinctColorPairsOfViews` is a valid
color pair (`isColorPair = true`). -/
theorem distinctColorPairsOfViews_all_isColorPair (ops : CharacteristicOps) (st : Game)
    (views : Array ObjectView) :
    ∀ cs ∈ (distinctColorPairsOfViews ops st views).toList, cs.isColorPair = true := by
  intro cs hcs
  exact ((distinctColorPairsOfViews_mem_iff ops st views cs).mp hcs).1

/-- CR 105.5: Because there are exactly ten color pairs, `distinctColorPairsOfViews`
never counts more than 10 distinct pairs regardless of board size. -/
theorem distinctColorPairsOfViews_size_le_ten (ops : CharacteristicOps) (st : Game)
    (views : Array ObjectView) :
    (distinctColorPairsOfViews ops st views).size ≤ 10 := by
  rw [← Array.length_toList]
  exact ColorSet.isColorPair_nodup_length_le_ten
    (distinctColorPairsOfViews ops st views).toList
    (distinctColorPairsOfViews_nodup ops st views)
    (distinctColorPairsOfViews_all_isColorPair ops st views)

/-- CR 105.5: Universally for all games, environments, and object expressions,
`ValueExpr.distinctExactTwoColorPairs` evaluates to an integer in `[0, 10]`. -/
theorem evalValueWith_distinctExactTwoColorPairs_bounds (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (objs : ObjectExpr) :
    0 ≤ evalValueWith ops g env (.distinctExactTwoColorPairs objs) ∧
    evalValueWith ops g env (.distinctExactTwoColorPairs objs) ≤ 10 := by
  rw [evalValueWith_distinctExactTwoColorPairs]
  constructor
  · exact Int.natCast_nonneg _
  · exact Int.ofNat_le.mpr (distinctColorPairsOfViews_size_le_ten ops (boardState g env) _)

/-- CR 105.5: When no view has exactly two colors (e.g., all colorless, monocolored,
3-, 4-, or 5-colored, or face-down), `distinctColorPairsOfViews` has size 0. -/
theorem distinctColorPairsOfViews_eq_zero_of_no_pair (ops : CharacteristicOps) (st : Game)
    (views : Array ObjectView)
    (hnone : ∀ v ∈ views.toList, (viewColorsWith ops st v).isColorPair = false) :
    (distinctColorPairsOfViews ops st views).size = 0 := by
  rw [← Array.length_toList, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  intro cs hmem
  rcases (distinctColorPairsOfViews_mem_iff ops st views cs).mp hmem with ⟨hp, v, hv, heq⟩
  have hf := hnone v hv
  rw [heq] at hf
  rw [hp] at hf
  exact Bool.noConfusion hf

/-- CR 105.5: Two views sharing the same color pair `cs` contribute 1 (not 2) to
`distinctColorPairsOfViews`. -/
theorem distinctColorPairsOfViews_dedup_same_pair (ops : CharacteristicOps) (st : Game)
    (v1 v2 : ObjectView) (cs : ColorSet)
    (h1 : viewColorsWith ops st v1 = cs) (h2 : viewColorsWith ops st v2 = cs)
    (hpair : cs.isColorPair = true) :
    (distinctColorPairsOfViews ops st #[v1, v2]).size = 1 := by
  unfold distinctColorPairsOfViews
  rw [← Array.foldl_toList]
  have hcnt : cs.count = 2 := (ColorSet.isColorPair_iff cs).mp hpair
  have hmem : (#[cs] : Array ColorSet).contains cs = true :=
    (array_contains_colorSet_iff_cp #[cs] cs).mpr (by simp)
  simp [h1, h2, hcnt, hmem]

/-- CR 105.5: Sharpness of the upper bound 10 — ten views spanning `ColorSet.colorPairs`
yield exactly 10 distinct color pairs. -/
theorem distinctColorPairsOfViews_all_ten_eq_ten (ops : CharacteristicOps) (st : Game)
    (views : Array ObjectView)
    (hcov : ∀ cs ∈ ColorSet.cr105_5_ten_pairs, ∃ v ∈ views.toList, viewColorsWith ops st v = cs) :
    (distinctColorPairsOfViews ops st views).size = 10 := by
  have hle : (distinctColorPairsOfViews ops st views).size ≤ 10 :=
    distinctColorPairsOfViews_size_le_ten ops st views
  have hsub : ∀ cs ∈ ColorSet.cr105_5_ten_pairs,
      cs ∈ (distinctColorPairsOfViews ops st views).toList := by
    intro cs hcs
    rw [distinctColorPairsOfViews_mem_iff]
    exact ⟨(ColorSet.mem_cr105_5_ten_pairs_iff cs).mp hcs, hcov cs hcs⟩
  have hge : 10 ≤ (distinctColorPairsOfViews ops st views).size := by
    rw [← Array.length_toList]
    have h := ColorSet.nodup_length_le_of_subset ColorSet.cr105_5_ten_pairs
      (distinctColorPairsOfViews ops st views).toList ColorSet.cr105_5_ten_pairs_nodup hsub
    simpa [ColorSet.cr105_5_ten_pairs_length] using h
  omega

/-- CR 105.5: `ValueExpr.chosenColorsMatchingCount` (*Seal of the Guildpact*) evaluates
to 0 when the source's `chosenColors` is colorless (no pair chosen). -/
theorem evalValueFromObjViews_chosenColorsMatchingCount_colorless_zero
    (ops : CharacteristicOps) (st : Game) (env : EvalEnv) (obj : ObjectExpr)
    (views : Array ObjectView)
    (hnone : (match ops.sourceObj?.orElse (fun _ => env.sourceId.bind st.findObject?) with
      | some src => src.status.chosenColors
      | none => ColorSet.empty).isColorless = true) :
    evalValueFromObjViews ops st env (.chosenColorsMatchingCount obj) views = 0 := by
  unfold evalValueFromObjViews
  dsimp only
  exact ite_eq_left_of_eq_true _ _ (eq_true hnone)

/-- CR 105.5: `ValueExpr.chosenColorsMatchingCount` evaluates to 0 on empty `views`. -/
theorem evalValueFromObjViews_chosenColorsMatchingCount_empty_views_zero
    (ops : CharacteristicOps) (st : Game) (env : EvalEnv) (obj : ObjectExpr) :
    evalValueFromObjViews ops st env (.chosenColorsMatchingCount obj) #[] = 0 := by
  unfold evalValueFromObjViews
  dsimp only
  exact ite_self (0 : Int)

/-- CR 105.5: When the source permanent has chosen a color pair `{c1, c2}` (`c1 ≠ c2`),
`ValueExpr.chosenColorsMatchingCount` evaluates on head view `v` to the exact number
of colors in `{c1, c2}` that `v` has (0, 1, or 2). -/
theorem evalValueFromObjViews_chosenColorsMatchingCount_pair
    (ops : CharacteristicOps) (st : Game) (env : EvalEnv) (obj : ObjectExpr)
    (v : ObjectView) (rest : List ObjectView) (src : GameObject) (c1 c2 : Color)
    (hne : c1 ≠ c2)
    (hsrc : ops.sourceObj?.orElse (fun _ => env.sourceId.bind st.findObject?) = some src)
    (hchosen : src.status.chosenColors = ColorSet.ofList [c1, c2]) :
    evalValueFromObjViews ops st env (.chosenColorsMatchingCount obj) (v :: rest).toArray =
      Int.ofNat
        ((if (viewColorsWith ops st v).contains c1 then 1 else 0) +
         (if (viewColorsWith ops st v).contains c2 then 1 else 0)) := by
  unfold evalValueFromObjViews
  have hnc : (ColorSet.ofList [c1, c2]).isColorless = false :=
    ColorSet.isColorPair_implies_not_colorless _ ((ColorSet.ofList_pair_isColorPair_iff c1 c2).mpr hne)
  have hv0 : (v :: rest).toArray[0]? = some v := rfl
  simp only [hsrc, hchosen, hnc, Bool.false_eq_true, ↓reduceIte, hv0]
  generalize viewColorsWith ops st v = cols
  cases c1 <;> cases c2 <;> first | exact absurd rfl hne | (
    cases cols with
    | mk w u b r g =>
      cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl)

/-- CR 105.5: When the source has chosen a color pair, `chosenColorsMatchingCount`
is always bounded between `0` and `2`. -/
theorem evalValueFromObjViews_chosenColorsMatchingCount_pair_bounds
    (ops : CharacteristicOps) (st : Game) (env : EvalEnv) (obj : ObjectExpr)
    (v : ObjectView) (rest : List ObjectView) (src : GameObject) (c1 c2 : Color)
    (hne : c1 ≠ c2)
    (hsrc : ops.sourceObj?.orElse (fun _ => env.sourceId.bind st.findObject?) = some src)
    (hchosen : src.status.chosenColors = ColorSet.ofList [c1, c2]) :
    0 ≤ evalValueFromObjViews ops st env (.chosenColorsMatchingCount obj) (v :: rest).toArray ∧
    evalValueFromObjViews ops st env (.chosenColorsMatchingCount obj) (v :: rest).toArray ≤ 2 := by
  rw [evalValueFromObjViews_chosenColorsMatchingCount_pair ops st env obj v rest src c1 c2 hne hsrc hchosen]
  constructor
  · exact Int.natCast_nonneg _
  · exact Int.ofNat_le.mpr (by split <;> split <;> omega)

/-- CR 105.5: When the source has chosen color pair `{c1, c2}` (`c1 ≠ c2`),
`chosenColorsMatchingCount` equals `2` iff the candidate has both colors `c1` and `c2`. -/
theorem evalValueFromObjViews_chosenColorsMatchingCount_pair_eq_two_iff
    (ops : CharacteristicOps) (st : Game) (env : EvalEnv) (obj : ObjectExpr)
    (v : ObjectView) (rest : List ObjectView) (src : GameObject) (c1 c2 : Color)
    (hne : c1 ≠ c2)
    (hsrc : ops.sourceObj?.orElse (fun _ => env.sourceId.bind st.findObject?) = some src)
    (hchosen : src.status.chosenColors = ColorSet.ofList [c1, c2]) :
    evalValueFromObjViews ops st env (.chosenColorsMatchingCount obj) (v :: rest).toArray = 2 ↔
      (viewColorsWith ops st v).contains c1 = true ∧
      (viewColorsWith ops st v).contains c2 = true := by
  rw [evalValueFromObjViews_chosenColorsMatchingCount_pair ops st env obj v rest src c1 c2 hne hsrc hchosen]
  cases hc1 : (viewColorsWith ops st v).contains c1 <;>
    cases hc2 : (viewColorsWith ops st v).contains c2 <;> decide

/-- CR 105.5 / 105.2c: A colorless object matches `0` colors of any chosen color pair. -/
theorem evalValueFromObjViews_chosenColorsMatchingCount_pair_colorless_zero
    (ops : CharacteristicOps) (st : Game) (env : EvalEnv) (obj : ObjectExpr)
    (v : ObjectView) (rest : List ObjectView) (src : GameObject) (c1 c2 : Color)
    (hne : c1 ≠ c2)
    (hsrc : ops.sourceObj?.orElse (fun _ => env.sourceId.bind st.findObject?) = some src)
    (hchosen : src.status.chosenColors = ColorSet.ofList [c1, c2])
    (hcolorless : viewColorsWith ops st v = ColorSet.empty) :
    evalValueFromObjViews ops st env (.chosenColorsMatchingCount obj) (v :: rest).toArray = 0 := by
  rw [evalValueFromObjViews_chosenColorsMatchingCount_pair ops st env obj v rest src c1 c2 hne hsrc hchosen,
    hcolorless]
  cases c1 <;> cases c2 <;> rfl

end EvalExpr

/-- CR 105.5: In Layer-4 predicate evaluation (`Game.evalObjPredL4With`),
`ObjectPred.colorCount .eq 2` holds iff `(g.baseCard cand).colors.isColorPair = true`. -/
theorem Game.evalObjPredL4With_colorCount_eq_two (g : Game)
    (partyOf : PlayerId → Nat) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    Game.evalObjPredL4With g partyOf src srcCtrl cand candL4 (.colorCount .eq 2) =
      (g.baseCard cand).colors.isColorPair := by
  unfold Game.evalObjPredL4With ColorSet.isColorPair
  change (Int.ofNat (g.baseCard cand).colors.count == Int.ofNat 2) = ((g.baseCard cand).colors.count == 2)
  exact EvalExpr.int_ofNat_beq_two (g.baseCard cand).colors.count

/-! ### 5. Runtime Ten-Pair Selection (`allTenColorPairs`, `stepTakeOnePerExactColorPair`, `answerChooseObjects` — CR 105.5) -/

/-- Exact color-pair matching predicate used by `Game.stepTakeOnePerExactColorPair`
(*Niv-Mizzet Reborn*, CR 105.5). -/
def ColorSet.matchesExactColorPair (cols : ColorSet) (c1 c2 : Color) : Bool :=
  cols.contains c1 && cols.contains c2 &&
    Color.all.all fun c => !cols.contains c || c == c1 || c == c2

/-- CR 105.5: `cols.matchesExactColorPair c1 c2` holds iff `cols = ColorSet.ofList [c1, c2]`. -/
theorem ColorSet.matchesExactColorPair_iff (cols : ColorSet) (c1 c2 : Color) :
    cols.matchesExactColorPair c1 c2 = true ↔ cols = ColorSet.ofList [c1, c2] := by
  cases c1 <;> cases c2 <;>
    cases cols with
    | mk w u b r g =>
      cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

/-- CR 105.5: Whenever `c1 ≠ c2`, any `ColorSet` matching `(c1, c2)` is a color pair
(`isColorPair = true`, `count = 2`, neither colorless nor monocolored). -/
theorem ColorSet.matchesExactColorPair_isColorPair {cols : ColorSet} {c1 c2 : Color}
    (hne : c1 ≠ c2) (hm : cols.matchesExactColorPair c1 c2 = true) :
    cols.isColorPair = true ∧ cols.count = 2 ∧
      cols.isColorless = false ∧ cols.isMonocolored = false := by
  have heq := (ColorSet.matchesExactColorPair_iff cols c1 c2).mp hm
  subst heq
  have hp : (ColorSet.ofList [c1, c2]).isColorPair = true :=
    (ColorSet.ofList_pair_isColorPair_iff c1 c2).mpr hne
  exact ⟨hp, (ColorSet.isColorPair_iff _).mp hp,
    ColorSet.isColorPair_implies_not_colorless _ hp,
    ColorSet.isColorPair_implies_not_monocolored _ hp⟩

/-- CR 105.5: Distinct unordered pairs `(c1, c2)` and `(d1, d2)` never match the same
`ColorSet` (each two-color card matches at most one of the ten color pairs). -/
theorem ColorSet.matchesExactColorPair_unique_pair {cols : ColorSet} {c1 c2 d1 d2 : Color}
    (hm1 : cols.matchesExactColorPair c1 c2 = true)
    (hm2 : cols.matchesExactColorPair d1 d2 = true) :
    ColorSet.ofList [c1, c2] = ColorSet.ofList [d1, d2] := by
  rw [← (ColorSet.matchesExactColorPair_iff cols c1 c2).mp hm1]
  exact (ColorSet.matchesExactColorPair_iff cols d1 d2).mp hm2

/-- CR 105.5: A non-color-pair `ColorSet` (colorless, monocolored, or three-, four-,
or five-colored) never matches any distinct pair `(c1, c2)`. -/
theorem ColorSet.matchesExactColorPair_false_of_not_isColorPair {cols : ColorSet}
    {c1 c2 : Color} (hne : c1 ≠ c2) (hnot : cols.isColorPair = false) :
    cols.matchesExactColorPair c1 c2 = false := by
  cases hm : cols.matchesExactColorPair c1 c2 with
  | false => rfl
  | true =>
    have hp := (ColorSet.matchesExactColorPair_isColorPair hne hm).1
    rw [hnot] at hp
    exact Bool.noConfusion hp

namespace Game

/-- CR 105.5: `Game.allTenColorPairs` has size 10. -/
theorem allTenColorPairs_size : allTenColorPairs.size = 10 := rfl

/-- CR 105.5: Every entry `(c1, c2)` in `allTenColorPairs` has two distinct colors. -/
theorem allTenColorPairs_distinct_colors :
    ∀ pair ∈ allTenColorPairs.toList, pair.1 ≠ pair.2 := by
  decide

/-- CR 105.5: Every entry `(c1, c2)` in `allTenColorPairs` forms a valid color pair. -/
theorem allTenColorPairs_all_isColorPair :
    ∀ pair ∈ allTenColorPairs.toList, (ColorSet.ofList [pair.1, pair.2]).isColorPair = true := by
  decide

/-- CR 105.5: Mapping `allTenColorPairs` to `ColorSet` recovers `ColorSet.colorPairs`
identically. -/
theorem allTenColorPairs_map_ofList_eq_colorPairs :
    (allTenColorPairs.toList.map fun pair => ColorSet.ofList [pair.1, pair.2]) =
      ColorSet.colorPairs := rfl

/-- CR 105.5: The ten entries of `allTenColorPairs` are pairwise distinct. -/
theorem allTenColorPairs_toList_nodup : allTenColorPairs.toList.Nodup := by
  decide

/-- CR 105.5: A `ColorSet` is produced by `allTenColorPairs` iff it is a color pair. -/
theorem mem_allTenColorPairs_iff_colorPair (s : ColorSet) :
    (∃ pair ∈ allTenColorPairs.toList, ColorSet.ofList [pair.1, pair.2] = s) ↔
      s.isColorPair = true := by
  rw [← ColorSet.mem_cr105_5_ten_pairs_iff, ColorSet.cr105_5_ten_pairs_equiv_colorPairs,
    ← allTenColorPairs_map_ofList_eq_colorPairs, List.mem_map]

/-- CR 105.5: The `.revealUntil` inspect entry point (`finishRevealUntilAction`)
dispatches `InspectAction.takeOnePerExactColorPair` to `stepTakeOnePerExactColorPair`
starting with `allTenColorPairs`, so "for each color pair" iterates over the exact
ten CR 105.5 color pairs. -/
theorem finishRevealUntilAction_takeOnePerExactColorPair (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (perPlayer : Array (PlayerId × Array ObjectId × Array ObjectId))
    (dest : DestZoneSpec) (rest : RestPlacement) (chooser? : Option PlayerId)
    (effCause : EventCause) :
    finishRevealUntilAction g env ctx perPlayer (.takeOnePerExactColorPair dest) rest chooser? effCause =
      (let allShown :=
         (perPlayer.map fun (p, hs, rs) => (p, hs ++ rs)).foldl (fun acc (_, xs) => acc ++ xs) #[]
       (g.stepTakeOnePerExactColorPair ctx.controller allTenColorPairs allShown #[] dest rest effCause,
        none, #[])) := rfl

/-- CR 105.5: The `.topCards` inspect entry point (`execInspectTopCards` — e.g.,
*Niv-Mizzet Reborn*) dispatches `InspectAction.takeOnePerExactColorPair` to
`stepTakeOnePerExactColorPair` starting with `allTenColorPairs`, so "for each color
pair" iterates over the exact ten CR 105.5 color pairs. -/
theorem execInspectTopCards_takeOnePerExactColorPair (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (chooser? : Option PlayerId) (spec : InspectLibrarySpec)
    (whoExpr : PlayerExpr) (countExpr : ValueExpr) (reveal : Bool)
    (cause : EventCause) (dest : DestZoneSpec)
    (hact : spec.action = .takeOnePerExactColorPair dest)
    (hlive : g.stillInGame ((EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller) = true)
    (hn : (EvalExpr.evalValue g env countExpr).toNat ≠ 0)
    (hlooked :
      (g.scryLookedIds ((EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller)
        (EvalExpr.evalValue g env countExpr).toNat).isEmpty = false) :
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    let n := (EvalExpr.evalValue g env countExpr).toNat
    let looked := g.scryLookedIds p n
    let gRevealed :=
      if reveal then
        let g' := g.record (GameEvent.revealed g.turnNumber p looked (cause := some cause))
        looked.foldl (fun g id =>
          match g.findObject? id with
          | some c => g.logMsg s!"{g.playerName p} reveals {g.name c}"
          | none => g) g'
      else g.logLookAtTop p looked.size looked
    execInspectTopCards g env ctx chooser? spec whoExpr countExpr reveal cause =
      (gRevealed.stepTakeOnePerExactColorPair ctx.controller allTenColorPairs looked #[] dest spec.rest cause,
       none, #[]) := by
  have hn0 : ((EvalExpr.evalValue g env countExpr).toNat == 0) = false := beq_false_of_ne hn
  unfold execInspectTopCards
  dsimp only
  simp only [hlive, hn0, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    hlooked, hact]
  rfl

/-- CR 105.5: Top-level `execInspectLibrary` on a `.topCards` source with
`InspectAction.takeOnePerExactColorPair` invokes `stepTakeOnePerExactColorPair`
with `allTenColorPairs`. -/
theorem execInspectLibrary_topCards_takeOnePerExactColorPair (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (spec : InspectLibrarySpec)
    (whoExpr : PlayerExpr) (countExpr : ValueExpr) (reveal : Bool)
    (cause : EventCause) (dest : DestZoneSpec)
    (hsrc : spec.source = .topCards whoExpr countExpr reveal)
    (hact : spec.action = .takeOnePerExactColorPair dest)
    (hlive : g.stillInGame ((EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller) = true)
    (hn : (EvalExpr.evalValue g env countExpr).toNat ≠ 0)
    (hlooked :
      (g.scryLookedIds ((EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller)
        (EvalExpr.evalValue g env countExpr).toNat).isEmpty = false) :
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    let n := (EvalExpr.evalValue g env countExpr).toNat
    let looked := g.scryLookedIds p n
    let gRevealed :=
      if reveal then
        let g' := g.record (GameEvent.revealed g.turnNumber p looked (cause := some cause))
        looked.foldl (fun g id =>
          match g.findObject? id with
          | some c => g.logMsg s!"{g.playerName p} reveals {g.name c}"
          | none => g) g'
      else g.logLookAtTop p looked.size looked
    execInspectLibrary g env ctx spec cause =
      (gRevealed.stepTakeOnePerExactColorPair ctx.controller allTenColorPairs looked #[] dest spec.rest cause,
       none, #[]) := by
  unfold execInspectLibrary
  rw [hsrc]
  exact execInspectTopCards_takeOnePerExactColorPair g env ctx _ spec whoExpr countExpr reveal
    cause dest hact hlive hn hlooked

/-- CR 105.5: `execPlayer g ctx (.inspectLibrary spec)` on a `.topCards` source with
`InspectAction.takeOnePerExactColorPair` invokes `stepTakeOnePerExactColorPair`
with `allTenColorPairs`. -/
theorem execPlayer_inspectLibrary_topCards_takeOnePerExactColorPair (g : Game)
    (ctx : InterpCtx) (spec : InspectLibrarySpec)
    (whoExpr : PlayerExpr) (countExpr : ValueExpr) (reveal : Bool)
    (dest : DestZoneSpec)
    (hsrc : spec.source = .topCards whoExpr countExpr reveal)
    (hact : spec.action = .takeOnePerExactColorPair dest)
    (hlive : g.stillInGame ((EvalExpr.evalPlayer g (interpEnv g ctx) whoExpr)[0]?.getD ctx.controller) = true)
    (hn : (EvalExpr.evalValue g (interpEnv g ctx) countExpr).toNat ≠ 0)
    (hlooked :
      (g.scryLookedIds ((EvalExpr.evalPlayer g (interpEnv g ctx) whoExpr)[0]?.getD ctx.controller)
        (EvalExpr.evalValue g (interpEnv g ctx) countExpr).toNat).isEmpty = false) :
    let env := interpEnv g ctx
    let cause := interpCause g ctx
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    let n := (EvalExpr.evalValue g env countExpr).toNat
    let looked := g.scryLookedIds p n
    let gRevealed :=
      if reveal then
        let g' := g.record (GameEvent.revealed g.turnNumber p looked (cause := some cause))
        looked.foldl (fun g id =>
          match g.findObject? id with
          | some c => g.logMsg s!"{g.playerName p} reveals {g.name c}"
          | none => g) g'
      else g.logLookAtTop p looked.size looked
    execPlayer g ctx (.inspectLibrary spec) =
      (gRevealed.stepTakeOnePerExactColorPair ctx.controller allTenColorPairs looked #[] dest spec.rest cause,
       none, #[]) := by
  unfold execPlayer
  exact execInspectLibrary_topCards_takeOnePerExactColorPair g (interpEnv g ctx) ctx spec
    whoExpr countExpr reveal (interpCause g ctx) dest hsrc hact hlive hn hlooked

/-- Revealed candidates matching the exact color pair `(c1, c2)` (not yet taken),
matching the inner filter of `Game.stepTakeOnePerExactColorPair`. -/
def exactColorPairCands (g : Game) (revealedIds takenIds : Array ObjectId) (c1 c2 : Color) :
    Array ObjectId :=
  revealedIds.filter fun cid =>
    !takenIds.contains cid &&
      (g.findObject? cid).any fun o =>
        (g.colors o).matchesExactColorPair c1 c2

/-- CR 105.5: Every candidate returned by `exactColorPairCands g revealedIds takenIds c1 c2`
is in `revealedIds`, not in `takenIds`, and has `g.colors o = ColorSet.ofList [c1, c2]`
(which is a color pair whenever `c1 ≠ c2`). -/
theorem exactColorPairCands_mem_spec (g : Game) (revealedIds takenIds : Array ObjectId)
    (c1 c2 : Color) (cid : ObjectId)
    (hmem : cid ∈ exactColorPairCands g revealedIds takenIds c1 c2) :
    cid ∈ revealedIds ∧ takenIds.contains cid = false ∧
      ∃ o, g.findObject? cid = some o ∧ g.colors o = ColorSet.ofList [c1, c2] := by
  unfold exactColorPairCands at hmem
  rw [Array.mem_filter] at hmem
  rcases hmem with ⟨hrev, hpred⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
  rcases hpred with ⟨hnotTaken, hany⟩
  refine ⟨hrev, hnotTaken, ?_⟩
  cases hfind : g.findObject? cid with
  | none => simp [hfind] at hany
  | some o =>
    simp only [hfind, Option.any_some] at hany
    exact ⟨o, rfl, (ColorSet.matchesExactColorPair_iff (g.colors o) c1 c2).mp hany⟩

/-- CR 105.5: When no revealed card has a color pair (e.g., all colorless, monocolored,
or three-, four-, or five-colored), `exactColorPairCands` is empty for every distinct
pair `(c1, c2)`. -/
theorem exactColorPairCands_empty_of_no_pair (g : Game) (revealedIds takenIds : Array ObjectId)
    (c1 c2 : Color) (hne : c1 ≠ c2)
    (hnone : ∀ cid ∈ revealedIds, ∀ o, g.findObject? cid = some o → (g.colors o).isColorPair = false) :
    exactColorPairCands g revealedIds takenIds c1 c2 = #[] := by
  apply Array.ext
  · suffices h : (exactColorPairCands g revealedIds takenIds c1 c2).toList = [] by
      simpa using congrArg List.length h
    rw [List.eq_nil_iff_forall_not_mem]
    intro cid hmem
    have hmemA : cid ∈ exactColorPairCands g revealedIds takenIds c1 c2 := Array.mem_def.mpr hmem
    rcases exactColorPairCands_mem_spec g revealedIds takenIds c1 c2 cid hmemA with
      ⟨hrev, _, o, hfind, hcols⟩
    have hf := hnone cid hrev o hfind
    rw [hcols] at hf
    have hp := (ColorSet.ofList_pair_isColorPair_iff c1 c2).mpr hne
    rw [hp] at hf
    exact Bool.noConfusion hf
  · intro i hi1 hi2
    simp at hi2

private theorem forIn_range_zero_cp {β : Type} (init : β)
    (f : Nat → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) [0:0] init f = pure init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp

private theorem forIn_range_one_cp {β : Type} (init : β)
    (f : Nat → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) [0:1] init f =
      match (f 0 init).run with
      | .done b => pure b
      | .yield b => pure b := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  change ForIn.forIn (m := Id) [0] init f = _
  rw [List.forIn_cons]
  simp only [bind, pure, Id.run]
  cases f 0 init <;> rfl

private theorem forIn_range_succ_done_cp {β : Type} (n : Nat) (init out : β)
    (f : Nat → β → Id (ForInStep β))
    (h0 : (f 0 init).run = .done out) :
    ForIn.forIn (m := Id) [0:(n + 1)] init f = pure out := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' ([0:(n + 1)].start) ([0:(n + 1)].size) ([0:(n + 1)].step) =
      0 :: List.range' 1 n 1 := by
    simp [Std.Legacy.Range.size, List.range']
  rw [hr, List.forIn_cons]
  simp only [bind, pure]
  change (match (f 0 init).run with | .done b => b | .yield b => (ForIn.forIn (m := Id) (List.range' 1 n 1) b f).run) = out
  rw [h0]

/-- CR 105.5 / 800.4a: If player `p` has already left the game,
`stepTakeOnePerExactColorPair` is a no-op. -/
theorem stepTakeOnePerExactColorPair_departed (g : Game) (p : PlayerId)
    (remainingPairs : Array (Color × Color)) (revealedIds takenIds : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (hleft : g.stillInGame p = false) :
    g.stepTakeOnePerExactColorPair p remainingPairs revealedIds takenIds dest rest cause = g := by
  unfold stepTakeOnePerExactColorPair
  simp [hleft]

/-- CR 105.5: With no remaining color pairs, no taken cards, and `.leaveInPlace`,
`stepTakeOnePerExactColorPair` is a no-op. -/
theorem stepTakeOnePerExactColorPair_empty_noop (g : Game) (p : PlayerId)
    (revealedIds : Array ObjectId) (dest : DestZoneSpec) (cause : EventCause) :
    g.stepTakeOnePerExactColorPair p #[] revealedIds #[] dest .leaveInPlace cause = g := by
  have hrest : (RestPlacement.leaveInPlace != RestPlacement.leaveInPlace) = false := rfl
  unfold stepTakeOnePerExactColorPair
  cases hlive : g.stillInGame p with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.size_empty,
      forIn_range_zero_cp, pure_bind, Id.run_pure, Array.isEmpty_empty,
      hrest, Bool.false_and]

/-- CR 105.5: When `p` is still in the game, the head remaining color pair is `(c1, c2)`,
and strictly more than one revealed card matches `(c1, c2)` exactly,
`stepTakeOnePerExactColorPair` immediately pauses with a mandatory 1-of-`cands`
`chooseObjects` resolution choice (`.range 1 1 false`) carrying the exact-pair candidates
and the remaining tail pairs. -/
theorem stepTakeOnePerExactColorPair_head_prompt (g : Game) (p : PlayerId)
    (remainingPairs : Array (Color × Color)) (revealedIds takenIds : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (c1 c2 : Color)
    (hlive : g.stillInGame p = true)
    (hhead : remainingPairs[0]? = some (c1, c2))
    (hgt : (exactColorPairCands g revealedIds takenIds c1 c2).size > 1) :
    let cands := exactColorPairCands g revealedIds takenIds c1 c2
    let tail := remainingPairs.extract 1 remainingPairs.size
    let destDesc :=
      match dest with
      | .hand _ => "into your hand"
      | .exile => "into exile"
      | _ => "from among the revealed cards"
    g.stepTakeOnePerExactColorPair p remainingPairs revealedIds takenIds dest rest cause =
      g.beginResolutionChoice p
        (.chooseObjects {
          candidates := cands
          prompt := s!"choose a {c1.englishName} and {c2.englishName} card to put {destDesc}"
          policy := .range 1 1 false
          defaultPick := .first 1
          action := .takeOnePerExactColorPair p tail revealedIds takenIds dest rest cause
        })
        s!"{g.playerName p} chooses a {c1.englishName} and {c2.englishName} card from among the revealed cards" := by
  have hpos : 0 < remainingPairs.size := by
    cases hs : remainingPairs.size with
    | zero =>
      simp [Array.getElem?_eq_none (by omega : remainingPairs.size ≤ 0)] at hhead
    | succ k => omega
  obtain ⟨k, hk⟩ : ∃ k, remainingPairs.size = k + 1 := ⟨remainingPairs.size - 1, by omega⟩
  have hne1 : ¬ (exactColorPairCands g revealedIds takenIds c1 c2).size = 1 := by omega
  have hc : (revealedIds.filter fun cid =>
      !takenIds.contains cid &&
        (g.findObject? cid).any fun o =>
          let cols := g.colors o
          cols.contains c1 && cols.contains c2 &&
            Color.all.all fun c => !cols.contains c || c == c1 || c == c2) =
      exactColorPairCands g revealedIds takenIds c1 c2 := rfl
  unfold stepTakeOnePerExactColorPair
  simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk]
  rw [forIn_range_succ_done_cp k (none, takenIds)
    (some (g.beginResolutionChoice p
      (.chooseObjects {
        candidates := exactColorPairCands g revealedIds takenIds c1 c2
        prompt := s!"choose a {c1.englishName} and {c2.englishName} card to put {match dest with | .hand _ => "into your hand" | .exile => "into exile" | _ => "from among the revealed cards"}"
        policy := .range 1 1 false
        defaultPick := .first 1
        action := .takeOnePerExactColorPair p (remainingPairs.extract 1 (k + 1)) revealedIds takenIds dest rest cause
      })
      s!"{g.playerName p} chooses a {c1.englishName} and {c2.englishName} card from among the revealed cards"), takenIds)]
  · rfl
  · simp only [Id.run_pure, hhead, hc, hne1, ↓reduceDIte, hgt, ↓reduceIte, Nat.zero_add]
    rfl

/-- CR 105.5: On a single color pair `#[(c1, c2)]`, if zero revealed cards match
`(c1, c2)` exactly (e.g., only colorless, monocolored, three-, four-, or five-colored,
or other-pair cards are revealed), `stepTakeOnePerExactColorPair` skips the pair without
prompting or taking any card. -/
theorem stepTakeOnePerExactColorPair_single_none_skips (g : Game) (p : PlayerId)
    (revealedIds : Array ObjectId) (dest : DestZoneSpec) (cause : EventCause)
    (c1 c2 : Color)
    (hlive : g.stillInGame p = true)
    (hempty : exactColorPairCands g revealedIds #[] c1 c2 = #[]) :
    g.stepTakeOnePerExactColorPair p #[(c1, c2)] revealedIds #[] dest .leaveInPlace cause = g := by
  have hrest : (RestPlacement.leaveInPlace != RestPlacement.leaveInPlace) = false := rfl
  unfold stepTakeOnePerExactColorPair
  simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.size_singleton]
  have h0 : (#[(c1, c2)] : Array (Color × Color))[0]? = some (c1, c2) := rfl
  have hc : (revealedIds.filter fun cid =>
      !(#[] : Array ObjectId).contains cid &&
        (g.findObject? cid).any fun o =>
          let cols := g.colors o
          cols.contains c1 && cols.contains c2 &&
            Color.all.all fun c => !cols.contains c || c == c1 || c == c2) = #[] := hempty
  rw [forIn_range_one_cp]
  simp only [Id.run_pure, h0, hc, Array.size_empty,
    Nat.zero_ne_one, ↓reduceDIte, Nat.not_lt_zero, ↓reduceIte,
    pure_bind, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true,
    hrest, Bool.false_and]

/-- CR 105.5: On a single color pair `#[(c1, c2)]`, if exactly one revealed card `cid`
matches `(c1, c2)` exactly, `stepTakeOnePerExactColorPair` automatically takes `cid`
without pausing for a prompt and moves it into `dest`. -/
theorem stepTakeOnePerExactColorPair_single_one_takes (g : Game) (p : PlayerId)
    (revealedIds : Array ObjectId) (dest : DestZoneSpec) (cause : EventCause)
    (c1 c2 : Color) (cid : ObjectId)
    (hlive : g.stillInGame p = true)
    (hone : exactColorPairCands g revealedIds #[] c1 c2 = #[cid]) :
    g.stepTakeOnePerExactColorPair p #[(c1, c2)] revealedIds #[] dest .leaveInPlace cause =
      g.withBatch (some cause) (fun g0 =>
        match g0.findObject? cid with
        | some o =>
          let nm := g0.name o
          let dstZone : Zone :=
            match dest with
            | .hand _ => .hand o.owner
            | .exile => .exile
            | .graveyard => .graveyard o.owner
            | .command => .command
            | .battlefield _ => .battlefield
            | .library _ _ _ _ => .library o.owner
          let (g', _) := g0.move cid dstZone none (actor := some p) (cause := some cause)
          let destText :=
            match dstZone with
            | .hand q => if q == p then "their hand" else s!"{g'.playerName q}'s hand"
            | .library q => if q == p then "their library" else s!"{g'.playerName q}'s library"
            | .graveyard q => if q == p then "their graveyard" else s!"{g'.playerName q}'s graveyard"
            | _ => toString dstZone
          g'.logMsg s!"{g'.playerName p} puts {nm} into {destText}"
        | none => g0) := by
  have hrest : (RestPlacement.leaveInPlace != RestPlacement.leaveInPlace) = false := rfl
  unfold stepTakeOnePerExactColorPair
  simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.size_singleton]
  have h0 : (#[(c1, c2)] : Array (Color × Color))[0]? = some (c1, c2) := rfl
  have hc : (revealedIds.filter fun cid =>
      !(#[] : Array ObjectId).contains cid &&
        (g.findObject? cid).any fun o =>
          let cols := g.colors o
          cols.contains c1 && cols.contains c2 &&
            Color.all.all fun c => !cols.contains c || c == c1 || c == c2) = #[cid] := hone
  rw [forIn_range_one_cp]
  simp only [Id.run_pure, h0, hc, Array.size_singleton, ↓reduceDIte,
    pure_bind, Array.push_empty, hrest, Bool.false_and]
  have hget : (#[cid] : Array ObjectId)[0] = cid := rfl
  have hne : (!#[cid].isEmpty) = true := rfl
  simp only [hget, hne, ↓reduceIte, Bool.false_eq_true, Id.run_pure]
  congr 1
  funext g0
  rw [← Array.forIn_toList]
  rw [show (#[cid] : Array ObjectId).toList = [cid] from rfl]
  simp only [List.forIn_cons, List.forIn_nil, bind, pure, Id.run]
  cases g0.findObject? cid <;> rfl

/-- CR 105.5: Declining a `.takeOnePerExactColorPair` choice prompt is always rejected
with an error (both when live candidates exist and when none do). -/
theorem answerChooseObjects_takeOnePerExactColorPair_decline_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (ctrl : PlayerId) (tail : Array (Color × Color)) (revealed taken : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (hact : spec.action = .takeOnePerExactColorPair ctrl tail revealed taken dest rest cause)
    (hpol : spec.policy = .range 1 1 false) :
    (answerChooseObjects g p resolvingForObj spec .decline).isOk = false := by
  unfold answerChooseObjects answerChooseObjectsGeneralDecline
  by_cases hpos : 0 < Nat.min 1 (g.liveObjectCandidates p spec).size
  · simp [hact, hpol, hpos, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  · simp [hact, hpol, hpos, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

/-- CR 105.5: Submitting an empty selection `#[]` for a `.takeOnePerExactColorPair`
prompt when at least one candidate is live is rejected with an error. -/
theorem answerChooseObjects_takeOnePerExactColorPair_empty_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (ctrl : PlayerId) (tail : Array (Color × Color)) (revealed taken : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (hact : spec.action = .takeOnePerExactColorPair ctrl tail revealed taken dest rest cause)
    (hpol : spec.policy = .range 1 1 false)
    (hlive : 0 < (g.liveObjectCandidates p spec).size) :
    answerChooseObjects g p resolvingForObj spec (.objects #[]) =
      .error s!"Choose at least {Nat.min 1 (g.liveObjectCandidates p spec).size} ({spec.prompt})" := by
  have hmin : 0 < Nat.min 1 (g.liveObjectCandidates p spec).size :=
    Nat.lt_min.mpr ⟨Nat.zero_lt_one, hlive⟩
  unfold answerChooseObjects answerChooseObjectsGeneralPick validateGeneralObjectPick
  simp [hact, hpol, hmin, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- CR 105.5: Submitting more than one distinct card for a single color pair in
`.takeOnePerExactColorPair` is rejected (`"Choose at most 1 card(s)"`). -/
theorem answerChooseObjects_takeOnePerExactColorPair_tooMany_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (ctrl : PlayerId) (tail : Array (Color × Color)) (revealed taken : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (ids : Array ObjectId)
    (hact : spec.action = .takeOnePerExactColorPair ctrl tail revealed taken dest rest cause)
    (hpol : spec.policy = .range 1 1 false)
    (hnodup : ids.toList.eraseDups.length = ids.size)
    (hgt : 1 < ids.size) :
    answerChooseObjects g p resolvingForObj spec (.objects ids) =
      .error "Choose at most 1 card(s)" := by
  unfold answerChooseObjects answerChooseObjectsGeneralPick validateGeneralObjectPick
  simp [hact, hpol, hnodup, hgt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  rfl

/-- CR 105.5: Submitting duplicate object IDs for `.takeOnePerExactColorPair` is
rejected (`"Choose each card only once"`). -/
theorem answerChooseObjects_takeOnePerExactColorPair_dup_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (ctrl : PlayerId) (tail : Array (Color × Color)) (revealed taken : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (ids : Array ObjectId)
    (hact : spec.action = .takeOnePerExactColorPair ctrl tail revealed taken dest rest cause)
    (hdup : ids.toList.eraseDups.length ≠ ids.size) :
    answerChooseObjects g p resolvingForObj spec (.objects ids) =
      .error "Choose each card only once" := by
  unfold answerChooseObjects answerChooseObjectsGeneralPick validateGeneralObjectPick
  simp [hact, hdup, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- CR 105.5: Submitting a card not in the exact-color-pair candidates (such as a
colorless, monocolored, 3-color, or wrong-pair card) is rejected (`"That object can't be chosen"`). -/
theorem answerChooseObjects_takeOnePerExactColorPair_nonCandidate_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (ctrl : PlayerId) (tail : Array (Color × Color)) (revealed taken : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (badId : ObjectId)
    (hact : spec.action = .takeOnePerExactColorPair ctrl tail revealed taken dest rest cause)
    (hpol : spec.policy = .range 1 1 false)
    (hnotCand : spec.candidates.contains badId = false) :
    answerChooseObjects g p resolvingForObj spec (.objects #[badId]) =
      .error "That object can't be chosen" := by
  have herase : (#[badId] : Array ObjectId).toList.eraseDups.length = 1 := rfl
  have hsz : (#[badId] : Array ObjectId).size = 1 := rfl
  have hminLe : Nat.min 1 (g.liveObjectCandidates p spec).size ≤ 1 := Nat.min_le_left _ _
  have hnotLt : ¬ 1 < Nat.min 1 (g.liveObjectCandidates p spec).size := Nat.not_lt.mpr hminLe
  unfold answerChooseObjects answerChooseObjectsGeneralPick validateGeneralObjectPick
  simp [hact, hpol, herase, hsz, hnotLt, hnotCand, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

/-- CR 105.5: Choosing a single valid exact-color-pair candidate `#[cid]` records
`cid` in `taken`, advances `stepTakeOnePerExactColorPair` to `tail`, and finishes
the resolution choice. -/
theorem answerChooseObjects_takeOnePerExactColorPair_valid_ok (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (ctrl : PlayerId) (tail : Array (Color × Color)) (revealed taken : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (cid : ObjectId)
    (hact : spec.action = .takeOnePerExactColorPair ctrl tail revealed taken dest rest cause)
    (hpol : spec.policy = .range 1 1 false)
    (hlz : spec.liveZone? = none)
    (hdp : spec.distinctPowers = false)
    (hdmv : spec.distinctManaValues = false)
    (hmct : spec.minCardTypes? = none)
    (hslt : spec.shareLandType = false)
    (hcand : spec.candidates.contains cid = true) :
    answerChooseObjects g p resolvingForObj spec (.objects #[cid]) =
      .ok ((g.stepTakeOnePerExactColorPair ctrl tail revealed (taken.push cid) dest rest cause).finishResolutionChoice) := by
  have herase : (#[cid] : Array ObjectId).toList.eraseDups.length = 1 := rfl
  have hsz : (#[cid] : Array ObjectId).size = 1 := rfl
  have hminLe : Nat.min 1 (g.liveObjectCandidates p spec).size ≤ 1 := Nat.min_le_left _ _
  have hnotLt : ¬ 1 < Nat.min 1 (g.liveObjectCandidates p spec).size := Nat.not_lt.mpr hminLe
  have hval : validateGeneralObjectPick g p spec
      (Nat.min 1 (g.liveObjectCandidates p spec).size) 1 false none none #[cid] = .ok () := by
    unfold validateGeneralObjectPick
    simp [herase, hsz, hnotLt, hcand, hlz, hdp, hdmv, hmct, hslt, hpol, pure, Except.pure]
  unfold answerChooseObjects answerChooseObjectsGeneralPick
  simp [hact, hpol, hval, bind, Except.bind, pure, Except.pure]

private theorem withFreshTaskScopeM_ok_cp {ε : Type} (g g1 : Game) (f : Game → Except ε Game)
    (h : f { g with taskInsertBase := some g.tasks.size } = .ok g1) :
    g.withFreshTaskScopeM f =
      .ok { g1 with taskInsertBase := g.taskInsertBase.map (remapTaskInsertBase g.tasks g1.tasks) } := by
  unfold withFreshTaskScopeM withFreshTaskScopeReturnM
  simp [h, bind, Except.bind, pure, Except.pure]

private theorem withFreshTaskScopeM_error_cp {ε : Type} (g : Game) (e : ε) (f : Game → Except ε Game)
    (h : f { g with taskInsertBase := some g.tasks.size } = .error e) :
    g.withFreshTaskScopeM f = .error e := by
  unfold withFreshTaskScopeM withFreshTaskScopeReturnM
  simp [h, bind, Except.bind]

private theorem answerResolutionChoice_chooseObjects_reduce_cp (g : Game) (p : PlayerId)
    (spec : ObjectChoiceSpec) (answer : ChoiceAnswer)
    (hpending : g.pending = .resolutionChoice p (.chooseObjects spec)) :
    g.answerResolutionChoice p answer =
      g.withFreshTaskScopeM (fun g0 =>
        let g1 := g0.change (.pending .none)
        let resolvingForObj :=
          g1.resolvingAbility <|>
            g1.resolvingSpell <|>
            (g1.currentResolvingContext?.bind Prod.fst)
        g1.answerChooseObjects p resolvingForObj spec answer) := by
  unfold answerResolutionChoice
  rw [hpending]
  have hpne : (p != p) = false := by
    cases p with
    | mk n =>
      change (!(n == n)) = false
      simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte]

/-- CR 105.5: Through `answerResolutionChoice`, declining a pending
`.takeOnePerExactColorPair` prompt is always rejected. -/
theorem answerResolutionChoice_takeOnePerExactColorPair_decline_error (g : Game) (p : PlayerId)
    (spec : ObjectChoiceSpec)
    (ctrl : PlayerId) (tail : Array (Color × Color)) (revealed taken : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (hpending : g.pending = .resolutionChoice p (.chooseObjects spec))
    (hact : spec.action = .takeOnePerExactColorPair ctrl tail revealed taken dest rest cause)
    (hpol : spec.policy = .range 1 1 false) :
    (g.answerResolutionChoice p .decline).isOk = false := by
  rw [answerResolutionChoice_chooseObjects_reduce_cp g p spec .decline hpending]
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  let res := g1.resolvingAbility <|> g1.resolvingSpell <|> (g1.currentResolvingContext?.bind Prod.fst)
  have herr := answerChooseObjects_takeOnePerExactColorPair_decline_error g1 p res spec
    ctrl tail revealed taken dest rest cause hact hpol
  cases hres : answerChooseObjects g1 p res spec .decline with
  | error e =>
    rw [withFreshTaskScopeM_error_cp g e _ hres]
    rfl
  | ok g' =>
    rw [hres] at herr
    exact Bool.noConfusion herr

/-- CR 105.5: Through `answerResolutionChoice`, choosing a valid exact-color-pair
candidate succeeds. -/
theorem answerResolutionChoice_takeOnePerExactColorPair_valid_ok (g : Game) (p : PlayerId)
    (spec : ObjectChoiceSpec)
    (ctrl : PlayerId) (tail : Array (Color × Color)) (revealed taken : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (cid : ObjectId)
    (hpending : g.pending = .resolutionChoice p (.chooseObjects spec))
    (hact : spec.action = .takeOnePerExactColorPair ctrl tail revealed taken dest rest cause)
    (hpol : spec.policy = .range 1 1 false)
    (hlz : spec.liveZone? = none)
    (hdp : spec.distinctPowers = false)
    (hdmv : spec.distinctManaValues = false)
    (hmct : spec.minCardTypes? = none)
    (hslt : spec.shareLandType = false)
    (hcand : spec.candidates.contains cid = true) :
    (g.answerResolutionChoice p (.objects #[cid])).isOk = true := by
  rw [answerResolutionChoice_chooseObjects_reduce_cp g p spec (.objects #[cid]) hpending]
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  let res := g1.resolvingAbility <|> g1.resolvingSpell <|> (g1.currentResolvingContext?.bind Prod.fst)
  have hstep := answerChooseObjects_takeOnePerExactColorPair_valid_ok g1 p res spec
    ctrl tail revealed taken dest rest cause cid hact hpol hlz hdp hdmv hmct hslt hcand
  rw [withFreshTaskScopeM_ok_cp g _ _ hstep]
  rfl

/-- CR 105.5: Through `applyActionFor`, `Action.decline` on a pending
`.takeOnePerExactColorPair` prompt is rejected. -/
theorem applyActionFor_decline_takeOnePerExactColorPair_error (g : Game) (p : PlayerId)
    (spec : ObjectChoiceSpec)
    (ctrl : PlayerId) (tail : Array (Color × Color)) (revealed taken : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (hpending : g.pending = .resolutionChoice p (.chooseObjects spec))
    (hact : spec.action = .takeOnePerExactColorPair ctrl tail revealed taken dest rest cause)
    (hpol : spec.policy = .range 1 1 false) :
    (g.applyActionFor p .decline).isOk = false := by
  unfold applyActionFor
  rw [hpending]
  exact answerResolutionChoice_takeOnePerExactColorPair_decline_error g p spec ctrl tail revealed
    taken dest rest cause hpending hact hpol

/-- CR 105.5: Through `applyActionFor`, `Action.choosePermanents #[cid]` on a pending
`.takeOnePerExactColorPair` prompt succeeds for any valid exact-color-pair candidate. -/
theorem applyActionFor_choosePermanents_takeOnePerExactColorPair_valid_ok (g : Game) (p : PlayerId)
    (spec : ObjectChoiceSpec)
    (ctrl : PlayerId) (tail : Array (Color × Color)) (revealed taken : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause)
    (cid : ObjectId)
    (hpending : g.pending = .resolutionChoice p (.chooseObjects spec))
    (hact : spec.action = .takeOnePerExactColorPair ctrl tail revealed taken dest rest cause)
    (hpol : spec.policy = .range 1 1 false)
    (hlz : spec.liveZone? = none)
    (hdp : spec.distinctPowers = false)
    (hdmv : spec.distinctManaValues = false)
    (hmct : spec.minCardTypes? = none)
    (hslt : spec.shareLandType = false)
    (hcand : spec.candidates.contains cid = true) :
    (g.applyActionFor p (.choosePermanents #[cid])).isOk = true := by
  unfold applyActionFor
  rw [hpending]
  exact answerResolutionChoice_takeOnePerExactColorPair_valid_ok g p spec ctrl tail revealed
    taken dest rest cause cid hpending hact hpol hlz hdp hdmv hmct hslt hcand

/-! ### 6. As-Enters Two-Colors, Tier/Remap, Zone-Change Reset & Face-Down Masking (CR 105.5 / 400.7 / 614.1c / 616.1e / 708.2a / 734.1) -/

/-- CR 105.5 / 614.1c / 616.1e: Applying an `.asEntersChooseTwoColors` replacement
with distinct colors `c1 ≠ c2` records a valid color pair (`isColorPair = true`,
`count = 2`) on `cur.status.chosenColors`. -/
theorem applyEtbCandidateChoice_asEntersChooseTwoColors_isColorPair (st : EtbLoopState)
    (oid : ObjectId) (c1 c2 : Color) (hne : c1 ≠ c2) :
    (applyEtbCandidateChoice st (.asEntersChooseTwoColors oid c1 c2)).1.cur.status.chosenColors =
      ColorSet.ofList [c1, c2] ∧
    (applyEtbCandidateChoice st (.asEntersChooseTwoColors oid c1 c2)).1.cur.status.chosenColors.isColorPair = true ∧
    (applyEtbCandidateChoice st (.asEntersChooseTwoColors oid c1 c2)).1.cur.status.chosenColors.count = 2 := by
  have hp : (ColorSet.ofList [c1, c2]).isColorPair = true :=
    (ColorSet.ofList_pair_isColorPair_iff c1 c2).mpr hne
  exact ⟨rfl, hp, (ColorSet.isColorPair_iff _).mp hp⟩

private theorem array_push_eq_append_cp {α : Type} (xs : Array α) (x : α) :
    xs.push x = xs ++ #[x] := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    by_cases hlt : i < xs.size
    · simp [Array.getElem_push_lt hlt]
    · have heq : i = xs.size := by simp at hi1; omega
      subst heq
      simp

private theorem array_toArray_append_cp {α : Type} (xs ys : List α) :
    xs.toArray ++ ys.toArray = (xs ++ ys).toArray := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    by_cases hlt : i < xs.length
    · simp [List.getElem_append_left hlt]
    · have hle : xs.length ≤ i := Nat.le_of_not_lt hlt
      simp [List.getElem_append_right hle]

private theorem forIn_array_toArray_cp {α β : Type} (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) xs.toArray init f = ForIn.forIn (m := Id) xs init f := by
  rw [← Array.forIn_toList]

private theorem forIn_list_nil_cp {α β : Type} (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) ([] : List α) init f = pure init := rfl

private theorem forIn_list_cons_cp {α β : Type} (x : α) (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) (x :: xs) init f =
      match (f x init).run with
      | .done b => pure b
      | .yield b => ForIn.forIn (m := Id) xs b f := by
  change forIn (x :: xs) init f = _
  rw [List.forIn_cons]
  rfl

/-- The ten canonical `ReplacementSpec`s emitted by `collectEtbSelfInteractive`
for `"As this permanent enters, choose two colors"` (CR 105.5 / 614.1c / 616.1e). -/
def asEntersTwoColorsSpecs (oid : ObjectId) (ctrl : PlayerId) : Array ReplacementSpec :=
  allTenColorPairs.map fun (c1, c2) =>
    { id := { kind := .asEntersChooseTwoColors c1 c2, object := some oid, player := some ctrl }
      source := some oid
      controller := some ctrl
      affectedPlayer := ctrl
      kind := .asEntersChooseTwoColors oid c1 c2 }

/-- The ten canonical `ReplacementId`s offered in `Pending.chooseReplacement`
for `"As this permanent enters, choose two colors"` (CR 105.5 / 614.1c / 616.1e). -/
def asEntersTwoColorsChoices (oid : ObjectId) (ctrl : PlayerId) : Array ReplacementId :=
  allTenColorPairs.map fun (c1, c2) =>
    { kind := .asEntersChooseTwoColors c1 c2, object := some oid, player := some ctrl }

/-- The ten canonical `ReplacementCandidate`s entering `selectNextReplacementStep`
for `"As this permanent enters, choose two colors"` (CR 105.5 / 616.1e). -/
def asEntersTwoColorsCandidates (oid : ObjectId) (ctrl : PlayerId) : Array ReplacementCandidate :=
  (asEntersTwoColorsSpecs oid ctrl).map fun s => (ReplacementOrPrevention.replacement s).toCandidate

/-- CR 105.5: Mapping `.id` over `asEntersTwoColorsSpecs` yields `asEntersTwoColorsChoices`. -/
theorem asEntersTwoColorsSpecs_map_id (oid : ObjectId) (ctrl : PlayerId) :
    (asEntersTwoColorsSpecs oid ctrl).map (·.id) = asEntersTwoColorsChoices oid ctrl := by
  unfold asEntersTwoColorsSpecs asEntersTwoColorsChoices
  rw [Array.map_map]
  rfl

/-- CR 105.5: `asEntersTwoColorsChoices` has exact size 10. -/
theorem asEntersTwoColorsChoices_size (oid : ObjectId) (ctrl : PlayerId) :
    (asEntersTwoColorsChoices oid ctrl).size = 10 := by
  simp [asEntersTwoColorsChoices, allTenColorPairs_size]

private theorem asEntersTwoColorsCandidates_size_cp (oid : ObjectId) (ctrl : PlayerId) :
    (asEntersTwoColorsCandidates oid ctrl).size = 10 := by
  simp [asEntersTwoColorsCandidates, asEntersTwoColorsSpecs, allTenColorPairs_size]

/-- CR 105.5: For every `idx < 10`, indexing `asEntersTwoColorsChoices oid ctrl`
yields the `idx`-th distinct color pair from `allTenColorPairs`, whose two colors
are distinct and form a valid color pair (`isColorPair = true`). -/
theorem asEntersTwoColorsChoices_getElem?_lt (oid : ObjectId) (ctrl : PlayerId)
    (idx : Nat) (hlt : idx < 10) :
    let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
    (asEntersTwoColorsChoices oid ctrl)[idx]? =
      some { kind := .asEntersChooseTwoColors pair.1 pair.2, object := some oid, player := some ctrl } ∧
    pair.1 ≠ pair.2 ∧
    (ColorSet.ofList [pair.1, pair.2]).isColorPair = true := by
  have hlt' : idx < allTenColorPairs.size := by simpa [allTenColorPairs_size] using hlt
  have hmem : allTenColorPairs[idx]'hlt' ∈ allTenColorPairs.toList :=
    Array.mem_def.mp (Array.getElem_mem hlt')
  have hne : (allTenColorPairs[idx]'hlt').1 ≠ (allTenColorPairs[idx]'hlt').2 :=
    allTenColorPairs_distinct_colors _ hmem
  have hp : (ColorSet.ofList [(allTenColorPairs[idx]'hlt').1, (allTenColorPairs[idx]'hlt').2]).isColorPair = true :=
    (ColorSet.ofList_pair_isColorPair_iff _ _).mpr hne
  refine ⟨?_, hne, hp⟩
  unfold asEntersTwoColorsChoices
  rw [Array.getElem?_map, Array.getElem?_eq_getElem hlt']
  rfl

/-- CR 105.5: Any mode index `idx ≥ 10` is out of bounds for `asEntersTwoColorsChoices`. -/
theorem asEntersTwoColorsChoices_getElem?_ge (oid : ObjectId) (ctrl : PlayerId)
    (idx : Nat) (hge : 10 ≤ idx) :
    (asEntersTwoColorsChoices oid ctrl)[idx]? = none :=
  Array.getElem?_eq_none (by simpa [asEntersTwoColorsChoices_size] using hge)

private theorem nat_beq_comm_cp (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem twoColors_replId_beq_self_cp (c1 c2 : Color) (oid : ObjectId) (ctrl : PlayerId) :
    (({ kind := .asEntersChooseTwoColors c1 c2, object := some oid, player := some ctrl } : ReplacementId) ==
     { kind := .asEntersChooseTwoColors c1 c2, object := some oid, player := some ctrl }) = true := by
  cases oid with | mk n =>
  cases ctrl with | mk m =>
  have hk : (ReplacementEffectKind.asEntersChooseTwoColors c1 c2 ==
      ReplacementEffectKind.asEntersChooseTwoColors c1 c2) = true := by
    cases c1 <;> cases c2 <;> decide
  have ho : ((some (ObjectId.mk n) : Option ObjectId) == some ⟨n⟩) = true := by
    change (n == n) = true; simp
  have hp : ((some (PlayerId.mk m) : Option PlayerId) == some ⟨m⟩) = true := by
    change (m == m) = true; simp
  change ((ReplacementEffectKind.asEntersChooseTwoColors c1 c2 ==
      ReplacementEffectKind.asEntersChooseTwoColors c1 c2) &&
    (((some (ObjectId.mk n) : Option ObjectId) == some ⟨n⟩) &&
    (((none : Option ObjectId) == none) &&
    (((some (PlayerId.mk m) : Option PlayerId) == some ⟨m⟩) &&
    (((none : Option CounterKind) == none) &&
    (((none : Option EffectId) == none) && (0 == 0))))))) = true
  simp [hk, ho, hp]

private theorem twoColors_replId_beq_ne_cp (a1 a2 b1 b2 : Color) (oid : ObjectId) (ctrl : PlayerId)
    (hne : a1 ≠ b1 ∨ a2 ≠ b2) :
    (({ kind := .asEntersChooseTwoColors a1 a2, object := some oid, player := some ctrl } : ReplacementId) ==
     { kind := .asEntersChooseTwoColors b1 b2, object := some oid, player := some ctrl }) = false := by
  have hk : (ReplacementEffectKind.asEntersChooseTwoColors a1 a2 ==
      ReplacementEffectKind.asEntersChooseTwoColors b1 b2) = false := by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      first | (exfalso; rcases hne with h | h <;> exact h rfl) | decide
  change ((ReplacementEffectKind.asEntersChooseTwoColors a1 a2 ==
      ReplacementEffectKind.asEntersChooseTwoColors b1 b2) && _) = false
  rw [hk]; rfl

private theorem replId_beq_symm_kind_cp (c1 c2 : Color) (bk : ReplacementEffectKind) :
    (ReplacementEffectKind.asEntersChooseTwoColors c1 c2 == bk) =
    (bk == ReplacementEffectKind.asEntersChooseTwoColors c1 c2) := by
  cases bk <;> try rfl
  rename_i bc1 bc2
  cases c1 <;> cases c2 <;> cases bc1 <;> cases bc2 <;> decide

private theorem opt_objId_beq_symm_cp (a b : Option ObjectId) : (a == b) = (b == a) := by
  cases a with
  | none => cases b <;> rfl
  | some x => cases x with | mk nx => cases b with | none => rfl | some y => cases y with | mk ny => exact nat_beq_comm_cp nx ny

private theorem opt_playerId_beq_symm_cp (a b : Option PlayerId) : (a == b) = (b == a) := by
  cases a with
  | none => cases b <;> rfl
  | some x => cases x with | mk nx => cases b with | none => rfl | some y => cases y with | mk ny => exact nat_beq_comm_cp nx ny

private theorem twoColors_replId_beq_symm_cp (c1 c2 : Color) (oid : ObjectId) (ctrl : PlayerId)
    (b : ReplacementId) :
    (({ kind := .asEntersChooseTwoColors c1 c2, object := some oid, player := some ctrl } : ReplacementId) == b) =
    (b == { kind := .asEntersChooseTwoColors c1 c2, object := some oid, player := some ctrl }) := by
  cases b with | mk bk bo bg bp bck be bai =>
  change (ReplacementEffectKind.asEntersChooseTwoColors c1 c2 == bk &&
    ((some oid == bo) && (((none : Option ObjectId) == bg) &&
    ((some ctrl == bp) && (((none : Option CounterKind) == bck) &&
    (((none : Option EffectId) == be) && (0 == bai))))))) =
    (bk == ReplacementEffectKind.asEntersChooseTwoColors c1 c2 &&
    ((bo == some oid) && ((bg == (none : Option ObjectId)) &&
    ((bp == some ctrl) && ((bck == (none : Option CounterKind)) &&
    ((be == (none : Option EffectId)) && (bai == 0)))))))
  rw [replId_beq_symm_kind_cp, opt_objId_beq_symm_cp (some oid) bo,
    opt_objId_beq_symm_cp none bg, opt_playerId_beq_symm_cp (some ctrl) bp, nat_beq_comm_cp 0 bai]
  cases bck <;> cases be <;> rfl

private theorem replId_beq_twoColors_false_of_ne_kind_cp (k : ReplacementEffectKind)
    (o1 g1 : Option ObjectId) (p1 : Option PlayerId) (ck1 : Option CounterKind)
    (e1 : Option EffectId) (ai1 : Nat) (c1 c2 : Color) (oid : ObjectId) (ctrl : PlayerId)
    (hk : (k == .asEntersChooseTwoColors c1 c2) = false) :
    (({ kind := k, object := o1, grantor := g1, player := p1, counterKind := ck1, effectId := e1, abilityIdx := ai1 } : ReplacementId) ==
     { kind := .asEntersChooseTwoColors c1 c2, object := some oid, player := some ctrl }) = false := by
  change ((k == .asEntersChooseTwoColors c1 c2) &&
    ((o1 == some oid) && ((g1 == none) && ((p1 == some ctrl) && ((ck1 == none) && ((e1 == none) && (ai1 == 0))))))) = false
  rw [hk]; rfl

private theorem asEntersTwoColorsChoices_any_false_cp (oid : ObjectId) (ctrl : PlayerId)
    (f : ReplacementId → Bool)
    (hf : ∀ pair ∈ allTenColorPairs.toList,
      f { kind := .asEntersChooseTwoColors pair.1 pair.2, object := some oid, player := some ctrl } = false) :
    (asEntersTwoColorsChoices oid ctrl).any f = false := by
  rw [← Array.any_toList]
  unfold asEntersTwoColorsChoices
  rw [Array.toList_map, List.any_map, List.any_eq_false]
  intro pair hmem
  simpa [Function.comp] using hf pair hmem

/-- CR 105.5: Every indexed element `idx < 10` of `asEntersTwoColorsChoices` is
contained in `asEntersTwoColorsChoices`. -/
theorem asEntersTwoColorsChoices_contains_getElem (oid : ObjectId) (ctrl : PlayerId)
    (idx : Nat) (hlt : idx < 10) :
    let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
    (asEntersTwoColorsChoices oid ctrl).contains
      { kind := .asEntersChooseTwoColors pair.1 pair.2, object := some oid, player := some ctrl } = true := by
  dsimp only
  rw [EvalExpr.array_contains_eq_any_cp, Array.any_eq_true]
  refine ⟨idx, by simpa [asEntersTwoColorsChoices_size] using hlt, ?_⟩
  have hget : (asEntersTwoColorsChoices oid ctrl)[idx]'(by simpa [asEntersTwoColorsChoices_size] using hlt) =
      { kind := .asEntersChooseTwoColors
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2,
        object := some oid, player := some ctrl } := by
    unfold asEntersTwoColorsChoices
    simp
  rw [hget]
  exact twoColors_replId_beq_self_cp _ _ oid ctrl

/-- CR 105.5: Choosing the same color twice (`.asEntersChooseTwoColors c c`) is
never among the ten `asEntersTwoColorsChoices` replacement IDs. -/
theorem asEntersTwoColorsChoices_not_contains_same_color (oid : ObjectId) (ctrl : PlayerId)
    (c : Color) :
    (asEntersTwoColorsChoices oid ctrl).contains
      { kind := .asEntersChooseTwoColors c c, object := some oid, player := some ctrl } = false := by
  rw [EvalExpr.array_contains_eq_any_cp]
  apply asEntersTwoColorsChoices_any_false_cp
  intro pair hmem
  have hne : pair.1 ≠ pair.2 := allTenColorPairs_distinct_colors pair hmem
  have hpairNe : c ≠ pair.1 ∨ c ≠ pair.2 := by
    by_cases h1 : c = pair.1
    · exact Or.inr (fun h2 => hne (h1.symm.trans h2))
    · exact Or.inl h1
  exact twoColors_replId_beq_ne_cp c c pair.1 pair.2 oid ctrl hpairNe

/-- CR 105.5 / 614.1c / 616.1e: `collectEtbSelfInteractive` for
`"As this permanent enters, choose two colors"` emits exactly `asEntersTwoColorsSpecs cur.id ctrl`. -/
theorem collectEtbSelfInteractive_twoColors_eq_specs
    (g board : Game) (cur curBf : GameObject) (ctrl : PlayerId)
    (curOrder : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (hface : cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hunchosen : cur.status.chosenColors.isColorless = true) :
    collectEtbSelfInteractive g board cur curBf ctrl #[.asEntersChoose .twoColors] #[] curOrder
      preBfOk originStackId? coEnteringIds #[] =
      asEntersTwoColorsSpecs cur.id ctrl := by
  unfold collectEtbSelfInteractive asEntersTwoColorsSpecs allTenColorPairs
  simp only [hface, hnotBattle, hdev1, hdev2, hdev3, hriot, hunleash, hunchosen,
    Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte,
    Array.map_empty, Array.append_empty, Array.any_empty,
    forIn_array_toArray_cp, forIn_list_cons_cp, forIn_list_nil_cp, forIn_range_zero_cp,
    pure_bind, Id.run_pure]
  simp only [array_push_eq_append_cp, array_toArray_append_cp,
    List.cons_append, List.nil_append]
  simp [Array.map]

/-- CR 105.5 / 614.1c / 616.1e: Every candidate emitted by `collectEtbSelfInteractive`
for `"As this permanent enters, choose two colors"` chooses two distinct colors
forming a valid CR 105.5 color pair, and there are exactly 10 such candidates. -/
theorem collectEtbSelfInteractive_twoColors_all_isColorPair
    (g board : Game) (cur curBf : GameObject) (ctrl : PlayerId)
    (curOrder : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (hface : cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hunchosen : cur.status.chosenColors.isColorless = true) :
    let out := collectEtbSelfInteractive g board cur curBf ctrl #[.asEntersChoose .twoColors] #[] curOrder
      preBfOk originStackId? coEnteringIds #[]
    out.size = 10 ∧
    ∀ sp ∈ out.toList,
      ∃ c1 c2 : Color, c1 ≠ c2 ∧
        sp.kind = .asEntersChooseTwoColors cur.id c1 c2 ∧
        (ColorSet.ofList [c1, c2]).isColorPair = true := by
  have hout := collectEtbSelfInteractive_twoColors_eq_specs g board cur curBf ctrl curOrder
    preBfOk originStackId? coEnteringIds hface hnotBattle hdev1 hdev2 hdev3 hriot hunleash hunchosen
  dsimp only
  rw [hout]
  unfold asEntersTwoColorsSpecs
  refine ⟨by simp [allTenColorPairs_size], ?_⟩
  intro sp hsp
  rw [Array.toList_map, List.mem_map] at hsp
  rcases hsp with ⟨⟨c1, c2⟩, hmem, rfl⟩
  have hne : c1 ≠ c2 := allTenColorPairs_distinct_colors (c1, c2) hmem
  exact ⟨c1, c2, hne, rfl, (ColorSet.ofList_pair_isColorPair_iff c1 c2).mpr hne⟩

/-- CR 105.5 / 614.5 / 616.1e: Once `cur.status.chosenColors` is already set to a
color pair (`isColorPair = true`, hence not colorless), `collectEtbSelfInteractive`
does not offer `.asEntersChoose .twoColors` again. -/
theorem collectEtbSelfInteractive_twoColors_alreadyChosen_noop
    (g board : Game) (cur curBf : GameObject) (ctrl : PlayerId)
    (curApplied curOrder : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (specs : Array ReplacementSpec)
    (hface : cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hbuddy : (board.currentKeywords curBf).contains (.simple (.playtest .buddyList)) = false)
    (hamp : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isAmplify).amplifyValues curBf = #[])
    (hpair : cur.status.chosenColors.isColorPair = true) :
    collectEtbSelfInteractive g board cur curBf ctrl #[.asEntersChoose .twoColors] curApplied curOrder
      preBfOk originStackId? coEnteringIds specs = specs := by
  have hnc : cur.status.chosenColors.isColorless = false :=
    ColorSet.isColorPair_implies_not_colorless _ hpair
  unfold collectEtbSelfInteractive
  simp only [hface, hnotBattle, hdev1, hdev2, hdev3, hriot, hunleash, hbuddy, hamp, hnc,
    Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte,
    Array.map_empty, Array.append_empty,
    forIn_array_toArray_cp, forIn_list_cons_cp, forIn_list_nil_cp, forIn_range_zero_cp,
    pure_bind, Id.run_pure]
  split <;> rfl

/-- CR 105.5 / 614.5 / 616.1e: Once any `.asEntersChooseTwoColors` replacement for
`cur.id` is already recorded in `curApplied`, `collectEtbSelfInteractive` does not
re-emit `.asEntersChoose .twoColors`. -/
theorem collectEtbSelfInteractive_twoColors_alreadyApplied_noop
    (g board : Game) (cur curBf : GameObject) (ctrl : PlayerId)
    (curApplied curOrder : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (specs : Array ReplacementSpec) (rid : ReplacementId) (c1 c2 : Color)
    (hface : cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hbuddy : (board.currentKeywords curBf).contains (.simple (.playtest .buddyList)) = false)
    (hamp : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isAmplify).amplifyValues curBf = #[])
    (hmem : rid ∈ curApplied)
    (hobj : rid.object = some cur.id)
    (hkind : rid.kind = .asEntersChooseTwoColors c1 c2) :
    collectEtbSelfInteractive g board cur curBf ctrl #[.asEntersChoose .twoColors] curApplied curOrder
      preBfOk originStackId? coEnteringIds specs = specs := by
  unfold collectEtbSelfInteractive
  simp only [hface, hnotBattle, hdev1, hdev2, hdev3, hriot, hunleash, hbuddy, hamp,
    Bool.not_false, Bool.false_and, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte,
    Array.map_empty, Array.append_empty,
    forIn_array_toArray_cp, forIn_list_cons_cp, forIn_list_nil_cp, forIn_range_zero_cp,
    pure_bind, Id.run_pure]
  split
  · rename_i b heq
    split at heq <;> simp at heq
  · rename_i b heq
    split at heq
    · rename_i hcond
      exfalso
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      have hfalse := Array.any_eq_false.mp hcond.2
      obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hmem
      have hiF := hfalse i hi
      have hid : (cur.id == cur.id) = true := by
        cases cur.id with | mk n => change (n == n) = true; simp
      simp [hget, hobj, hkind, hid] at hiF
    · simp only [Id.run_pure, ForInStep.yield.injEq] at heq
      subst heq
      simp only [Bool.not_false, Bool.true_and, ↓reduceIte, pure_bind]
      split <;> rfl

/-- CR 105.5 / 616.1e: `ReplacementKind.asEntersChooseTwoColors` belongs to the
CR 616.1e self-replacement choice commutation class `.choose616e`. -/
theorem classifyReplKind_asEntersChooseTwoColors (oid : ObjectId) (c1 c2 : Color) :
    classifyReplKind (.asEntersChooseTwoColors oid c1 c2) = .choose616e := rfl

private theorem selectNextReplacementStep_twoColors_eq_pool_cp (g : Game)
    (oid : ObjectId) (ctrl : PlayerId) (order : Array ReplacementId)
    (hlive : g.stillInGame ctrl = true) :
    g.selectNextReplacementStep (asEntersTwoColorsCandidates oid ctrl) #[] order =
      selectReplacementFromPool (asEntersTwoColorsCandidates oid ctrl) ctrl order := by
  have htoList : (asEntersTwoColorsCandidates oid ctrl).toList =
      allTenColorPairs.toList.map (fun (c1, c2) =>
        (ReplacementOrPrevention.replacement
          { id := { kind := .asEntersChooseTwoColors c1 c2, object := some oid, player := some ctrl }
            source := some oid, controller := some ctrl, affectedPlayer := ctrl
            kind := .asEntersChooseTwoColors oid c1 c2 }).toCandidate) := by
    unfold asEntersTwoColorsCandidates asEntersTwoColorsSpecs
    rw [Array.toList_map, Array.toList_map, List.map_map]
    rfl
  have hunapp :
      (asEntersTwoColorsCandidates oid ctrl).filter
        (fun c => !(#[] : Array ReplacementId).contains c.id) =
        asEntersTwoColorsCandidates oid ctrl := by
    rw [← Array.toList_inj, Array.toList_filter]
    rw [List.filter_eq_self]
    intro _ _
    rw [EvalExpr.array_contains_eq_any_cp, ← Array.any_toList]
    rfl
  have hmin :
      (asEntersTwoColorsCandidates oid ctrl).foldl
        (fun m (c : ReplacementCandidate) => min m c.tier.rank) 100 =
        ReplacementTier.other.rank := by
    rw [← Array.foldl_toList, htoList]
    unfold allTenColorPairs
    simp [ReplacementOrPrevention.toCandidate, ReplacementKind.tier, ReplacementTier.rank]
  have hinTier :
      (asEntersTwoColorsCandidates oid ctrl).filter
        (fun (c : ReplacementCandidate) => c.tier.rank == ReplacementTier.other.rank) =
        asEntersTwoColorsCandidates oid ctrl := by
    rw [← Array.toList_inj, Array.toList_filter, htoList]
    rw [List.filter_eq_self]
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨⟨_, _⟩, _, rfl⟩
    rfl
  have hpos : 0 < (asEntersTwoColorsCandidates oid ctrl).size := by
    rw [asEntersTwoColorsCandidates_size_cp]; omega
  have heffCtrl : ∀ c ∈ (asEntersTwoColorsCandidates oid ctrl).toList, c.affectedPlayer = ctrl := by
    intro c hc
    rw [htoList, List.mem_map] at hc
    rcases hc with ⟨⟨_, _⟩, _, rfl⟩
    rfl
  have hctrlBeq : (ctrl == ctrl) = true := by
    cases ctrl with | mk n => change (n == n) = true; simp
  unfold selectNextReplacementStep
  simp only [hunapp, hpos, ↓reduceDIte, hmin, hinTier]
  cases hch : g.apnapPlayers.find? (fun p =>
      (asEntersTwoColorsCandidates oid ctrl).any fun c =>
        (if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer) == p) with
  | none =>
    have h0 : ((asEntersTwoColorsCandidates oid ctrl)[0]'hpos).affectedPlayer = ctrl :=
      heffCtrl _ (Array.mem_def.mp (Array.getElem_mem hpos))
    simp only [h0, hlive, ↓reduceIte, Option.getD_none]
  | some p =>
    have hfound := Array.find?_eq_some_iff_getElem.mp hch
    have hany := hfound.1
    rw [Array.any_eq_true] at hany
    rcases hany with ⟨i, hi, hmatch⟩
    have hci : ((asEntersTwoColorsCandidates oid ctrl)[i]'hi).affectedPlayer = ctrl :=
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
        (asEntersTwoColorsCandidates oid ctrl).filter (fun c =>
          (if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer) == ctrl) =
        asEntersTwoColorsCandidates oid ctrl := by
      rw [← Array.toList_inj, Array.toList_filter]
      rw [List.filter_eq_self]
      intro c hc
      rw [heffCtrl c hc, hlive]
      simpa using hctrlBeq
    simp only [Option.getD_some, hpool]

/-- CR 105.5 / 616.1e: With no chosen replacement preference (`order = #[]`),
`selectNextReplacementStep` on the ten collected as-enters two-colors candidates
opens a CR 616.1 replacement choice prompt offering the exact ten color pairs
(`asEntersTwoColorsChoices oid ctrl`). -/
theorem selectNextReplacementStep_twoColors_no_order_needChoice (g : Game)
    (oid : ObjectId) (ctrl : PlayerId) (hlive : g.stillInGame ctrl = true) :
    g.selectNextReplacementStep (asEntersTwoColorsCandidates oid ctrl) #[] #[] =
      .needChoice ctrl (asEntersTwoColorsChoices oid ctrl) #[] := by
  rw [selectNextReplacementStep_twoColors_eq_pool_cp g oid ctrl #[] hlive]
  have htoList : (asEntersTwoColorsCandidates oid ctrl).toList =
      allTenColorPairs.toList.map (fun (c1, c2) =>
        (ReplacementOrPrevention.replacement
          { id := { kind := .asEntersChooseTwoColors c1 c2, object := some oid, player := some ctrl }
            source := some oid, controller := some ctrl, affectedPlayer := ctrl
            kind := .asEntersChooseTwoColors oid c1 c2 }).toCandidate) := by
    unfold asEntersTwoColorsCandidates asEntersTwoColorsSpecs
    rw [Array.toList_map, Array.toList_map, List.map_map]
    rfl
  have hlt0 : 0 < (asEntersTwoColorsCandidates oid ctrl).size := by
    rw [asEntersTwoColorsCandidates_size_cp]; omega
  have hlt1 : 1 < (asEntersTwoColorsCandidates oid ctrl).size := by
    rw [asEntersTwoColorsCandidates_size_cp]; omega
  have he0 : (asEntersTwoColorsCandidates oid ctrl)[0]'hlt0 =
      (ReplacementOrPrevention.replacement
        { id := { kind := .asEntersChooseTwoColors .white .blue, object := some oid, player := some ctrl }
          source := some oid, controller := some ctrl, affectedPlayer := ctrl
          kind := .asEntersChooseTwoColors oid .white .blue }).toCandidate := by
    unfold asEntersTwoColorsCandidates asEntersTwoColorsSpecs allTenColorPairs; simp
  have he1 : (asEntersTwoColorsCandidates oid ctrl)[1]'hlt1 =
      (ReplacementOrPrevention.replacement
        { id := { kind := .asEntersChooseTwoColors .white .black, object := some oid, player := some ctrl }
          source := some oid, controller := some ctrl, affectedPlayer := ctrl
          kind := .asEntersChooseTwoColors oid .white .black }).toCandidate := by
    unfold asEntersTwoColorsCandidates asEntersTwoColorsSpecs allTenColorPairs; simp
  unfold selectReplacementFromPool
  have hord : (#[] : Array ReplacementId).findSome?
      (fun prefId => (asEntersTwoColorsCandidates oid ctrl).find? fun c =>
        c.id == prefId || (prefId.counterKind.isNone && c.id.counterKind.isSome && { c.id with counterKind := none } == prefId)) = none := rfl
  have hnonPrompts :
      (asEntersTwoColorsCandidates oid ctrl).filter (fun c =>
        !(c.id.kind == .asEntersChooseCreatureTypePrompt ||
          c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
          c.id.kind == .asEntersChooseCardNamePrompt ||
          c.id.kind == .asEntersChooseAnyCardNamePrompt ||
          c.id.kind == .asEntersPayLifePrompt)) =
      asEntersTwoColorsCandidates oid ctrl := by
    rw [← Array.toList_inj, Array.toList_filter, htoList]
    rw [List.filter_eq_self]
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨⟨_, _⟩, _, rfl⟩
    rfl
  have hnotOpen :
      (asEntersTwoColorsCandidates oid ctrl).any (fun c =>
        c.id.kind == .asEntersChooseCreatureTypePrompt ||
        c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
        c.id.kind == .asEntersChooseCardNamePrompt ||
        c.id.kind == .asEntersChooseAnyCardNamePrompt ||
        c.id.kind == .asEntersPayLifePrompt) = false := by
    rw [← Array.any_toList, htoList, List.any_map, List.any_eq_false]
    intro ⟨_, _⟩ _
    dsimp only [Function.comp_apply, ReplacementOrPrevention.toCandidate]
    exact Bool.false_ne_true
  have hnoComm :
      (asEntersTwoColorsCandidates oid ctrl).find? (fun d =>
        (asEntersTwoColorsCandidates oid ctrl).all (fun e =>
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
    have hdL : d ∈ (asEntersTwoColorsCandidates oid ctrl).toList := Array.mem_def.mp hd
    rw [htoList, List.mem_map] at hdL
    rcases hdL with ⟨⟨d1, d2⟩, _, rfl⟩
    by_cases h0 : (d1, d2) = (.white, .blue)
    · have h1 := hall 1 hlt1
      rw [he1] at h1
      cases h0
      have hneq :
          (({ kind := .asEntersChooseTwoColors .white .blue, object := some oid, player := some ctrl } : ReplacementId) ==
           ({ kind := .asEntersChooseTwoColors .white .black, object := some oid, player := some ctrl } : ReplacementId)) = false :=
        twoColors_replId_beq_ne_cp .white .blue .white .black oid ctrl (Or.inr (by decide))
      simp [hneq, ReplacementOrPrevention.toCandidate, replacementPairCommutes, classifyReplKind, replClassCommutes] at h1
    · have h0' := hall 0 hlt0
      rw [he0] at h0'
      have hpairNe : d1 ≠ .white ∨ d2 ≠ .blue := by
        by_cases ha : d1 = .white
        · exact Or.inr (fun hb => h0 (Prod.ext ha hb))
        · exact Or.inl ha
      have hneq :
          (({ kind := .asEntersChooseTwoColors d1 d2, object := some oid, player := some ctrl } : ReplacementId) ==
           ({ kind := .asEntersChooseTwoColors .white .blue, object := some oid, player := some ctrl } : ReplacementId)) = false :=
        twoColors_replId_beq_ne_cp d1 d2 .white .blue oid ctrl hpairNe
      simp [hneq, ReplacementOrPrevention.toCandidate, replacementPairCommutes, classifyReplKind, replClassCommutes] at h0'
  have hnotPoolComm : poolAllCommute (asEntersTwoColorsCandidates oid ctrl) = false := by
    have hcomm01 :
        replacementPairCommutes
          ((asEntersTwoColorsCandidates oid ctrl)[0]'hlt0).spec
          ((asEntersTwoColorsCandidates oid ctrl)[1]'hlt1).spec = false := by
      rw [he0, he1]; rfl
    have hpoolFalse : ∀ (pool : Array ReplacementCandidate) (h0 : 0 < pool.size) (h1 : 1 < pool.size),
        replacementPairCommutes (pool[0]'h0).spec (pool[1]'h1).spec = false →
        poolAllCommute pool = false := by
      intro pool hp0 hp1 hnc
      obtain ⟨k, hk⟩ : ∃ k, pool.size = k + 2 := ⟨pool.size - 2, by omega⟩
      unfold poolAllCommute
      rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      have hr0 : List.range' ([0:pool.size].start) ([0:pool.size].size) ([0:pool.size].step) =
          0 :: List.range' 1 (k + 1) 1 := by simp [Std.Legacy.Range.size, hk, List.range']
      have hr1 : List.range' ([1:pool.size].start) ([1:pool.size].size) ([1:pool.size].step) =
          1 :: List.range' 2 k 1 := by simp [Std.Legacy.Range.size, hk, List.range']
      simp only [hr0, List.forIn'_cons, bind, pure, Id.run]
      rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      simp only [hr1, List.forIn'_cons, bind, pure]
      have hnc' : replacementPairCommutes (pool[0]'(by omega)).spec (pool[1]'(by omega)).spec = false := hnc
      simp [hnc']
    exact hpoolFalse _ hlt0 hlt1 hcomm01
  have hsz : decide ((asEntersTwoColorsCandidates oid ctrl).size ≤ 1) = false := by
    rw [asEntersTwoColorsCandidates_size_cp]; decide
  have hmapId : (asEntersTwoColorsCandidates oid ctrl).map (·.id) = asEntersTwoColorsChoices oid ctrl := by
    unfold asEntersTwoColorsCandidates asEntersTwoColorsSpecs asEntersTwoColorsChoices
    rw [Array.map_map, Array.map_map]
    rfl
  simp only [hord, hnonPrompts, hnoComm, hnotOpen, hnotPoolComm, hsz, hmapId,
    Bool.not_false, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- CR 105.5 / 616.1e: When `order = #[chosenId]` carries the `idx`-th color pair
(`idx < 10`, installed by `Game.chooseReplacement`), `selectNextReplacementStep`
selects that exact color-pair candidate and consumes `chosenId` from `order`. -/
theorem selectNextReplacementStep_twoColors_with_order_chosen (g : Game)
    (oid : ObjectId) (ctrl : PlayerId) (idx : Nat) (hlt : idx < 10)
    (hlive : g.stillInGame ctrl = true) :
    let hlt10 : idx < (asEntersTwoColorsCandidates oid ctrl).size := by
      simpa [asEntersTwoColorsCandidates_size_cp] using hlt
    let chosenCand := (asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10
    g.selectNextReplacementStep (asEntersTwoColorsCandidates oid ctrl) #[] #[chosenCand.id] =
      .chosen chosenCand #[] := by
  dsimp only
  rw [selectNextReplacementStep_twoColors_eq_pool_cp g oid ctrl _ hlive]
  have hlt10 : idx < (asEntersTwoColorsCandidates oid ctrl).size := by
    simpa [asEntersTwoColorsCandidates_size_cp] using hlt
  have hcandEq : ∀ (i : Nat) (hi : i < 10),
      (asEntersTwoColorsCandidates oid ctrl)[i]'(by simpa [asEntersTwoColorsCandidates_size_cp] using hi) =
        (ReplacementOrPrevention.replacement
          { id := { kind := .asEntersChooseTwoColors
                      (allTenColorPairs[i]'(by simpa [allTenColorPairs_size] using hi)).1
                      (allTenColorPairs[i]'(by simpa [allTenColorPairs_size] using hi)).2,
                    object := some oid, player := some ctrl }
            source := some oid, controller := some ctrl, affectedPlayer := ctrl
            kind := .asEntersChooseTwoColors oid
                      (allTenColorPairs[i]'(by simpa [allTenColorPairs_size] using hi)).1
                      (allTenColorPairs[i]'(by simpa [allTenColorPairs_size] using hi)).2 }).toCandidate := by
    intro i hi
    unfold asEntersTwoColorsCandidates asEntersTwoColorsSpecs
    simp
  have hselfBeq :
      (((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10).id ==
       ((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10).id) = true := by
    rw [hcandEq idx hlt]
    exact twoColors_replId_beq_self_cp _ _ oid ctrl
  have hfindCand :
      (asEntersTwoColorsCandidates oid ctrl).find? (fun c =>
        c.id == ((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10).id ||
        ((((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10).id.counterKind.isNone &&
          c.id.counterKind.isSome) &&
          { c.id with counterKind := none } == ((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10).id)) =
      some ((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10) := by
    rw [Array.find?_eq_some_iff_getElem]
    refine ⟨by simp [hselfBeq], idx, hlt10, rfl, ?_⟩
    intro j hji
    have hj10 : j < 10 := by omega
    rw [hcandEq j hj10, hcandEq idx hlt]
    have hnePair : allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10) ≠
        allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt) := by
      intro heq
      have := (List.pairwise_iff_getElem.mp allTenColorPairs_toList_nodup) j idx
        (by simpa [allTenColorPairs_size] using hj10)
        (by simpa [allTenColorPairs_size] using hlt) hji
      exact this (by simpa using heq)
    have hneColor :
        (allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10)).1 ≠
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1 ∨
        (allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10)).2 ≠
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2 := by
      by_cases h1 : (allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10)).1 =
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
      · exact Or.inr (fun h2 => hnePair (Prod.ext h1 h2))
      · exact Or.inl h1
    have hbf := twoColors_replId_beq_ne_cp _ _ _ _ oid ctrl hneColor
    simp [ReplacementOrPrevention.toCandidate, hbf]
  unfold selectReplacementFromPool
  have hfindSome :
      (#[((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10).id]).findSome?
        (fun prefId => (asEntersTwoColorsCandidates oid ctrl).find? fun c =>
          c.id == prefId || (prefId.counterKind.isNone && c.id.counterKind.isSome && { c.id with counterKind := none } == prefId)) =
      some ((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10) := by
    rw [← Array.findSome?_toList]
    simp [hfindCand]
  have hfindIdx :
      (#[((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10).id]).findIdx?
        (fun prefId =>
          ((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10).id == prefId ||
          (prefId.counterKind.isNone &&
           ((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10).id.counterKind.isSome &&
           { ((asEntersTwoColorsCandidates oid ctrl)[idx]'hlt10).id with counterKind := none } == prefId)) =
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

/-- CR 105.5 / 614.1c / 616.1e: Running `runReplacementLoop` on
`collectEtbSelfInteractive` + `applyEtbCandidateChoice` for an entering permanent
with `"As this permanent enters, choose two colors"` and empty `order` pauses with
`choice? = some (ctrl, asEntersTwoColorsChoices st0.cur.id ctrl)`. -/
theorem runReplacementLoop_twoColors_no_order_needChoice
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
    (hunchosen : st0.cur.status.chosenColors.isColorless = true) :
    let res := g.runReplacementLoop st0
      (fun st curApplied curOrder =>
        (st, (collectEtbSelfInteractive g board st.cur curBf ctrl #[.asEntersChoose .twoColors]
          curApplied curOrder preBfOk originStackId? coEnteringIds #[]).map fun s =>
            ((ReplacementOrPrevention.replacement s).toCandidate, s)))
      (fun st _ spec => applyEtbCandidateChoice st spec.kind)
      (applied := #[]) (order := #[])
    res.choice? = some (ctrl, asEntersTwoColorsChoices st0.cur.id ctrl) := by
  unfold runReplacementLoop runReplacementLoopGo
  dsimp only
  rw [collectEtbSelfInteractive_twoColors_eq_specs g board st0.cur curBf ctrl #[]
    preBfOk originStackId? coEnteringIds hface hnotBattle hdev1 hdev2 hdev3 hriot hunleash hunchosen]
  have hmap :
      ((asEntersTwoColorsSpecs st0.cur.id ctrl).map fun s =>
        ((ReplacementOrPrevention.replacement s).toCandidate, s)).map Prod.fst =
      asEntersTwoColorsCandidates st0.cur.id ctrl := by
    unfold asEntersTwoColorsCandidates
    rw [Array.map_map]
    rfl
  rw [hmap, selectNextReplacementStep_twoColors_no_order_needChoice g st0.cur.id ctrl hlive]

/-- CR 105.5 / 614.1c / 616.1e: Running `runReplacementLoop` on
`collectEtbSelfInteractive` + `applyEtbCandidateChoice` with `order = #[chosenId]`
(for any `idx < 10`, as recorded by `Game.chooseReplacement` / `Action.chooseMode idx`)
applies the `idx`-th color pair `(c1, c2)`, clears `choice?`, and sets
`cur.status.chosenColors = ColorSet.ofList [c1, c2]` (`isColorPair = true`, `count = 2`). -/
theorem runReplacementLoop_twoColors_with_order_applies_colorPair
    (g board : Game) (st0 : EtbLoopState) (curBf : GameObject) (ctrl : PlayerId)
    (preBfOk : GameObject → Bool) (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (idx : Nat) (hlt : idx < 10)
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
    (hunchosen : st0.cur.status.chosenColors.isColorless = true) :
    let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
    let chosenId : ReplacementId :=
      { kind := .asEntersChooseTwoColors pair.1 pair.2, object := some st0.cur.id, player := some ctrl }
    let res := g.runReplacementLoop st0
      (fun st curApplied curOrder =>
        (st, (collectEtbSelfInteractive g board st.cur curBf ctrl #[.asEntersChoose .twoColors]
          curApplied curOrder preBfOk originStackId? coEnteringIds #[]).map fun s =>
            ((ReplacementOrPrevention.replacement s).toCandidate, s)))
      (fun st _ spec => applyEtbCandidateChoice st spec.kind)
      (applied := #[]) (order := #[chosenId])
    res.choice? = none ∧
    res.state.cur.status.chosenColors = ColorSet.ofList [pair.1, pair.2] ∧
    res.state.cur.status.chosenColors.isColorPair = true ∧
    res.state.cur.status.chosenColors.count = 2 := by
  have hlt10 : idx < (asEntersTwoColorsCandidates st0.cur.id ctrl).size := by
    simpa [asEntersTwoColorsCandidates, asEntersTwoColorsSpecs, allTenColorPairs_size] using hlt
  have hltS : idx < (asEntersTwoColorsSpecs st0.cur.id ctrl).size := by
    simpa [asEntersTwoColorsSpecs, allTenColorPairs_size] using hlt
  have hpairNe : (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1 ≠
      (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2 :=
    allTenColorPairs_distinct_colors _ (Array.mem_def.mp (Array.getElem_mem _))
  have hcandId :
      ((asEntersTwoColorsCandidates st0.cur.id ctrl)[idx]'hlt10).id =
        { kind := .asEntersChooseTwoColors
            (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
            (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2,
          object := some st0.cur.id, player := some ctrl } := by
    unfold asEntersTwoColorsCandidates asEntersTwoColorsSpecs
    simp [ReplacementOrPrevention.toCandidate]
  have hspecEq :
      (asEntersTwoColorsSpecs st0.cur.id ctrl)[idx]'hltS =
        { id := { kind := .asEntersChooseTwoColors
                    (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
                    (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2,
                  object := some st0.cur.id, player := some ctrl }
          source := some st0.cur.id, controller := some ctrl, affectedPlayer := ctrl
          kind := .asEntersChooseTwoColors st0.cur.id
            (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
            (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2 } := by
    simp only [asEntersTwoColorsSpecs, Array.getElem_map]
  have hfindPair :
      ((asEntersTwoColorsSpecs st0.cur.id ctrl).map fun s =>
        ((ReplacementOrPrevention.replacement s).toCandidate, s)).find?
          (fun (c, _) => c.id == ((asEntersTwoColorsCandidates st0.cur.id ctrl)[idx]'hlt10).id) =
      some ((asEntersTwoColorsCandidates st0.cur.id ctrl)[idx]'hlt10,
            (asEntersTwoColorsSpecs st0.cur.id ctrl)[idx]'hltS) := by
    rw [Array.find?_eq_some_iff_getElem]
    refine ⟨?_, idx, by simpa [asEntersTwoColorsSpecs, allTenColorPairs_size] using hlt, ?_, ?_⟩
    · simp only [hcandId]
      exact twoColors_replId_beq_self_cp _ _ st0.cur.id ctrl
    · simp only [asEntersTwoColorsCandidates, Array.getElem_map]
    · intro j hji
      have hj10 : j < 10 := by omega
      have hjS : j < (asEntersTwoColorsSpecs st0.cur.id ctrl).size := by
        simpa [asEntersTwoColorsSpecs, allTenColorPairs_size] using hj10
      have hspecJ :
          (asEntersTwoColorsSpecs st0.cur.id ctrl)[j]'hjS =
            { id := { kind := .asEntersChooseTwoColors
                        (allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10)).1
                        (allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10)).2,
                      object := some st0.cur.id, player := some ctrl }
              source := some st0.cur.id, controller := some ctrl, affectedPlayer := ctrl
              kind := .asEntersChooseTwoColors st0.cur.id
                (allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10)).1
                (allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10)).2 } := by
        simp only [asEntersTwoColorsSpecs, Array.getElem_map]
      have hnePair : allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10) ≠
          allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt) := by
        intro heq
        have := (List.pairwise_iff_getElem.mp allTenColorPairs_toList_nodup) j idx
          (by simpa [allTenColorPairs_size] using hj10)
          (by simpa [allTenColorPairs_size] using hlt) hji
        exact this (by simpa using heq)
      have hneColor :
          (allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10)).1 ≠
            (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1 ∨
          (allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10)).2 ≠
            (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2 := by
        by_cases h1 : (allTenColorPairs[j]'(by simpa [allTenColorPairs_size] using hj10)).1 =
            (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
        · exact Or.inr (fun h2 => hnePair (Prod.ext h1 h2))
        · exact Or.inl h1
      simp only [Array.getElem_map, hspecJ, hcandId, ReplacementOrPrevention.toCandidate]
      rw [twoColors_replId_beq_ne_cp _ _ _ _ st0.cur.id ctrl hneColor]
      rfl
  have hmap :
      ((asEntersTwoColorsSpecs st0.cur.id ctrl).map fun s =>
        ((ReplacementOrPrevention.replacement s).toCandidate, s)).map Prod.fst =
      asEntersTwoColorsCandidates st0.cur.id ctrl := by
    unfold asEntersTwoColorsCandidates
    rw [Array.map_map]
    rfl
  dsimp only
  unfold runReplacementLoop
  rw [runReplacementLoopGo]
  dsimp only
  rw [collectEtbSelfInteractive_twoColors_eq_specs g board st0.cur curBf ctrl _
    preBfOk originStackId? coEnteringIds hface hnotBattle hdev1 hdev2 hdev3 hriot hunleash hunchosen]
  rw [hmap, ← hcandId]
  rw [selectNextReplacementStep_twoColors_with_order_chosen g st0.cur.id ctrl idx hlt hlive]
  dsimp only
  rw [hfindPair]
  dsimp only
  rw [hspecEq]
  dsimp only
  have happ := applyEtbCandidateChoice_asEntersChooseTwoColors_isColorPair st0 st0.cur.id
    (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
    (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2 hpairNe
  have hcur1Face : (applyEtbCandidateChoice st0 (.asEntersChooseTwoColors st0.cur.id
      (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
      (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2)).1.cur.status.faceDown = false := hface
  have hcur1Unleash :
      (mkEtbStackKeywordBoard g board
        (applyEtbCandidateChoice st0 (.asEntersChooseTwoColors st0.cur.id
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2)).1.cur
        originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0 := by
    have hsame :
        mkEtbStackKeywordBoard g board
          (applyEtbCandidateChoice st0 (.asEntersChooseTwoColors st0.cur.id
            (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
            (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2)).1.cur
          originStackId? KeywordAbility.isUnleash =
        mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isUnleash := by
      rfl
    rw [hsame]; exact hunleash
  have hcur1Amp :
      (mkEtbStackKeywordBoard g board
        (applyEtbCandidateChoice st0 (.asEntersChooseTwoColors st0.cur.id
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2)).1.cur
        originStackId? KeywordAbility.isAmplify).amplifyValues curBf = #[] := by
    have hsame :
        mkEtbStackKeywordBoard g board
          (applyEtbCandidateChoice st0 (.asEntersChooseTwoColors st0.cur.id
            (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
            (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2)).1.cur
          originStackId? KeywordAbility.isAmplify =
        mkEtbStackKeywordBoard g board st0.cur originStackId? KeywordAbility.isAmplify := by
      rfl
    rw [hsame]; exact hamp
  have hstep2 : ∀ app : Array ReplacementId,
      collectEtbSelfInteractive g board
        (applyEtbCandidateChoice st0 (.asEntersChooseTwoColors st0.cur.id
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2)).1.cur
        curBf ctrl #[.asEntersChoose .twoColors] app #[] preBfOk originStackId? coEnteringIds #[] = #[] :=
    fun app => collectEtbSelfInteractive_twoColors_alreadyChosen_noop g board
      (applyEtbCandidateChoice st0 (.asEntersChooseTwoColors st0.cur.id
        (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
        (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2)).1.cur
      curBf ctrl app #[] preBfOk originStackId? coEnteringIds #[]
      hcur1Face hnotBattle hdev1 hdev2 hdev3 hriot hcur1Unleash hbuddy hcur1Amp happ.2.1
  have hselEmpty : ∀ (app : Array ReplacementId),
      g.selectNextReplacementStep (#[] : Array ReplacementCandidate) app #[] = .none := by
    intro app
    unfold selectNextReplacementStep
    simp
  rw [show (applyEtbCandidateChoice st0 (.asEntersChooseTwoColors st0.cur.id
      (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
      (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2)).2.2 = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [runReplacementLoopGo]
  dsimp only
  rw [hstep2, Array.map_empty, Array.map_empty, hselEmpty]
  exact ⟨rfl, happ.1, happ.2.1, happ.2.2⟩

/-- CR 105.5 / 616.1e: For any `idx < 10`, `resolveReplacementChoiceId` accepts the
`idx`-th offered color pair from `asEntersTwoColorsChoices oid q`. -/
theorem resolveReplacementChoiceId_twoColors_valid (g : Game) (oid : ObjectId) (q : PlayerId)
    (idx : Nat) (hlt : idx < 10) :
    let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
    let id : ReplacementId :=
      { kind := .asEntersChooseTwoColors pair.1 pair.2, object := some oid, player := some q }
    resolveReplacementChoiceId g (asEntersTwoColorsChoices oid q) id = .ok id := by
  dsimp only
  have hcont := asEntersTwoColorsChoices_contains_getElem oid q idx hlt
  unfold resolveReplacementChoiceId
  simp [hcont, bind, Except.bind, pure, Except.pure]

/-- CR 105.5 / 616.1e: Any `ReplacementId` not among the ten offered
`asEntersTwoColorsChoices oid q` is rejected by `resolveReplacementChoiceId`. -/
theorem resolveReplacementChoiceId_twoColors_not_offered_error (g : Game)
    (oid : ObjectId) (q : PlayerId) (badId : ReplacementId)
    (hnot : (asEntersTwoColorsChoices oid q).contains badId = false) :
    (resolveReplacementChoiceId g (asEntersTwoColorsChoices oid q) badId).isOk = false := by
  have hnoPrompt1 : ∀ o g0 p ck e ai,
      (asEntersTwoColorsChoices oid q).contains
        { kind := .asEntersChooseCreatureTypePrompt, object := o, grantor := g0, player := p,
          counterKind := ck, effectId := e, abilityIdx := ai } = false := by
    intro o g0 p ck e ai
    rw [EvalExpr.array_contains_eq_any_cp]
    apply asEntersTwoColorsChoices_any_false_cp
    intro pair _
    exact replId_beq_twoColors_false_of_ne_kind_cp _ o g0 p ck e ai pair.1 pair.2 oid q rfl
  have hnoPrompt1p : ∀ o g0 p ck e ai,
      (asEntersTwoColorsChoices oid q).contains
        { kind := .asEntersChoosePlaneswalkerTypePrompt, object := o, grantor := g0, player := p,
          counterKind := ck, effectId := e, abilityIdx := ai } = false := by
    intro o g0 p ck e ai
    rw [EvalExpr.array_contains_eq_any_cp]
    apply asEntersTwoColorsChoices_any_false_cp
    intro pair _
    exact replId_beq_twoColors_false_of_ne_kind_cp _ o g0 p ck e ai pair.1 pair.2 oid q rfl
  have hnoPrompt2 : ∀ o g0 p ck e ai,
      (asEntersTwoColorsChoices oid q).contains
        { kind := .asEntersChooseCardNamePrompt, object := o, grantor := g0, player := p,
          counterKind := ck, effectId := e, abilityIdx := ai } = false := by
    intro o g0 p ck e ai
    rw [EvalExpr.array_contains_eq_any_cp]
    apply asEntersTwoColorsChoices_any_false_cp
    intro pair _
    exact replId_beq_twoColors_false_of_ne_kind_cp _ o g0 p ck e ai pair.1 pair.2 oid q rfl
  have hnoPrompt3 : ∀ o g0 p ck e ai,
      (asEntersTwoColorsChoices oid q).contains
        { kind := .asEntersChooseAnyCardNamePrompt, object := o, grantor := g0, player := p,
          counterKind := ck, effectId := e, abilityIdx := ai } = false := by
    intro o g0 p ck e ai
    rw [EvalExpr.array_contains_eq_any_cp]
    apply asEntersTwoColorsChoices_any_false_cp
    intro pair _
    exact replId_beq_twoColors_false_of_ne_kind_cp _ o g0 p ck e ai pair.1 pair.2 oid q rfl
  have hnoPrompt4 : ∀ o g0 p ck e ai,
      (asEntersTwoColorsChoices oid q).contains
        { kind := .asEntersPayLifePrompt, object := o, grantor := g0, player := p,
          counterKind := ck, effectId := e, abilityIdx := ai } = false := by
    intro o g0 p ck e ai
    rw [EvalExpr.array_contains_eq_any_cp]
    apply asEntersTwoColorsChoices_any_false_cp
    intro pair _
    exact replId_beq_twoColors_false_of_ne_kind_cp _ o g0 p ck e ai pair.1 pair.2 oid q rfl
  have hnoFind :
      (asEntersTwoColorsChoices oid q).find? (fun c => { c with counterKind := none } == badId) = none := by
    rw [Array.find?_eq_none]
    intro c hc
    have hnotAny : (asEntersTwoColorsChoices oid q).any (badId == ·) = false := by
      simpa [EvalExpr.array_contains_eq_any_cp] using hnot
    have hcL : c ∈ (asEntersTwoColorsChoices oid q).toList := Array.mem_def.mp hc
    unfold asEntersTwoColorsChoices at hcL
    rw [Array.toList_map, List.mem_map] at hcL
    rcases hcL with ⟨pair, hpmem, rfl⟩
    have hnotPair : (badId == { kind := .asEntersChooseTwoColors pair.1 pair.2, object := some oid, player := some q }) = false := by
      have hall := Array.any_eq_false.mp hnotAny
      obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hc
      simpa [hget] using hall i hi
    have hsymm := twoColors_replId_beq_symm_cp pair.1 pair.2 oid q badId
    simpa [hsymm] using hnotPair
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

/-- CR 105.5 / 616.1e: If `p` does not decide for `q`, `Game.chooseReplacement`
rejects the choice with an error. -/
theorem chooseReplacement_twoColors_wrong_player_error (g : Game) (p q : PlayerId)
    (oid : ObjectId) (id : ReplacementId)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q))
    (hnotDec : g.decidesFor p q = false) :
    g.chooseReplacement p id = .error s!"Only {g.playerName q} may choose a replacement effect" := by
  unfold chooseReplacement
  rw [hpending]
  simp [hnotDec, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- CR 105.5 / 616.1e: On a pending two-colors replacement choice, `Game.chooseReplacement`
rejects any `ReplacementId` not among the ten offered `asEntersTwoColorsChoices oid q`. -/
theorem chooseReplacement_twoColors_not_offered_error (g : Game) (p q : PlayerId)
    (oid : ObjectId) (badId : ReplacementId)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q))
    (hnot : (asEntersTwoColorsChoices oid q).contains badId = false) :
    (g.chooseReplacement p badId).isOk = false := by
  unfold chooseReplacement
  rw [hpending]
  cases hdec : g.decidesFor p q with
  | false =>
    simp [hdec, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  | true =>
    have herr := resolveReplacementChoiceId_twoColors_not_offered_error g oid q badId hnot
    cases hres : resolveReplacementChoiceId g (asEntersTwoColorsChoices oid q) badId with
    | error e =>
      simp [hdec, hres, bind, Except.bind, Except.isOk, Except.toBool]
    | ok eid =>
      rw [hres] at herr
      exact Bool.noConfusion herr

/-- CR 105.5 / 616.1e: On a pending two-colors replacement choice, `Game.chooseReplacement`
rejects choosing the same color twice (`.asEntersChooseTwoColors c c`). -/
theorem chooseReplacement_twoColors_same_color_error (g : Game) (p q : PlayerId)
    (oid : ObjectId) (c : Color)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q)) :
    (g.chooseReplacement p { kind := .asEntersChooseTwoColors c c, object := some oid, player := some q }).isOk = false :=
  chooseReplacement_twoColors_not_offered_error g p q oid _ hpending
    (asEntersTwoColorsChoices_not_contains_same_color oid q c)

/-- CR 105.5 / 616.1e: On a pending two-colors replacement choice, `Game.chooseReplacement`
accepts every indexed pair `idx < 10` from `asEntersTwoColorsChoices oid q` when
`g.decidesFor p q = true`. -/
theorem chooseReplacement_twoColors_valid_ok (g : Game) (p q : PlayerId)
    (oid : ObjectId) (idx : Nat) (hlt : idx < 10)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q))
    (hdec : g.decidesFor p q = true) :
    let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
    let chosenId : ReplacementId :=
      { kind := .asEntersChooseTwoColors pair.1 pair.2, object := some oid, player := some q }
    (g.chooseReplacement p chosenId).isOk = true := by
  dsimp only
  have hres := resolveReplacementChoiceId_twoColors_valid g oid q idx hlt
  dsimp only at hres
  have hcost : applyReplacementChoiceCost g q (asEntersTwoColorsChoices oid q)
      { kind := .asEntersChooseTwoColors
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2,
        object := some oid, player := some q } = .ok g := rfl
  unfold chooseReplacement
  rw [hpending]
  simp only [hdec, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, Option.getD_some, hcost,
    bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]

private theorem changes_replacementOrder_pending_cp (g : Game) (order : Array ReplacementId) :
    g.changes #[.replacementOrder order, .pending .none] =
      (g.change (.replacementOrder order)).change (.pending .none) := by
  unfold changes
  rw [← Array.foldl_toList]
  rfl

private theorem runUntilIdleOrPrompt_empty_tasks_eq_cp (g : Game)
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

private theorem completeActiveResolutions_idle_eq_cp (g : Game)
    (hover : g.over = false)
    (hconts : g.continuations = #[])
    (hstack : g.stack = #[]) :
    g.completeActiveResolutions = g := by
  unfold completeActiveResolutions
  split
  · rfl
  · simp [hconts, hover, promptTriggerTargetsIfNeeded_of_stack_empty g hstack]

private theorem logMsg_idle_fields_cp (g : Game) (msg : String) :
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

private theorem change_replOrd_idle_fields_cp (g : Game) (ord : Array ReplacementId) :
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

private theorem change_pending_idle_fields_cp (g : Game) (pend : Pending) :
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

/-- CR 105.5 / 616.1e: On an idle pending two-colors replacement choice with empty
`replacementOrder`, `Game.chooseReplacement` succeeds with `.ok gAfter`, clears
`pending`, and installs `gAfter.replacementOrder = #[chosenId]`. -/
theorem chooseReplacement_twoColors_valid_idle_order (g : Game) (p q : PlayerId)
    (oid : ObjectId) (idx : Nat) (hlt : idx < 10)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q))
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
    let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
    let chosenId : ReplacementId :=
      { kind := .asEntersChooseTwoColors pair.1 pair.2, object := some oid, player := some q }
    ∃ gAfter,
      g.chooseReplacement p chosenId = .ok gAfter ∧
      gAfter.pending = .none ∧
      gAfter.replacementOrder = #[chosenId] := by
  dsimp only
  have hres := resolveReplacementChoiceId_twoColors_valid g oid q idx hlt
  dsimp only at hres
  have hcost : applyReplacementChoiceCost g q (asEntersTwoColorsChoices oid q)
      { kind := .asEntersChooseTwoColors
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).1
          (allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)).2,
        object := some oid, player := some q } = .ok g := rfl
  let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
  let chosenId : ReplacementId :=
    { kind := .asEntersChooseTwoColors pair.1 pair.2, object := some oid, player := some q }
  let msg := s!"{g.playerName q} chooses {pair.1.englishName} and {pair.2.englishName}"
  have hlogEq : logReplacementChoiceSelection g q chosenId = g.logMsg msg := rfl
  have hf0 := logMsg_idle_fields_cp g msg
  have hf1 := change_replOrd_idle_fields_cp (g.logMsg msg) #[chosenId]
  have hf2 := change_pending_idle_fields_cp ((g.logMsg msg).change (.replacementOrder #[chosenId])) .none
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
  refine ⟨g1, ?_, hg1Pend, hg1Ord⟩
  unfold chooseReplacement
  rw [hpending]
  simp only [hdec, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, Option.getD_some, hcost,
    bind, Except.bind, pure, Except.pure]
  have hbaseOrd : (gLog.replacementOrder.filter (· != chosenId)).push chosenId = #[chosenId] := by
    rw [f0ord, hord]; rfl
  have hpop : g1.popEmptyTopContinuationFrames = g1 := by
    unfold popEmptyTopContinuationFrames
    simp [hg1Conts, popEmptyTopContinuationFramesAux]
  have hrun : g1.runUntilIdleOrPrompt 0 = g1 :=
    runUntilIdleOrPrompt_empty_tasks_eq_cp g1 hg1Over hg1Pend hg1Rand hg1Prop hg1Tasks hg1Conts
      hg1Stops hg1Base hg1Pfe
  have hcomp : g1.completeActiveResolutions = g1 :=
    completeActiveResolutions_idle_eq_cp g1 hg1Over hg1Conts hg1Stack
  have hpendBeq : (Pending.none == Pending.none) = true := rfl
  have hrandBeq : (AfterRandom.none == AfterRandom.none) = true := rfl
  rw [hlogEq, hbaseOrd, changes_replacementOrder_pending_cp, hgMid, hg1, hpop, hrun]
  simp only [hg1Over, hg1Pend, hg1Rand, hg1Prop, hg1Ex, hg1Fr, hcomp, hpendBeq, hrandBeq,
    Option.isSome_none, Bool.or_self, Bool.and_false, Bool.false_eq_true,
    Bool.and_true, Bool.false_or, ↓reduceIte]

/-- CR 105.5 / 616.1e: On `g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q)`,
`Game.applyActionFor p (.chooseMode idx)` for `idx < 10` indexes the `idx`-th color pair
from `allTenColorPairs` and delegates directly to `Game.chooseReplacement`. -/
theorem applyActionFor_chooseMode_twoColors_lt_ten (g : Game) (p q : PlayerId)
    (oid : ObjectId) (idx : Nat) (hlt : idx < 10)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q)) :
    let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
    g.applyActionFor p (.chooseMode idx) =
      g.chooseReplacement p
        { kind := .asEntersChooseTwoColors pair.1 pair.2, object := some oid, player := some q } := by
  have hget := (asEntersTwoColorsChoices_getElem?_lt oid q idx hlt).1
  unfold applyActionFor
  rw [hpending]
  dsimp only
  split
  · rename_i hodd
    exfalso
    rw [Array.any_eq_true] at hodd
    rcases hodd with ⟨i, hi, hm⟩
    simp only [asEntersTwoColorsChoices, Array.getElem_map] at hm
    cases hm
  · rw [hget]

/-- CR 105.5 / 616.1e: On a pending two-colors replacement choice, `Action.chooseMode idx`
succeeds for every `idx < 10` (with `g.decidesFor p q = true`), selecting two distinct
colors that form a valid color pair (`isColorPair = true`). -/
theorem applyActionFor_chooseMode_twoColors_lt_ten_ok (g : Game) (p q : PlayerId)
    (oid : ObjectId) (idx : Nat) (hlt : idx < 10)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q))
    (hdec : g.decidesFor p q = true) :
    let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
    (g.applyActionFor p (.chooseMode idx)).isOk = true ∧
    pair.1 ≠ pair.2 ∧
    (ColorSet.ofList [pair.1, pair.2]).isColorPair = true := by
  have hinfo := asEntersTwoColorsChoices_getElem?_lt oid q idx hlt
  rw [applyActionFor_chooseMode_twoColors_lt_ten g p q oid idx hlt hpending]
  exact ⟨chooseReplacement_twoColors_valid_ok g p q oid idx hlt hpending hdec,
    hinfo.2.1, hinfo.2.2⟩

/-- CR 105.5 / 616.1e: On a pending two-colors replacement choice, `Action.chooseMode idx`
for any out-of-range index `idx ≥ 10` is rejected (`"No such choice"`). -/
theorem applyActionFor_chooseMode_twoColors_ge_ten_error (g : Game) (p q : PlayerId)
    (oid : ObjectId) (idx : Nat) (hge : 10 ≤ idx)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q)) :
    g.applyActionFor p (.chooseMode idx) = .error "No such choice" := by
  have hnone := asEntersTwoColorsChoices_getElem?_ge oid q idx hge
  unfold applyActionFor
  rw [hpending]
  dsimp only
  split
  · rename_i hodd
    exfalso
    rw [Array.any_eq_true] at hodd
    rcases hodd with ⟨i, hi, hm⟩
    simp only [asEntersTwoColorsChoices, Array.getElem_map] at hm
    cases hm
  · rw [hnone]; rfl

/-- CR 105.5 / 616.1e: Declining (`Action.decline`) a pending two-colors replacement
choice is rejected (`"Not time to decline"`). -/
theorem applyActionFor_decline_twoColors_error (g : Game) (p q : PlayerId)
    (oid : ObjectId)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q)) :
    g.applyActionFor p .decline = .error "Not time to decline" := by
  unfold applyActionFor
  rw [hpending]
  dsimp only
  split
  · rename_i id hfind
    exfalso
    have hmem := (Array.find?_eq_some_iff_getElem.mp hfind)
    rcases hmem with ⟨hpred, i, hi, hidEq, _⟩
    rw [← hidEq] at hpred
    simp only [asEntersTwoColorsChoices, Array.getElem_map] at hpred
    cases hpred
  · unfold decline
    rw [hpending]
    rfl

/-- CR 105.5 / 616.1e: Submitting `Action.chooseReplacement badId` for any
`ReplacementId` not among the ten offered `asEntersTwoColorsChoices oid q` is rejected. -/
theorem applyActionFor_chooseReplacement_twoColors_not_offered_error (g : Game)
    (p q : PlayerId) (oid : ObjectId) (badId : ReplacementId)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q))
    (hnot : (asEntersTwoColorsChoices oid q).contains badId = false) :
    (g.applyActionFor p (.chooseReplacement badId)).isOk = false := by
  unfold applyActionFor
  exact chooseReplacement_twoColors_not_offered_error g p q oid badId hpending hnot

/-- CR 105.5 / 616.1e: Submitting `Action.chooseReplacement` with the same color twice
(`.asEntersChooseTwoColors c c`) is rejected. -/
theorem applyActionFor_chooseReplacement_twoColors_same_color_error (g : Game)
    (p q : PlayerId) (oid : ObjectId) (c : Color)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q)) :
    (g.applyActionFor p (.chooseReplacement
      { kind := .asEntersChooseTwoColors c c, object := some oid, player := some q })).isOk = false :=
  applyActionFor_chooseReplacement_twoColors_not_offered_error g p q oid _ hpending
    (asEntersTwoColorsChoices_not_contains_same_color oid q c)

private theorem rawActor_chooseReplacement_cp (g : Game) (q : PlayerId)
    (choices : Array ReplacementId)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q choices)
    (hlive : g.stillInGame q = true) :
    g.rawActor = some q := by
  unfold rawActor
  simp [hover, hpending, hlive]

private theorem applyAction_chooseMode_chooseReplacement_cp (g : Game) (caller q : PlayerId)
    (choices : Array ReplacementId) (idx : Nat)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q choices)
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller (.chooseMode idx) = g.applyActionFor q (.chooseMode idx) := by
  have hraw := rawActor_chooseReplacement_cp g q choices hover hpending hlive
  unfold applyAction
  simp [hover, hraw, hdec, bind, Except.bind, pure, Except.pure]

private theorem applyAction_decline_chooseReplacement_cp (g : Game) (caller q : PlayerId)
    (choices : Array ReplacementId)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q choices)
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller .decline = g.applyActionFor q .decline := by
  have hraw := rawActor_chooseReplacement_cp g q choices hover hpending hlive
  unfold applyAction
  simp [hover, hraw, hdec, bind, Except.bind, pure, Except.pure]

private theorem applyAction_chooseRepl_chooseReplacement_cp (g : Game) (caller q : PlayerId)
    (choices : Array ReplacementId) (id : ReplacementId)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q choices)
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller (.chooseReplacement id) = g.applyActionFor q (.chooseReplacement id) := by
  have hraw := rawActor_chooseReplacement_cp g q choices hover hpending hlive
  unfold applyAction
  simp [hover, hraw, hdec, bind, Except.bind, pure, Except.pure]

/-- CR 105.5 / 616.1e: Through top-level `Game.applyAction`, `Action.chooseMode idx`
succeeds for every `idx < 10` on a pending two-colors replacement choice. -/
theorem applyAction_chooseMode_twoColors_lt_ten_ok (g : Game) (caller q : PlayerId)
    (oid : ObjectId) (idx : Nat) (hlt : idx < 10)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true)
    (hselfDec : g.decidesFor q q = true) :
    let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
    (g.applyAction caller (.chooseMode idx)).isOk = true ∧
    pair.1 ≠ pair.2 ∧
    (ColorSet.ofList [pair.1, pair.2]).isColorPair = true := by
  rw [applyAction_chooseMode_chooseReplacement_cp g caller q _ idx hover hpending hlive hdec]
  exact applyActionFor_chooseMode_twoColors_lt_ten_ok g q q oid idx hlt hpending hselfDec

/-- CR 105.5 / 616.1e: Through top-level `Game.applyAction`, `Action.chooseMode idx`
for `idx ≥ 10` is rejected (`"No such choice"`). -/
theorem applyAction_chooseMode_twoColors_ge_ten_error (g : Game) (caller q : PlayerId)
    (oid : ObjectId) (idx : Nat) (hge : 10 ≤ idx)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller (.chooseMode idx) = .error "No such choice" := by
  rw [applyAction_chooseMode_chooseReplacement_cp g caller q _ idx hover hpending hlive hdec]
  exact applyActionFor_chooseMode_twoColors_ge_ten_error g q q oid idx hge hpending

/-- CR 105.5 / 616.1e: Through top-level `Game.applyAction`, `Action.decline` on a
pending two-colors replacement choice is rejected (`"Not time to decline"`). -/
theorem applyAction_decline_twoColors_error (g : Game) (caller q : PlayerId)
    (oid : ObjectId)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller .decline = .error "Not time to decline" := by
  rw [applyAction_decline_chooseReplacement_cp g caller q _ hover hpending hlive hdec]
  exact applyActionFor_decline_twoColors_error g q q oid hpending

/-- CR 105.5 / 616.1e: Through top-level `Game.applyAction`, `Action.chooseReplacement badId`
is rejected for any `badId` not among the ten offered `asEntersTwoColorsChoices oid q`. -/
theorem applyAction_chooseReplacement_twoColors_not_offered_error (g : Game)
    (caller q : PlayerId) (oid : ObjectId) (badId : ReplacementId)
    (hover : g.over = false)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices oid q))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true)
    (hnot : (asEntersTwoColorsChoices oid q).contains badId = false) :
    (g.applyAction caller (.chooseReplacement badId)).isOk = false := by
  rw [applyAction_chooseRepl_chooseReplacement_cp g caller q _ badId hover hpending hlive hdec]
  exact applyActionFor_chooseReplacement_twoColors_not_offered_error g q q oid badId hpending hnot

/-- CR 105.5 / 614.1c / 616.1e: End-to-end connection from `Action.chooseMode idx`
(`idx < 10`) on `Pending.chooseReplacement` through `applyActionFor` /
`chooseReplacement` into the CR 616.1 ETB replacement loop (`runReplacementLoop` over
`collectEtbSelfInteractive` + `applyEtbCandidateChoice`): choosing mode `idx` records
`chosenId` in `gAfter.replacementOrder`, and re-running the ETB replacement loop with
`gAfter.replacementOrder` applies the `idx`-th color pair `(c1, c2)` and records
`chosenColors = ColorSet.ofList [c1, c2]` with `isColorPair = true` and `count = 2`. -/
theorem applyActionFor_chooseMode_twoColors_applies_colorPair
    (g board : Game) (p q : PlayerId) (st0 : EtbLoopState) (curBf : GameObject)
    (preBfOk : GameObject → Bool) (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (idx : Nat) (hlt : idx < 10)
    (hpending : g.pending = .chooseReplacement q (asEntersTwoColorsChoices st0.cur.id q))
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
    (hunchosen : st0.cur.status.chosenColors.isColorless = true) :
    let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
    ∃ gAfter,
      g.applyActionFor p (.chooseMode idx) = .ok gAfter ∧
      gAfter.pending = .none ∧
      let res := g.runReplacementLoop st0
        (fun st curApplied curOrder =>
          (st, (collectEtbSelfInteractive g board st.cur curBf q #[.asEntersChoose .twoColors]
            curApplied curOrder preBfOk originStackId? coEnteringIds #[]).map fun s =>
              ((ReplacementOrPrevention.replacement s).toCandidate, s)))
        (fun st _ spec => applyEtbCandidateChoice st spec.kind)
        (applied := #[]) (order := gAfter.replacementOrder)
      res.choice? = none ∧
      res.state.cur.status.chosenColors = ColorSet.ofList [pair.1, pair.2] ∧
      res.state.cur.status.chosenColors.isColorPair = true ∧
      res.state.cur.status.chosenColors.count = 2 := by
  dsimp only
  rw [applyActionFor_chooseMode_twoColors_lt_ten g p q st0.cur.id idx hlt hpending]
  rcases chooseReplacement_twoColors_valid_idle_order g p q st0.cur.id idx hlt hpending
      hdec hord htasks hconts hstack hover hrand hprop hexile hfree hstops hbase hpfe with
    ⟨gAfter, hok, hpend', hord'⟩
  refine ⟨gAfter, hok, hpend', ?_⟩
  rw [hord']
  exact runReplacementLoop_twoColors_with_order_applies_colorPair g board st0 curBf q
    preBfOk originStackId? coEnteringIds idx hlt hlive hface hnotBattle hdev1 hdev2 hdev3
    hriot hunleash hbuddy hamp hunchosen

/-- CR 105.5 / 734.1: Proposal-reversal remapping preserves the chosen color pair
`(c1, c2)` while remapping `oid`. -/
theorem remapProposalRepKind_asEntersChooseTwoColors (ro : ObjectId → ObjectId)
    (oid : ObjectId) (c1 c2 : Color) :
    remapProposalRepKind ro (.asEntersChooseTwoColors oid c1 c2) =
      .asEntersChooseTwoColors (ro oid) c1 c2 := rfl

private theorem materialize_status_chosenColors_cp (baseStatus : Status) (bag : CounterBag) :
    (if bag.isEmpty then baseStatus else baseStatus.withCounterBag bag).chosenColors =
      baseStatus.chosenColors := by
  cases bag.isEmpty <;> rfl

/-- CR 105.5 / 614.1c: Entering the battlefield face up preserves `after.chosenColors`. -/
theorem materializeMovedObject_battlefield_faceUp_chosenColors
    (before after : EventObject) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject)
    (hface : after.faceDown = false) :
    (materializeMovedObject before after .battlefield entersWith evIdx? newId ts printed existing?).status.chosenColors =
      after.chosenColors := by
  unfold materializeMovedObject
  dsimp only
  rw [materialize_status_chosenColors_cp]
  have hb : (Zone.battlefield == Zone.battlefield) = true := rfl
  simp only [Zone.toOwnerZone_battlefield, hb, Bool.true_or, Bool.true_and, hface, Bool.not_false, ↓reduceIte]

/-- CR 105.5 / 708.2a: Entering the battlefield face down masks `chosenColors` to
`ColorSet.empty`. -/
theorem materializeMovedObject_battlefield_faceDown_chosenColors
    (before after : EventObject) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject)
    (hface : after.faceDown = true) :
    (materializeMovedObject before after .battlefield entersWith evIdx? newId ts printed existing?).status.chosenColors =
      ColorSet.empty := by
  unfold materializeMovedObject
  dsimp only
  rw [materialize_status_chosenColors_cp]
  have hb : (Zone.battlefield == Zone.battlefield) = true := rfl
  simp only [Zone.toOwnerZone_battlefield, hb, Bool.true_or, Bool.true_and, hface, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- CR 105.5 / 400.7: Moving an object to any non-battlefield zone resets
`status.chosenColors` to `ColorSet.empty`. -/
theorem materializeMovedObject_nonBattlefield_chosenColors
    (before after : EventObject) (toZone : Zone) (entersWith : CounterBag)
    (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat) (printed : CardDef)
    (existing? : Option GameObject) (hne : toZone ≠ .battlefield) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.chosenColors =
      ColorSet.empty := by
  unfold materializeMovedObject
  dsimp only
  rw [materialize_status_chosenColors_cp]
  cases toZone with
  | battlefield => exact absurd rfl hne
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ => rfl

/-- CR 105.5 / 113.7a: `Game.snapshot` faithfully records `o.status.chosenColors`. -/
theorem snapshot_chosenColors (g : Game) (o : GameObject) :
    (g.snapshot o).chosenColors = o.status.chosenColors := rfl

/-! ### 7. Concrete End-to-End Non-Vacuity Witnesses (CR 105.5) -/

private def mkTestCard (nm : String) (cols : List Color) (ct : CardType := .creature) : CardDef :=
  { name := nm
    manaCost := ManaCost.ofColors cols
    types := #[ct] }

private theorem foldl_union_singleton_cp (cols : List Color) (acc : ColorSet) :
    cols.foldl (fun s c => s.union (ColorSet.singleton c)) acc =
      cols.foldl ColorSet.insert acc := by
  induction cols generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    have hstep : acc.union (ColorSet.singleton c) = acc.insert c := by
      cases c <;> cases acc <;> simp [ColorSet.union, ColorSet.singleton, ColorSet.insert]
    rw [hstep]
    exact ih _

private theorem mkTestCard_colors_cp (nm : String) (cols : List Color) (ct : CardType) :
    (mkTestCard nm cols ct).colors = ColorSet.ofList cols := by
  unfold mkTestCard CardDef.colors KeywordAbility.hasDevoid KeywordAbility.hasSimple
  rw [EvalExpr.array_contains_eq_any_cp, ← Array.any_toList, ← Array.foldl_toList]
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
  unfold ManaCost.colors ManaCost.ofColors
  rw [← Array.foldl_toList]
  simp only [Array.toList_map, List.foldl_map, ManaSymbol.colorContribution]
  exact foldl_union_singleton_cp cols ColorSet.empty

private def mkBfObj (id : Nat) (owner : PlayerId) (card : CardDef)
    (chosenColors : ColorSet := ColorSet.empty) : GameObject :=
  { id := ⟨id⟩
    printed := card
    owner := owner
    controller := some owner
    defaultController := some owner
    zone := .battlefield
    status := { chosenColors := chosenColors }
    timestamp := id + 1 }

private def mkLibObj (id : Nat) (owner : PlayerId) (card : CardDef) : GameObject :=
  { id := ⟨id⟩
    printed := card
    owner := owner
    controller := none
    defaultController := none
    zone := .library owner
    timestamp := id + 1 }

/-- Concrete witness for `ValueExpr.distinctExactTwoColorPairs` (*Niv-Mizzet, Guildpact*):
among 6 permanents (colorless, mono-green, two distinct white-blue, one black-red,
and one three-color white-blue-black), `distinctColorPairsOfViews` counts exactly `2`
distinct color pairs (`{W, U}` once and `{B, R}` once). -/
theorem concrete_distinctExactTwoColorPairs_witness :
    let p0 : PlayerId := ⟨0⟩
    let c0 := mkBfObj 1 p0 (mkTestCard "Relic" [] .artifact)
    let c1 := mkBfObj 2 p0 (mkTestCard "Bear" [.green])
    let c2 := mkBfObj 3 p0 (mkTestCard "Azorius A" [.white, .blue])
    let c3 := mkBfObj 4 p0 (mkTestCard "Azorius B" [.white, .blue])
    let c4 := mkBfObj 5 p0 (mkTestCard "Rakdos" [.black, .red])
    let c5 := mkBfObj 6 p0 (mkTestCard "Esper" [.white, .blue, .black])
    let g : Game :=
      { players := #[{ id := ⟨0⟩, name := "Alice" }, { id := ⟨1⟩, name := "Bob" }]
        objects := #[c0, c1, c2, c3, c4, c5]
        nextObjectId := 7
        activePlayer := ⟨0⟩
        priority := ⟨0⟩
        step := .precombatMain }
    let ops : EvalExpr.CharacteristicOps := { colorOf := fun _ o => o.printed.colors }
    let views : Array ObjectView := #[c0, c1, c2, c3, c4, c5].map ObjectView.live
    EvalExpr.evalValueFromObjViews ops g { controller := p0 }
        (.distinctExactTwoColorPairs (.inZones .battlefield (.controlledBy .you))) views = 2 := by
  intro p0 c0 c1 c2 c3 c4 c5 g ops views
  rw [EvalExpr.evalValueFromObjViews_distinctExactTwoColorPairs]
  unfold EvalExpr.distinctColorPairsOfViews
  rw [← Array.foldl_toList]
  simp only [views, Array.toList_map, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, EvalExpr.viewColorsWith, ops,
    c0, c1, c2, c3, c4, c5, mkBfObj, mkTestCard_colors_cp,
    EvalExpr.array_contains_eq_any_cp, ← Array.any_toList]
  decide

private theorem change_pending_eq_cp (g : Game) (v : Pending) :
    (g.change (.pending v)).pending = v := rfl

private theorem logMsg_pending_eq_cp (g : Game) (msg : String) :
    (g.logMsg msg).pending = g.pending := rfl

private theorem beginResolutionChoice_pending_cp (g : Game) (p : PlayerId)
    (ch : ResolutionChoice) (msg : String) :
    (g.beginResolutionChoice p ch msg).pending = .resolutionChoice p ch := by
  unfold beginResolutionChoice
  cases msg.isEmpty <;> simp [change_pending_eq_cp, logMsg_pending_eq_cp]

private theorem colors_of_clean_nonbf_cp (g : Game) (o : GameObject)
    (hact : g.activeEffects = #[])
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hlki : o.isLkiSnapshot = false)
    (hfd : o.status.faceDown = false)
    (hroom : o.printed.isRoomCard = false)
    (hsa : o.printed.staticAbilities = #[]) :
    g.colors o = o.printed.colors := by
  have hls : g.layerSummary = {} := by unfold layerSummary; simp [hact]
  unfold colors evalLayer5Aux evalLayer5Step baseColorsL5 baseCard copiableValues
    unmaskedCopiableValues isFaceDownMasked isFaceDownExiled
  simp [hls, hbf, hcmd, hlki, hfd, hroom, hsa]

/-- Concrete witness for `Game.stepTakeOnePerExactColorPair` + `applyActionFor`
(*Niv-Mizzet Reborn*): revealing two WU cards (`id 1, 2`), two BR cards (`id 3, 4`),
one mono-green card (`id 5`), and one 3-color WUB card (`id 6`):
- `stepTakeOnePerExactColorPair` with `allTenColorPairs` pauses on the WU pair with
  exact candidates `#[⟨1⟩, ⟨2⟩]` and remaining tail `allTenColorPairs.extract 1 10`;
- declining, picking mono-G (`⟨5⟩`), 3-color WUB (`⟨6⟩`), wrong-pair BR (`⟨3⟩`), or
  two WU cards (`#[⟨1⟩, ⟨2⟩]`) are all rejected;
- picking valid WU card `⟨1⟩` succeeds. -/
theorem concrete_stepTakeOnePerExactColorPair_witness :
    let p0 : PlayerId := ⟨0⟩
    let wu1 := mkLibObj 1 p0 (mkTestCard "Azorius 1" [.white, .blue])
    let wu2 := mkLibObj 2 p0 (mkTestCard "Azorius 2" [.white, .blue])
    let br1 := mkLibObj 3 p0 (mkTestCard "Rakdos 1" [.black, .red])
    let br2 := mkLibObj 4 p0 (mkTestCard "Rakdos 2" [.black, .red])
    let monoG := mkLibObj 5 p0 (mkTestCard "Mono Green" [.green])
    let wub3 := mkLibObj 6 p0 (mkTestCard "Esper 3" [.white, .blue, .black])
    let objs : Array GameObject := #[wu1, wu2, br1, br2, monoG, wub3]
    let revIds : Array ObjectId := #[⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩]
    let g0 : Game :=
      { players := #[{ id := ⟨0⟩, name := "Alice", library := revIds },
                     { id := ⟨1⟩, name := "Bob" }]
        objects := objs
        stateIndex :=
          { objSlots := #[0, 1, 2, 3, 4, 5, 6]
            objCount := 6
            battlefieldIds := #[]
            commandIds := #[] }
        nextObjectId := 7
        activePlayer := ⟨0⟩
        priority := ⟨0⟩
        step := .precombatMain }
    let gPrompt := g0.stepTakeOnePerExactColorPair p0 allTenColorPairs revIds #[]
      (.hand .controller) .leaveInPlace (.gameRule .triggeredAbility)
    let spec : ObjectChoiceSpec := {
      candidates := #[⟨1⟩, ⟨2⟩]
      prompt := "choose a white and blue card to put into your hand"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .takeOnePerExactColorPair p0 (allTenColorPairs.extract 1 10) revIds #[]
        (.hand .controller) .leaveInPlace (.gameRule .triggeredAbility)
    }
    gPrompt.pending = .resolutionChoice p0 (.chooseObjects spec) ∧
    (gPrompt.applyActionFor p0 .decline).isOk = false ∧
    (gPrompt.applyActionFor p0 (.choosePermanents #[⟨5⟩])).isOk = false ∧
    (gPrompt.applyActionFor p0 (.choosePermanents #[⟨6⟩])).isOk = false ∧
    (gPrompt.applyActionFor p0 (.choosePermanents #[⟨3⟩])).isOk = false ∧
    (gPrompt.applyActionFor p0 (.choosePermanents #[⟨1⟩, ⟨2⟩])).isOk = false ∧
    (gPrompt.applyActionFor p0 (.choosePermanents #[⟨1⟩])).isOk = true := by
  intro p0 wu1 wu2 br1 br2 monoG wub3 objs revIds g0 gPrompt spec
  have hlive : g0.stillInGame p0 = true := by decide
  have hact0 : g0.activeEffects = #[] := rfl
  have hbf0 : g0.battlefield = #[] := by decide
  have hcmd0 : g0.zoneObjects .command = #[] := by decide
  have hf1 : g0.findObject? ⟨1⟩ = some wu1 := rfl
  have hf2 : g0.findObject? ⟨2⟩ = some wu2 := rfl
  have hf3 : g0.findObject? ⟨3⟩ = some br1 := rfl
  have hf4 : g0.findObject? ⟨4⟩ = some br2 := rfl
  have hf5 : g0.findObject? ⟨5⟩ = some monoG := rfl
  have hf6 : g0.findObject? ⟨6⟩ = some wub3 := rfl
  have hc1 : g0.colors wu1 = wu1.printed.colors := colors_of_clean_nonbf_cp g0 wu1 hact0 hbf0 hcmd0 rfl rfl rfl rfl
  have hc2 : g0.colors wu2 = wu2.printed.colors := colors_of_clean_nonbf_cp g0 wu2 hact0 hbf0 hcmd0 rfl rfl rfl rfl
  have hc3 : g0.colors br1 = br1.printed.colors := colors_of_clean_nonbf_cp g0 br1 hact0 hbf0 hcmd0 rfl rfl rfl rfl
  have hc4 : g0.colors br2 = br2.printed.colors := colors_of_clean_nonbf_cp g0 br2 hact0 hbf0 hcmd0 rfl rfl rfl rfl
  have hc5 : g0.colors monoG = monoG.printed.colors := colors_of_clean_nonbf_cp g0 monoG hact0 hbf0 hcmd0 rfl rfl rfl rfl
  have hc6 : g0.colors wub3 = wub3.printed.colors := colors_of_clean_nonbf_cp g0 wub3 hact0 hbf0 hcmd0 rfl rfl rfl rfl
  have hcands : exactColorPairCands g0 revIds #[] .white .blue = #[⟨1⟩, ⟨2⟩] := by
    unfold exactColorPairCands
    rw [← Array.toList_inj, Array.toList_filter]
    simp only [revIds, List.filter_cons, List.filter_nil,
      hf1, hf2, hf3, hf4, hf5, hf6, Option.any_some,
      hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [wu1, wu2, br1, br2, monoG, wub3, mkLibObj, mkTestCard_colors_cp,
      EvalExpr.array_contains_eq_any_cp, ← Array.any_toList]
    decide
  have hgt : (exactColorPairCands g0 revIds #[] .white .blue).size > 1 := by
    rw [hcands]; decide
  have hstr1 :
      toString "choose a " ++ toString Color.white.englishName ++ toString " and " ++
        toString Color.blue.englishName ++ toString " card to put " ++
        toString "into your hand" =
      "choose a white and blue card to put into your hand" := rfl
  have hpromptEq :
      gPrompt =
        g0.beginResolutionChoice p0 (.chooseObjects spec)
          s!"{g0.playerName p0} chooses a {Color.white.englishName} and {Color.blue.englishName} card from among the revealed cards" := by
    have h := stepTakeOnePerExactColorPair_head_prompt g0 p0 allTenColorPairs revIds #[]
      (.hand .controller) .leaveInPlace (.gameRule .triggeredAbility) .white .blue
      hlive rfl hgt
    simpa only [gPrompt, spec, hcands, allTenColorPairs_size, hstr1] using h
  have hpend : gPrompt.pending = .resolutionChoice p0 (.chooseObjects spec) := by
    rw [hpromptEq]
    exact beginResolutionChoice_pending_cp g0 p0 (.chooseObjects spec) _
  have hnot5 : spec.candidates.contains ⟨5⟩ = false := by
    change (#[⟨1⟩, ⟨2⟩] : Array ObjectId).contains ⟨5⟩ = false
    rw [EvalExpr.array_contains_eq_any_cp, ← Array.any_toList]; decide
  have hnot6 : spec.candidates.contains ⟨6⟩ = false := by
    change (#[⟨1⟩, ⟨2⟩] : Array ObjectId).contains ⟨6⟩ = false
    rw [EvalExpr.array_contains_eq_any_cp, ← Array.any_toList]; decide
  have hnot3 : spec.candidates.contains ⟨3⟩ = false := by
    change (#[⟨1⟩, ⟨2⟩] : Array ObjectId).contains ⟨3⟩ = false
    rw [EvalExpr.array_contains_eq_any_cp, ← Array.any_toList]; decide
  have hyes1 : spec.candidates.contains ⟨1⟩ = true := by
    change (#[⟨1⟩, ⟨2⟩] : Array ObjectId).contains ⟨1⟩ = true
    rw [EvalExpr.array_contains_eq_any_cp, ← Array.any_toList]; decide
  refine ⟨hpend, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact applyActionFor_decline_takeOnePerExactColorPair_error gPrompt p0 spec
      p0 (allTenColorPairs.extract 1 10) revIds #[] (.hand .controller) .leaveInPlace
      (.gameRule .triggeredAbility) hpend rfl rfl
  · unfold applyActionFor
    rw [hpend]; dsimp only
    rw [answerResolutionChoice_chooseObjects_reduce_cp gPrompt p0 spec (.objects #[⟨5⟩]) hpend]
    rw [withFreshTaskScopeM_error_cp gPrompt "That object can't be chosen" _
      (answerChooseObjects_takeOnePerExactColorPair_nonCandidate_error _ p0 _ spec
        p0 (allTenColorPairs.extract 1 10) revIds #[] (.hand .controller) .leaveInPlace
        (.gameRule .triggeredAbility) ⟨5⟩ rfl rfl hnot5)]
    rfl
  · unfold applyActionFor
    rw [hpend]; dsimp only
    rw [answerResolutionChoice_chooseObjects_reduce_cp gPrompt p0 spec (.objects #[⟨6⟩]) hpend]
    rw [withFreshTaskScopeM_error_cp gPrompt "That object can't be chosen" _
      (answerChooseObjects_takeOnePerExactColorPair_nonCandidate_error _ p0 _ spec
        p0 (allTenColorPairs.extract 1 10) revIds #[] (.hand .controller) .leaveInPlace
        (.gameRule .triggeredAbility) ⟨6⟩ rfl rfl hnot6)]
    rfl
  · unfold applyActionFor
    rw [hpend]; dsimp only
    rw [answerResolutionChoice_chooseObjects_reduce_cp gPrompt p0 spec (.objects #[⟨3⟩]) hpend]
    rw [withFreshTaskScopeM_error_cp gPrompt "That object can't be chosen" _
      (answerChooseObjects_takeOnePerExactColorPair_nonCandidate_error _ p0 _ spec
        p0 (allTenColorPairs.extract 1 10) revIds #[] (.hand .controller) .leaveInPlace
        (.gameRule .triggeredAbility) ⟨3⟩ rfl rfl hnot3)]
    rfl
  · unfold applyActionFor
    rw [hpend]; dsimp only
    rw [answerResolutionChoice_chooseObjects_reduce_cp gPrompt p0 spec (.objects #[⟨1⟩, ⟨2⟩]) hpend]
    rw [withFreshTaskScopeM_error_cp gPrompt "Choose at most 1 card(s)" _
      (answerChooseObjects_takeOnePerExactColorPair_tooMany_error _ p0 _ spec
        p0 (allTenColorPairs.extract 1 10) revIds #[] (.hand .controller) .leaveInPlace
        (.gameRule .triggeredAbility) #[⟨1⟩, ⟨2⟩] rfl rfl (by decide) (by decide))]
    rfl
  · exact applyActionFor_choosePermanents_takeOnePerExactColorPair_valid_ok gPrompt p0 spec
      p0 (allTenColorPairs.extract 1 10) revIds #[] (.hand .controller) .leaveInPlace
      (.gameRule .triggeredAbility) ⟨1⟩ hpend rfl rfl rfl rfl rfl rfl rfl hyes1

/-- Concrete witness for `AsEntersChoiceKind.twoColors` + `ValueExpr.chosenColorsMatchingCount`
(*Seal of the Guildpact*): after choosing `{white, blue}` via `applyEtbCandidateChoice`,
`chosenColorsMatchingCount` yields `2` for a WU spell, `1` for a mono-W spell, `1` for
a WBG spell, `0` for a BR spell, and `0` for a colorless spell. -/
theorem concrete_chosenColorsMatchingCount_witness :
    let p0 : PlayerId := ⟨0⟩
    let sealBase := mkBfObj 1 p0 (mkTestCard "Seal" [] .artifact)
    let st0 : EtbLoopState := { cur := sealBase }
    let sealChosen :=
      (applyEtbCandidateChoice st0 (.asEntersChooseTwoColors ⟨1⟩ .white .blue)).1.cur
    let wuSpell := mkBfObj 2 p0 (mkTestCard "WU" [.white, .blue])
    let wSpell := mkBfObj 3 p0 (mkTestCard "W" [.white])
    let wbgSpell := mkBfObj 4 p0 (mkTestCard "WBG" [.white, .black, .green])
    let brSpell := mkBfObj 5 p0 (mkTestCard "BR" [.black, .red])
    let cSpell := mkBfObj 6 p0 (mkTestCard "Colorless" [] .artifact)
    let ops : EvalExpr.CharacteristicOps :=
      { colorOf := fun _ o => o.printed.colors
        sourceObj? := some sealChosen }
    let env : EvalEnv := { controller := p0, sourceId := some ⟨1⟩ }
    sealChosen.status.chosenColors.isColorPair = true ∧
    EvalExpr.evalValueFromObjViews ops ({} : Game) env (.chosenColorsMatchingCount .candidate) #[.live wuSpell] = 2 ∧
    EvalExpr.evalValueFromObjViews ops ({} : Game) env (.chosenColorsMatchingCount .candidate) #[.live wSpell] = 1 ∧
    EvalExpr.evalValueFromObjViews ops ({} : Game) env (.chosenColorsMatchingCount .candidate) #[.live wbgSpell] = 1 ∧
    EvalExpr.evalValueFromObjViews ops ({} : Game) env (.chosenColorsMatchingCount .candidate) #[.live brSpell] = 0 ∧
    EvalExpr.evalValueFromObjViews ops ({} : Game) env (.chosenColorsMatchingCount .candidate) #[.live cSpell] = 0 := by
  intro p0 sealBase st0 sealChosen wuSpell wSpell wbgSpell brSpell cSpell ops env
  have hpair := applyEtbCandidateChoice_asEntersChooseTwoColors_isColorPair st0 ⟨1⟩ .white .blue (by decide)
  have hchosen : sealChosen.status.chosenColors = ColorSet.ofList [.white, .blue] := hpair.1
  have hsrc : ops.sourceObj?.orElse (fun _ => env.sourceId.bind ({} : Game).findObject?) = some sealChosen := rfl
  refine ⟨hpair.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (#[ObjectView.live wuSpell] : Array ObjectView) = [ObjectView.live wuSpell].toArray from rfl,
      EvalExpr.evalValueFromObjViews_chosenColorsMatchingCount_pair ops ({} : Game) env .candidate
        (.live wuSpell) [] sealChosen .white .blue (by decide) hsrc hchosen]
    simp only [EvalExpr.viewColorsWith, ops, wuSpell, mkBfObj, mkTestCard_colors_cp]; decide
  · rw [show (#[ObjectView.live wSpell] : Array ObjectView) = [ObjectView.live wSpell].toArray from rfl,
      EvalExpr.evalValueFromObjViews_chosenColorsMatchingCount_pair ops ({} : Game) env .candidate
        (.live wSpell) [] sealChosen .white .blue (by decide) hsrc hchosen]
    simp only [EvalExpr.viewColorsWith, ops, wSpell, mkBfObj, mkTestCard_colors_cp]; decide
  · rw [show (#[ObjectView.live wbgSpell] : Array ObjectView) = [ObjectView.live wbgSpell].toArray from rfl,
      EvalExpr.evalValueFromObjViews_chosenColorsMatchingCount_pair ops ({} : Game) env .candidate
        (.live wbgSpell) [] sealChosen .white .blue (by decide) hsrc hchosen]
    simp only [EvalExpr.viewColorsWith, ops, wbgSpell, mkBfObj, mkTestCard_colors_cp]; decide
  · rw [show (#[ObjectView.live brSpell] : Array ObjectView) = [ObjectView.live brSpell].toArray from rfl,
      EvalExpr.evalValueFromObjViews_chosenColorsMatchingCount_pair ops ({} : Game) env .candidate
        (.live brSpell) [] sealChosen .white .blue (by decide) hsrc hchosen]
    simp only [EvalExpr.viewColorsWith, ops, brSpell, mkBfObj, mkTestCard_colors_cp]; decide
  · rw [show (#[ObjectView.live cSpell] : Array ObjectView) = [ObjectView.live cSpell].toArray from rfl,
      EvalExpr.evalValueFromObjViews_chosenColorsMatchingCount_pair ops ({} : Game) env .candidate
        (.live cSpell) [] sealChosen .white .blue (by decide) hsrc hchosen]
    simp only [EvalExpr.viewColorsWith, ops, cSpell, mkBfObj, mkTestCard_colors_cp]; decide

/-- Concrete witness for both `InspectAction.takeOnePerExactColorPair` inspect entry
points (`execPlayer (.inspectLibrary ...)` on a `.topCards` source — *Niv-Mizzet
Reborn* — and `finishRevealUntilAction` on a `.revealUntil` source): both invoke
`stepTakeOnePerExactColorPair` with `allTenColorPairs`. -/
theorem concrete_inspectLibrary_takeOnePerExactColorPair_witness :
    let p0 : PlayerId := ⟨0⟩
    let wu1 := mkLibObj 1 p0 (mkTestCard "Azorius 1" [.white, .blue])
    let wu2 := mkLibObj 2 p0 (mkTestCard "Azorius 2" [.white, .blue])
    let br1 := mkLibObj 3 p0 (mkTestCard "Rakdos 1" [.black, .red])
    let monoG := mkLibObj 4 p0 (mkTestCard "Mono Green" [.green])
    let objs : Array GameObject := #[wu1, wu2, br1, monoG]
    let libIds : Array ObjectId := #[⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
    let g0 : Game :=
      { players := #[{ id := ⟨0⟩, name := "Alice", library := libIds },
                     { id := ⟨1⟩, name := "Bob" }]
        objects := objs
        stateIndex :=
          { objSlots := #[0, 1, 2, 3, 4]
            objCount := 4
            battlefieldIds := #[]
            commandIds := #[] }
        nextObjectId := 5
        activePlayer := ⟨0⟩
        priority := ⟨0⟩
        step := .precombatMain }
    let ctx : InterpCtx := { controller := p0 }
    let spec : InspectLibrarySpec :=
      { source := .topCards .you (.const 10) false
        action := .takeOnePerExactColorPair (.hand .controller)
        rest := .leaveInPlace }
    let looked := g0.scryLookedIds p0 10
    let gLooked := g0.logLookAtTop p0 looked.size looked
    execPlayer g0 ctx (.inspectLibrary spec) =
      (gLooked.stepTakeOnePerExactColorPair p0 allTenColorPairs looked #[]
        (.hand .controller) .leaveInPlace (interpCause g0 ctx), none, #[]) ∧
    finishRevealUntilAction g0 (interpEnv g0 ctx) ctx #[(p0, libIds, #[])]
        (.takeOnePerExactColorPair (.hand .controller)) .leaveInPlace (some p0)
        (.gameRule .triggeredAbility) =
      (g0.stepTakeOnePerExactColorPair p0 allTenColorPairs libIds #[]
        (.hand .controller) .leaveInPlace (.gameRule .triggeredAbility), none, #[]) := by
  intro p0 wu1 wu2 br1 monoG objs libIds g0 ctx spec looked gLooked
  have hpe : (EvalExpr.evalPlayer g0 (interpEnv g0 ctx) .you)[0]?.getD ctx.controller = p0 := by
    unfold EvalExpr.evalPlayer EvalExpr.evalPlayerWith
    rfl
  have hve : (EvalExpr.evalValue g0 (interpEnv g0 ctx) (.const 10)).toNat = 10 := by
    unfold EvalExpr.evalValue EvalExpr.evalValueWith EvalExpr.defaultEvalFuel
    rw [EvalExpr.evalValueFuel.eq_def]
    rfl
  have hlive : g0.stillInGame ((EvalExpr.evalPlayer g0 (interpEnv g0 ctx) .you)[0]?.getD ctx.controller) = true := by
    rw [hpe]; decide
  have hn : (EvalExpr.evalValue g0 (interpEnv g0 ctx) (.const 10)).toNat ≠ 0 := by
    rw [hve]; decide
  have hlooked : (g0.scryLookedIds ((EvalExpr.evalPlayer g0 (interpEnv g0 ctx) .you)[0]?.getD ctx.controller)
      (EvalExpr.evalValue g0 (interpEnv g0 ctx) (.const 10)).toNat).isEmpty = false := by
    rw [hpe, hve]; decide
  constructor
  · have h := execPlayer_inspectLibrary_topCards_takeOnePerExactColorPair g0 ctx spec
      .you (.const 10) false (.hand .controller) rfl rfl hlive hn hlooked
    simpa only [hpe, hve, looked, gLooked, Bool.false_eq_true, ↓reduceIte] using h
  · rw [finishRevealUntilAction_takeOnePerExactColorPair]
    simp only [← Array.foldl_toList, Array.toList_map, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, Array.append_empty, Array.empty_append]
    rfl

private theorem isBattle_clean_artifact_cp (g : Game) (o : GameObject)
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
    EvalExpr.array_contains_eq_any_cp, ← Array.any_toList]
  decide

private theorem currentKeywords_clean_artifact_cp (g : Game) (o : GameObject)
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

/-- Concrete end-to-end witness for player-facing `Action.chooseMode` on
`Pending.chooseReplacement` for `"As this permanent enters, choose two colors"`
(*Seal of the Guildpact*):
- `selectNextReplacementStep` on the ten collected candidates opens
  `.needChoice p0 (asEntersTwoColorsChoices ⟨1⟩ p0) #[]`;
- through `Game.applyAction`, every `Action.chooseMode idx` for `idx < 10` succeeds,
  installs `replacementOrder`, and re-running the ETB loop records a valid color pair
  (`chosenColors = ColorSet.ofList [c1, c2]`, `isColorPair = true`, `count = 2`);
- `Action.chooseMode 10`, `Action.decline`, `Action.chooseReplacement` with same-color
  `(.white, .white)`, and `Action.chooseReplacement` with non-offered `.asEntersChooseColor .white`
  are all rejected. -/
theorem concrete_asEntersTwoColors_chooseMode_witness :
    let p0 : PlayerId := ⟨0⟩
    let sealBase := mkBfObj 1 p0 (mkTestCard "Seal" [] .artifact)
    let st0 : EtbLoopState := { cur := sealBase }
    let choices := asEntersTwoColorsChoices ⟨1⟩ p0
    let gPend : Game :=
      { players := #[{ id := ⟨0⟩, name := "Alice" }, { id := ⟨1⟩, name := "Bob" }]
        objects := #[]
        nextObjectId := 2
        activePlayer := ⟨0⟩
        priority := ⟨0⟩
        step := .precombatMain
        pending := .chooseReplacement p0 choices }
    gPend.selectNextReplacementStep (asEntersTwoColorsCandidates ⟨1⟩ p0) #[] #[] =
      .needChoice p0 choices #[] ∧
    (∀ idx : Nat, ∀ hlt : idx < 10,
      let pair := allTenColorPairs[idx]'(by simpa [allTenColorPairs_size] using hlt)
      ∃ gAfter,
        gPend.applyAction p0 (.chooseMode idx) = .ok gAfter ∧
        gAfter.pending = .none ∧
        let res := gPend.runReplacementLoop st0
          (fun st curApplied curOrder =>
            (st, (collectEtbSelfInteractive gPend gPend st.cur sealBase p0 #[.asEntersChoose .twoColors]
              curApplied curOrder (fun _ => true) none #[] #[]).map fun s =>
                ((ReplacementOrPrevention.replacement s).toCandidate, s)))
          (fun st _ spec => applyEtbCandidateChoice st spec.kind)
          (applied := #[]) (order := gAfter.replacementOrder)
        res.choice? = none ∧
        res.state.cur.status.chosenColors = ColorSet.ofList [pair.1, pair.2] ∧
        res.state.cur.status.chosenColors.isColorPair = true ∧
        res.state.cur.status.chosenColors.count = 2) ∧
    gPend.applyAction p0 (.chooseMode 10) = .error "No such choice" ∧
    gPend.applyAction p0 .decline = .error "Not time to decline" ∧
    (gPend.applyAction p0 (.chooseReplacement
      { kind := .asEntersChooseTwoColors .white .white, object := some ⟨1⟩, player := some p0 })).isOk = false ∧
    (gPend.applyAction p0 (.chooseReplacement
      { kind := .asEntersChooseColor .white, object := some ⟨1⟩, player := some p0 })).isOk = false := by
  intro p0 sealBase st0 choices gPend
  have hlive : gPend.stillInGame p0 = true := by decide
  have hdec : gPend.decidesFor p0 p0 = true := by
    unfold decidesFor controllingPlayerOf?
    simp [gPend]; rfl
  have hbf : gPend.battlefield = #[] := by
    unfold battlefield zoneObjects StateIndex.zoneIds?; simp [gPend]
  have hcmd : gPend.zoneObjects .command = #[] := by
    unfold zoneObjects StateIndex.zoneIds?; simp [gPend]
  have hscan : scanLayer6Board gPend {} #[] #[] .keywords sealBase false = {} := by
    unfold scanLayer6Board
    simp [gPend, sealBase, mkBfObj]
  have hnotBattle : gPend.isBattle sealBase = false :=
    isBattle_clean_artifact_cp gPend sealBase rfl hbf hcmd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hkw : gPend.currentKeywords sealBase = #[] :=
    currentKeywords_clean_artifact_cp gPend sealBase rfl hbf hcmd hscan rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hdev1 : gPend.devourValues sealBase = #[] := by
    unfold devourValues; rw [hkw]; rfl
  have hdev2 : gPend.devourLandValues sealBase = #[] := by
    unfold devourLandValues; rw [hkw]; rfl
  have hdev3 : gPend.devourFoodValues sealBase = #[] := by
    unfold devourFoodValues; rw [hkw]; rfl
  have hriot : gPend.riotCount sealBase = 0 := by
    unfold riotCount; rw [hkw]; rfl
  have hunleash : (mkEtbStackKeywordBoard gPend gPend sealBase none KeywordAbility.isUnleash).unleashCount sealBase = 0 := by
    unfold mkEtbStackKeywordBoard unleashCount; dsimp only; rw [hkw]; rfl
  have hbuddy : (gPend.currentKeywords sealBase).contains (.simple (.playtest .buddyList)) = false := by
    rw [hkw, EvalExpr.array_contains_eq_any_cp, ← Array.any_toList]; rfl
  have hamp : (mkEtbStackKeywordBoard gPend gPend sealBase none KeywordAbility.isAmplify).amplifyValues sealBase = #[] := by
    unfold mkEtbStackKeywordBoard amplifyValues; dsimp only; rw [hkw]; rfl
  have hnotColor : choices.contains { kind := .asEntersChooseColor .white, object := some ⟨1⟩, player := some p0 } = false := by
    rw [EvalExpr.array_contains_eq_any_cp]
    apply asEntersTwoColorsChoices_any_false_cp
    intro pair _
    exact replId_beq_twoColors_false_of_ne_kind_cp (.asEntersChooseColor .white)
      (some ⟨1⟩) none (some p0) none none 0 pair.1 pair.2 ⟨1⟩ p0 rfl
  refine ⟨selectNextReplacementStep_twoColors_no_order_needChoice gPend ⟨1⟩ p0 hlive, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx hlt
    rw [applyAction_chooseMode_chooseReplacement_cp gPend p0 p0 choices idx rfl rfl hlive hdec]
    exact applyActionFor_chooseMode_twoColors_applies_colorPair gPend gPend p0 p0 st0 sealBase
      (fun _ => true) none #[] idx hlt rfl hdec hlive rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl hnotBattle hdev1 hdev2 hdev3 hriot hunleash hbuddy hamp rfl
  · exact applyAction_chooseMode_twoColors_ge_ten_error gPend p0 p0 ⟨1⟩ 10 (by decide) rfl rfl hlive hdec
  · exact applyAction_decline_twoColors_error gPend p0 p0 ⟨1⟩ rfl rfl hlive hdec
  · exact applyAction_chooseReplacement_twoColors_not_offered_error gPend p0 p0 ⟨1⟩ _ rfl rfl hlive hdec
      (asEntersTwoColorsChoices_not_contains_same_color ⟨1⟩ p0 .white)
  · exact applyAction_chooseReplacement_twoColors_not_offered_error gPend p0 p0 ⟨1⟩ _ rfl rfl hlive hdec hnotColor

end Game

end Mtg.Engine
