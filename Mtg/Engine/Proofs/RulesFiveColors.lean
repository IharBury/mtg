import Mtg.Engine.Card.Parser.ExprAtoms
import Mtg.Engine.Card.Parser.FrameSplit
import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.Primitives

/-!
# CR 105.1 The Five Colors Formal Proofs (`Mtg.Engine.Proofs.RulesFiveColors`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 105.1**
(6 November 2026 Comprehensive Rules):

> **105. Colors**
> **105.1.** There are five colors in the Magic game: white, blue, black, red,
> and green.

The suite is organized into five sections:

1. **Core Five-Color Domain, Exhaustiveness, Distinctness, WUBRG Order,
   Letters & English Names (`Color.lean`, CR 105.1)**:
   - `Color.wubrgIndex`, `Color.eq_one_of_five`, `Color.all_eq`,
     `Color.all_length`, `Color.all_getElem?_wubrgIndex`,
     `Color.all_getElem?_eq_some_iff`, `Color.all_getElem?_ge_five_none`,
     `Color.pairwise_distinct`, `Color.letter_{white,blue,black,red,green}`,
     `Color.letter_injective`, `Color.all_map_letter`,
     `Color.letter_ne_colorless`,
     `Color.englishName_{white,blue,black,red,green}`,
     `Color.englishName_injective`, `Color.toString_eq_englishName`,
     `Color.all_map_englishName`, `Color.englishName_ne_colorless`,
     `Color.englishName_ne_multicolored`, `Color.englishName_toLower_eq`,
     `Color.all_find_englishName`, `Color.all_find_colorless_none`,
     `Color.all_find_multicolored_none`.

2. **`ColorSet` Five-Color Subset Algebra, Colorless Exclusion & Ten Color
   Pairs (`Color.lean`, CR 105.1 / 105.2a–c / 105.5)**:
   - `ColorSet.ext_iff`, `ColorSet.allColors_eq`, `ColorSet.allColors_contains`,
     `ColorSet.allColors_count`, `ColorSet.count_eq_five_iff`,
     `ColorSet.isColorless_iff_forall_not_contains`,
     `ColorSet.isColorless_iff_eq_empty`, `ColorSet.empty_contains_false`,
     `ColorSet.singleton_contains_iff`, `ColorSet.singleton_count`,
     `ColorSet.singleton_isColorless_false`, `ColorSet.insert_contains_iff`,
     `ColorSet.mem_toList_iff`, `ColorSet.toList_nodup`,
     `ColorSet.toList_length_le_five`, `ColorSet.toList_allColors`,
     `ColorSet.partition_colorless_mono_multi`,
     `ColorSet.colorPairs_nodup`, `ColorSet.mem_colorPairs_iff`.

3. **Five Colored Mana Types, Mana Symbols & Five Basic Land Types
   (`Card/ManaTypes.lean`, `Mana.lean`, `TypeLine.lean`, CR 105.1 / 106.1a–b /
   202.2 / 305.6)**:
   - `ManaType.colored_injective`, `ManaType.colored_ne_colorless`,
     `anyColorMana_eq`, `anyColorMana_size`, `anyColorMana_toList_nodup`,
     `mem_anyColorMana_iff`, `colorless_not_mem_anyColorMana`,
     `ManaOutput.types_colorAmong_color_only`,
     `ManaOutput.withType_colorAmong_colorless_none`,
     `ManaOutput.withType_colorAmong_colored_isSome`,
     `ManaSymbol.colorContribution_colored`,
     `ManaSymbol.colorContribution_colorless`,
     `ManaSymbol.colorContribution_generic`,
     `ManaCost.colors_ofColor`, `ManaCost.colors_ofColors_all`,
     `CardSubtype.basicLandSubtypes_eq`, `CardSubtype.basicLandSubtypes_size`,
     `CardSubtype.{plains,island,swamp,mountain,forest}_englishName`,
     `CardSubtype.basicLandManaColor?_{plains,island,swamp,mountain,forest}`,
     `CardSubtype.basicLandSubtypes_map_manaColor`,
     `CardSubtype.basicLandManaColor?_eq_some_iff`.

4. **Oracle Text Color-Word / Color-Name Parsing & Layer-3 Text-Change Closure
   (`Parser/ExprAtoms.lean`, `Parser/FrameSplit.lean`, `Card/Primitives.lean`,
   CR 105.1 / 107.13 / 612.2 / 613.1c)**:
   - `Parser.parseColorWord?_englishName`, `Parser.parseColorWord?_upper`,
     `Parser.parseColorWord?_colorless_none`,
     `Parser.parseColorWord?_multicolored_none`,
     `Parser.parseColorWord?_noncolor_none`,
     `Parser.parseColorName_englishName`, `Parser.parseColorName_letter`,
     `Parser.parseColorName_colorless_none`,
     `Parser.parseColorName_letter_C_none`,
     `Parser.parseColorName_multicolored_none`,
     `TextChange.applyColor_replaceColorWord_same`,
     `TextChange.applyColor_replaceColorWord_other`,
     `TextChange.applyColor_replaceCreatureType_eq`,
     `ColorSet.applyTextChanges_isColorless_preserves`.

5. **Runtime Five-Color Choice Enforcement, As-Enters Color Choices & Concrete
   Witnesses (`ResolutionChoices/Option.lean`, `ResolutionChoices.lean`,
   `Actions.lean`, `EtbReplacements.lean`, CR 105.1 / 105.4 / 105.5 / 614.1c /
   616.1e)**:
   - `Game.answerChooseOption_color_mode_valid`,
     `Game.answerChooseOption_color_mode_ge_five_error`,
     `Game.answerChooseOption_color_decline_error`,
     `Game.answerChooseOption_color_name_valid`,
     `Game.answerChooseOption_color_name_colorless_error`,
     `Game.answerChooseOption_color_name_multicolored_error`,
     `Game.answerChooseOption_color_name_rejects_noncolor`,
     `Game.answerResolutionChoice_color_mode_valid`,
     `Game.answerResolutionChoice_color_mode_ge_five_error`,
     `Game.answerResolutionChoice_color_name_valid`,
     `Game.answerResolutionChoice_color_name_colorless_error`,
     `Game.answerResolutionChoice_color_name_multicolored_error`,
     `Game.answerResolutionChoice_color_decline_error`,
     `Game.applyActionFor_chooseMode_color_valid`,
     `Game.applyActionFor_chooseMode_color_ge_five_error`,
     `Game.applyActionFor_chooseName_color_valid`,
     `Game.applyActionFor_chooseName_color_colorless_error`,
     `Game.applyActionFor_chooseName_color_multicolored_error`,
     `Game.applyActionFor_decline_color_error`,
     `Game.applyEtbCandidateChoice_asEntersChooseColor`,
     `Game.applyEtbCandidateChoice_asEntersChooseTwoColors`,
     `Game.collectEtbSelfInteractive_asEntersChoose_color`,
     `Game.collectEtbSelfInteractive_asEntersChoose_colorExcept`,
     `Game.collectEtbSelfInteractive_asEntersChoose_twoColors`,
     and `Game.concrete_applyAction_five_colors_witness`.
-/

namespace Mtg.Engine

/-! ### Private String & `CardSubtype` Normalization Helpers -/

private theorem str_toLower_eq (s t : String)
    (h : s.toList.map Char.toLower = t.toList) : s.toLower = t :=
  String.toList_inj.mp (by
    change (s.map Char.toLower).toList = t.toList
    rw [String.toList_map]
    exact h)

private theorem str_toUpper_eq (s t : String)
    (h : s.toList.map Char.toUpper = t.toList) : s.toUpper = t :=
  String.toList_inj.mp (by
    change (s.map Char.toUpper).toList = t.toList
    rw [String.toList_map]
    exact h)

private theorem lowerAscii_eq (s t : String)
    (h : s.toList.map Char.toLower = t.toList) : OracleNorm.lowerAscii s = t :=
  String.toList_inj.mp (by
    unfold OracleNorm.lowerAscii
    rw [String.toList_map]
    exact h)

private theorem trimAscii_copy_eq_self_of_no_ws (s : String)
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

private theorem trimAscii_toString_eq_self_of_no_ws (s : String)
    (hno : ∀ c ∈ s.toList, c.isWhitespace = false) :
    s.trimAscii.toString = s :=
  trimAscii_copy_eq_self_of_no_ws s hno

private def lastByteNotComma (s : String) : Bool :=
  if h : 0 < s.utf8ByteSize then
    s.getUTF8Byte ⟨s.utf8ByteSize - 1⟩
      (by simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega) != 44
  else true

private theorem stripTrailingComma_eq_self (s : String) (h : lastByteNotComma s = true) :
    Parser.stripTrailingComma s = s := by
  unfold Parser.stripTrailingComma
  unfold lastByteNotComma at h
  by_cases hpos : 0 < s.utf8ByteSize
  · simp only [hpos, ↓reduceDIte] at h ⊢
    have hbeq : (s.getUTF8Byte ⟨s.utf8ByteSize - 1⟩
        (by simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega) == 44) = false := by
      simpa [bne] using h
    simp [hbeq]
  · simp [hpos]

private local instance instLawfulBEqCardSubtypeFC : LawfulBEq CardSubtype where
  eq_of_beq {a b} h := by
    cases a with
    | mk ia =>
      cases b with
      | mk ib =>
        have hid : (ia == ib) = true := h
        exact congrArg CardSubtype.mk (beq_iff_eq.mp hid)
  rfl {a} := by
    cases a with
    | mk ia =>
      exact beq_self_eq_true ia

/-! ### 1. Core Five-Color Domain, Order, Letters & English Names (CR 105.1) -/

namespace Color

/-- Canonical 0-based WUBRG index of each of the five colors (CR 105.1). -/
def wubrgIndex : Color → Nat
  | .white => 0
  | .blue => 1
  | .black => 2
  | .red => 3
  | .green => 4

/-- CR 105.1: Every `Color` is one of white, blue, black, red, or green. -/
theorem eq_one_of_five (c : Color) :
    c = .white ∨ c = .blue ∨ c = .black ∨ c = .red ∨ c = .green := by
  cases c
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- CR 105.1: `Color.all` enumerates the exact five colors in canonical WUBRG order. -/
theorem all_eq : Color.all = [.white, .blue, .black, .red, .green] := rfl

/-- CR 105.1: There are exactly five colors in `Color.all`. -/
theorem all_length : Color.all.length = 5 := rfl

/-- CR 105.1: Every color sits at its canonical WUBRG index in `Color.all`. -/
theorem all_getElem?_wubrgIndex (c : Color) : Color.all[c.wubrgIndex]? = some c := by
  cases c <;> rfl

/-- CR 105.1: Indexing `Color.all` by `idx` yields `some c` if and only if
`idx = c.wubrgIndex` (`0`..`4`). -/
theorem all_getElem?_eq_some_iff (idx : Nat) (c : Color) :
    Color.all[idx]? = some c ↔ idx = c.wubrgIndex := by
  constructor
  · intro h
    match idx with
    | 0 => simp [Color.all] at h; subst h; rfl
    | 1 => simp [Color.all] at h; subst h; rfl
    | 2 => simp [Color.all] at h; subst h; rfl
    | 3 => simp [Color.all] at h; subst h; rfl
    | 4 => simp [Color.all] at h; subst h; rfl
    | n + 5 => simp [Color.all] at h
  · rintro rfl
    exact all_getElem?_wubrgIndex c

/-- CR 105.1: There is no sixth (or higher) color in `Color.all`. -/
theorem all_getElem?_ge_five_none {idx : Nat} (hge : 5 ≤ idx) :
    Color.all[idx]? = none := by
  exact List.getElem?_eq_none (by simpa [all_length] using hge)

/-- CR 105.1: All ten unordered pairs among the five colors are pairwise distinct. -/
theorem pairwise_distinct :
    Color.white ≠ .blue ∧ Color.white ≠ .black ∧ Color.white ≠ .red ∧ Color.white ≠ .green ∧
    Color.blue ≠ .black ∧ Color.blue ≠ .red ∧ Color.blue ≠ .green ∧
    Color.black ≠ .red ∧ Color.black ≠ .green ∧ Color.red ≠ .green := by
  decide

theorem letter_white : Color.white.letter = "W" := rfl
theorem letter_blue : Color.blue.letter = "U" := rfl
theorem letter_black : Color.black.letter = "B" := rfl
theorem letter_red : Color.red.letter = "R" := rfl
theorem letter_green : Color.green.letter = "G" := rfl

/-- CR 105.1: Single-letter color abbreviations (`W`, `U`, `B`, `R`, `G`) are injective. -/
theorem letter_injective {a b : Color} (h : a.letter = b.letter) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- CR 105.1: `Color.all` maps to the exact five letters `["W", "U", "B", "R", "G"]`. -/
theorem all_map_letter : Color.all.map Color.letter = ["W", "U", "B", "R", "G"] := rfl

/-- CR 105.1 / 105.2c: Colorless mana letter `"C"` is not the letter of any color. -/
theorem letter_ne_colorless (c : Color) : c.letter ≠ "C" := by
  cases c <;> decide

theorem englishName_white : Color.white.englishName = "white" := rfl
theorem englishName_blue : Color.blue.englishName = "blue" := rfl
theorem englishName_black : Color.black.englishName = "black" := rfl
theorem englishName_red : Color.red.englishName = "red" := rfl
theorem englishName_green : Color.green.englishName = "green" := rfl

theorem toString_eq_englishName (c : Color) : toString c = c.englishName := rfl

/-- CR 105.1: English names of the five colors are injective. -/
theorem englishName_injective {a b : Color} (h : a.englishName = b.englishName) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- CR 105.1: `Color.all` maps to the exact five names
`["white", "blue", "black", "red", "green"]`. -/
theorem all_map_englishName :
    Color.all.map Color.englishName = ["white", "blue", "black", "red", "green"] := rfl

/-- CR 105.1 / 105.2c / 105.4: `"colorless"` is not the name of any color. -/
theorem englishName_ne_colorless (c : Color) : c.englishName ≠ "colorless" := by
  cases c <;> decide

/-- CR 105.1 / 105.4: `"multicolored"` is not the name of any color. -/
theorem englishName_ne_multicolored (c : Color) : c.englishName ≠ "multicolored" := by
  cases c <;> decide

theorem englishName_toLower_eq (c : Color) : c.englishName.toLower = c.englishName := by
  cases c <;> exact str_toLower_eq _ _ (by decide)

/-- Searching `Color.all` by lowercase English name finds every color uniquely. -/
theorem all_find_englishName (c : Color) :
    Color.all.find? (fun d => d.englishName.toLower == c.englishName) = some c := by
  have hfn : (fun d : Color => d.englishName.toLower == c.englishName) =
      (fun d : Color => d.englishName == c.englishName) := by
    funext d; rw [englishName_toLower_eq d]
  rw [hfn]
  cases c <;> decide

/-- Searching `Color.all` for `"colorless"` fails (CR 105.1 / 105.4). -/
theorem all_find_colorless_none :
    Color.all.find? (fun d => d.englishName.toLower == "colorless") = none := by
  have hfn : (fun d : Color => d.englishName.toLower == "colorless") =
      (fun d : Color => d.englishName == "colorless") := by
    funext d; rw [englishName_toLower_eq d]
  rw [hfn]
  decide

/-- Searching `Color.all` for `"multicolored"` fails (CR 105.1 / 105.4). -/
theorem all_find_multicolored_none :
    Color.all.find? (fun d => d.englishName.toLower == "multicolored") = none := by
  have hfn : (fun d : Color => d.englishName.toLower == "multicolored") =
      (fun d : Color => d.englishName == "multicolored") := by
    funext d; rw [englishName_toLower_eq d]
  rw [hfn]
  decide

end Color

/-! ### 2. `ColorSet` Five-Color Subset Algebra & Ten Color Pairs (CR 105.1 / 105.2a–c / 105.5) -/

namespace ColorSet

/-- Two `ColorSet`s are equal if and only if they contain the same subset of
the five colors (CR 105.1). -/
theorem ext_iff (a b : ColorSet) :
    a = b ↔ ∀ c : Color, a.contains c = b.contains c := by
  constructor
  · rintro rfl _; rfl
  · intro h
    cases a with
    | mk wa ua ba ra ga =>
      cases b with
      | mk wb ub bb rb gb =>
        have hw : wa = wb := h .white
        have hu : ua = ub := h .blue
        have hb : ba = bb := h .black
        have hr : ra = rb := h .red
        have hg : ga = gb := h .green
        subst hw; subst hu; subst hb; subst hr; subst hg
        rfl

theorem allColors_eq :
    ColorSet.ofList Color.all =
      { white := true, blue := true, black := true, red := true, green := true } := rfl

theorem allColors_contains (c : Color) :
    (ColorSet.ofList Color.all).contains c = true := by
  cases c <;> rfl

theorem allColors_count : (ColorSet.ofList Color.all).count = 5 := rfl

/-- CR 105.1: A `ColorSet` has count `5` if and only if it is the unique set of
all five colors. -/
theorem count_eq_five_iff (s : ColorSet) :
    s.count = 5 ↔ s = ColorSet.ofList Color.all := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

/-- CR 105.1 / 105.2c: A `ColorSet` is colorless if and only if it contains none
of the five colors. -/
theorem isColorless_iff_forall_not_contains (s : ColorSet) :
    s.isColorless = true ↔ ∀ c : Color, s.contains c = false := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
      constructor <;> intro h
    · intro c; cases c <;> rfl
    · rfl
    all_goals
      first
      | exact absurd h (by decide)
      | exact absurd (h .white) (by decide)
      | exact absurd (h .blue) (by decide)
      | exact absurd (h .black) (by decide)
      | exact absurd (h .red) (by decide)
      | exact absurd (h .green) (by decide)

theorem isColorless_iff_eq_empty (s : ColorSet) :
    s.isColorless = true ↔ s = ColorSet.empty := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

theorem empty_contains_false (c : Color) : ColorSet.empty.contains c = false := by
  cases c <;> rfl

theorem singleton_contains_iff (c d : Color) :
    (ColorSet.singleton c).contains d = true ↔ c = d := by
  cases c <;> cases d <;> decide

theorem singleton_count (c : Color) : (ColorSet.singleton c).count = 1 := by
  cases c <;> rfl

theorem singleton_isColorless_false (c : Color) :
    (ColorSet.singleton c).isColorless = false := by
  cases c <;> rfl

theorem insert_contains_iff (s : ColorSet) (c d : Color) :
    (s.insert c).contains d = (s.contains d || (c == d)) := by
  cases s; cases c <;> cases d <;> simp [insert, contains]

theorem mem_toList_iff (s : ColorSet) (c : Color) :
    c ∈ s.toList ↔ s.contains c = true := by
  simp [toList, Color.all_complete]

theorem toList_nodup (s : ColorSet) : s.toList.Nodup := by
  exact Color.all_nodup.filter s.contains

theorem toList_length_le_five (s : ColorSet) : s.toList.length ≤ 5 := by
  rw [toList_length]
  exact count_le_five s

theorem toList_allColors : (ColorSet.ofList Color.all).toList = Color.all := rfl

/-- CR 105.1 / 105.2a–c: Every `ColorSet` is exclusively colorless (`count = 0`),
monocolored (`count = 1`), or multicolored (`2 ≤ count ≤ 5`). -/
theorem partition_colorless_mono_multi (s : ColorSet) :
    (s.isColorless = true ∧ s.isMonocolored = false ∧ s.isMulticolored = false) ∨
    (s.isColorless = false ∧ s.isMonocolored = true ∧ s.isMulticolored = false) ∨
    (s.isColorless = false ∧ s.isMonocolored = false ∧ s.isMulticolored = true) := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

/-- CR 105.1 / 105.5: The ten color pairs in `ColorSet.colorPairs` are distinct. -/
theorem colorPairs_nodup : ColorSet.colorPairs.Nodup := by
  decide

/-- CR 105.1 / 105.5: `ColorSet.colorPairs` contains every 2-color combination
of the five colors and nothing else. -/
theorem mem_colorPairs_iff (s : ColorSet) :
    s ∈ ColorSet.colorPairs ↔ s.isColorPair = true := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
      simp [colorPairs, colorPairs.pairs, Color.all, ofList, insert, empty, isColorPair, count]

end ColorSet

/-! ### 3. Five Colored Mana Types & Five Basic Land Types (CR 105.1 / 106.1a–b / 202.2 / 305.6) -/

theorem ManaType.colored_injective {a b : Color} (h : ManaType.colored a = .colored b) :
    a = b := by
  injection h

theorem ManaType.colored_ne_colorless (c : Color) : ManaType.colored c ≠ .colorless := by
  intro h; cases h

theorem anyColorMana_eq :
    anyColorMana = #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green] := rfl

/-- CR 105.1 / 106.1a: `anyColorMana` contains exactly the five colors of mana. -/
theorem anyColorMana_size : anyColorMana.size = 5 := rfl

theorem anyColorMana_toList_nodup : anyColorMana.toList.Nodup := by
  decide

/-- CR 105.1 / 106.1a–b: A `ManaType` belongs to `anyColorMana` if and only if
it is one of the five colored mana types (never `.colorless`). -/
theorem mem_anyColorMana_iff (t : ManaType) :
    t ∈ anyColorMana ↔ ∃ c : Color, t = .colored c := by
  cases t with
  | colorless =>
    constructor
    · intro h; simp [anyColorMana, Color.all] at h
    · rintro ⟨c, hc⟩; cases hc
  | colored c =>
    constructor
    · intro _; exact ⟨c, rfl⟩
    · intro _; cases c <;> simp [anyColorMana, Color.all]

theorem colorless_not_mem_anyColorMana : ManaType.colorless ∉ anyColorMana := by
  intro h
  rcases (mem_anyColorMana_iff .colorless).mp h with ⟨c, hc⟩
  cases hc

/-- CR 105.1 / 106.1a: A color-only `.colorAmong` mana output offers exactly
the five colors of mana (`anyColorMana`). -/
theorem ManaOutput.types_colorAmong_color_only (allowed : Array ManaType) :
    (ManaOutput.colorAmong allowed false).types = anyColorMana := rfl

/-- CR 105.1 / 106.1a: Naming `.colorless` on a color-only `.colorAmong` output
is rejected (`none`). -/
theorem ManaOutput.withType_colorAmong_colorless_none (allowed : Array ManaType) :
    (ManaOutput.colorAmong allowed false).withType .colorless = none := rfl

/-- CR 105.1 / 106.1a: Naming any of the five colors on a color-only
`.colorAmong` output is accepted (`isSome = true`). -/
theorem ManaOutput.withType_colorAmong_colored_isSome (allowed : Array ManaType) (c : Color) :
    ((ManaOutput.colorAmong allowed false).withType (.colored c)).isSome = true := by
  simp [ManaOutput.withType]

theorem ManaSymbol.colorContribution_colored (c : Color) :
    (ManaSymbol.colored c).colorContribution = ColorSet.singleton c := rfl

theorem ManaSymbol.colorContribution_colorless :
    ManaSymbol.colorless.colorContribution = ColorSet.empty := rfl

theorem ManaSymbol.colorContribution_generic (n : Nat) :
    (ManaSymbol.generic n).colorContribution = ColorSet.empty := rfl

theorem ManaCost.colors_ofColor (c : Color) :
    (ManaCost.ofColor c).colors = ColorSet.singleton c := by
  cases c <;> rfl

theorem ManaCost.colors_ofColors_all :
    (ManaCost.ofColors Color.all).colors = ColorSet.ofList Color.all := by
  simp [ManaCost.colors, ManaCost.ofColors, Color.all, ManaSymbol.colorContribution,
    ColorSet.ofList, ColorSet.union, ColorSet.insert, ColorSet.singleton, ColorSet.empty]

namespace CardSubtype

theorem basicLandSubtypes_eq :
    CardSubtype.basicLandSubtypes = #[.plains, .island, .swamp, .mountain, .forest] := rfl

/-- CR 105.1 / 305.6: There are exactly five basic land types. -/
theorem basicLandSubtypes_size : CardSubtype.basicLandSubtypes.size = 5 := rfl

theorem plains_englishName : CardSubtype.plains.englishName = "Plains" := by
  unfold plains; exact CardSubtype.ofName_englishName "Plains" _
theorem island_englishName : CardSubtype.island.englishName = "Island" := by
  unfold island; exact CardSubtype.ofName_englishName "Island" _
theorem swamp_englishName : CardSubtype.swamp.englishName = "Swamp" := by
  unfold swamp; exact CardSubtype.ofName_englishName "Swamp" _
theorem mountain_englishName : CardSubtype.mountain.englishName = "Mountain" := by
  unfold mountain; exact CardSubtype.ofName_englishName "Mountain" _
theorem forest_englishName : CardSubtype.forest.englishName = "Forest" := by
  unfold forest; exact CardSubtype.ofName_englishName "Forest" _

private theorem ne_of_englishName_ne {a b : CardSubtype} {na nb : String}
    (ha : a.englishName = na) (hb : b.englishName = nb) (hne : na ≠ nb) : a ≠ b := by
  intro h
  have he := congrArg CardSubtype.englishName h
  rw [ha, hb] at he
  exact hne he

private theorem basicLand_ne_pairs :
    CardSubtype.plains ≠ .island ∧ CardSubtype.plains ≠ .swamp ∧
    CardSubtype.plains ≠ .mountain ∧ CardSubtype.plains ≠ .forest ∧
    CardSubtype.island ≠ .swamp ∧ CardSubtype.island ≠ .mountain ∧
    CardSubtype.island ≠ .forest ∧ CardSubtype.swamp ≠ .mountain ∧
    CardSubtype.swamp ≠ .forest ∧ CardSubtype.mountain ≠ .forest :=
  ⟨ne_of_englishName_ne plains_englishName island_englishName (by decide),
   ne_of_englishName_ne plains_englishName swamp_englishName (by decide),
   ne_of_englishName_ne plains_englishName mountain_englishName (by decide),
   ne_of_englishName_ne plains_englishName forest_englishName (by decide),
   ne_of_englishName_ne island_englishName swamp_englishName (by decide),
   ne_of_englishName_ne island_englishName mountain_englishName (by decide),
   ne_of_englishName_ne island_englishName forest_englishName (by decide),
   ne_of_englishName_ne swamp_englishName mountain_englishName (by decide),
   ne_of_englishName_ne swamp_englishName forest_englishName (by decide),
   ne_of_englishName_ne mountain_englishName forest_englishName (by decide)⟩

theorem basicLandManaColor?_plains : CardSubtype.plains.basicLandManaColor? = some .white := by
  unfold basicLandManaColor?
  simp
theorem basicLandManaColor?_island : CardSubtype.island.basicLandManaColor? = some .blue := by
  unfold basicLandManaColor?
  have h1 : (CardSubtype.island == .plains) = false := beq_false_of_ne basicLand_ne_pairs.1.symm
  simp [h1]
theorem basicLandManaColor?_swamp : CardSubtype.swamp.basicLandManaColor? = some .black := by
  unfold basicLandManaColor?
  have h1 : (CardSubtype.swamp == .plains) = false := beq_false_of_ne basicLand_ne_pairs.2.1.symm
  have h2 : (CardSubtype.swamp == .island) = false := beq_false_of_ne basicLand_ne_pairs.2.2.2.2.1.symm
  simp [h1, h2]
theorem basicLandManaColor?_mountain : CardSubtype.mountain.basicLandManaColor? = some .red := by
  unfold basicLandManaColor?
  have h1 : (CardSubtype.mountain == .plains) = false := beq_false_of_ne basicLand_ne_pairs.2.2.1.symm
  have h2 : (CardSubtype.mountain == .island) = false := beq_false_of_ne basicLand_ne_pairs.2.2.2.2.2.1.symm
  have h3 : (CardSubtype.mountain == .swamp) = false := beq_false_of_ne basicLand_ne_pairs.2.2.2.2.2.2.2.1.symm
  simp [h1, h2, h3]
theorem basicLandManaColor?_forest : CardSubtype.forest.basicLandManaColor? = some .green := by
  unfold basicLandManaColor?
  have h1 : (CardSubtype.forest == .plains) = false := beq_false_of_ne basicLand_ne_pairs.2.2.2.1.symm
  have h2 : (CardSubtype.forest == .island) = false := beq_false_of_ne basicLand_ne_pairs.2.2.2.2.2.2.1.symm
  have h3 : (CardSubtype.forest == .swamp) = false := beq_false_of_ne basicLand_ne_pairs.2.2.2.2.2.2.2.2.1.symm
  have h4 : (CardSubtype.forest == .mountain) = false := beq_false_of_ne basicLand_ne_pairs.2.2.2.2.2.2.2.2.2.symm
  simp [h1, h2, h3, h4]

/-- CR 105.1 / 305.6: The five basic land types map in exact WUBRG order onto
the five colors of Magic. -/
theorem basicLandSubtypes_map_manaColor :
    CardSubtype.basicLandSubtypes.toList.filterMap CardSubtype.basicLandManaColor? = Color.all := by
  simp [basicLandSubtypes, Color.all, basicLandManaColor?_plains, basicLandManaColor?_island,
    basicLandManaColor?_swamp, basicLandManaColor?_mountain, basicLandManaColor?_forest]

/-- CR 105.1 / 305.6: `basicLandManaColor?` establishes the exact 1-to-1
correspondence between `{Plains, Island, Swamp, Mountain, Forest}` and the five
colors `{white, blue, black, red, green}`. -/
theorem basicLandManaColor?_eq_some_iff (s : CardSubtype) (c : Color) :
    s.basicLandManaColor? = some c ↔
      (s = .plains ∧ c = .white) ∨
      (s = .island ∧ c = .blue) ∨
      (s = .swamp ∧ c = .black) ∨
      (s = .mountain ∧ c = .red) ∨
      (s = .forest ∧ c = .green) := by
  have hne := basicLand_ne_pairs
  unfold basicLandManaColor?
  by_cases h1 : s = .plains
  · subst h1
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
    constructor
    · intro hc; exact Or.inl ⟨trivial, hc.symm⟩
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · rfl
      · exact absurd h hne.1
      · exact absurd h hne.2.1
      · exact absurd h hne.2.2.1
      · exact absurd h hne.2.2.2.1
  · have hb1 : (s == .plains) = false := beq_false_of_ne h1
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : s = .island
    · subst h2
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · intro hc; exact Or.inr (Or.inl ⟨trivial, hc.symm⟩)
      · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact absurd h hne.1.symm
        · rfl
        · exact absurd h hne.2.2.2.2.1
        · exact absurd h hne.2.2.2.2.2.1
        · exact absurd h hne.2.2.2.2.2.2.1
    · have hb2 : (s == .island) = false := beq_false_of_ne h2
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : s = .swamp
      · subst h3
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
        constructor
        · intro hc; exact Or.inr (Or.inr (Or.inl ⟨trivial, hc.symm⟩))
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact absurd h hne.2.1.symm
          · exact absurd h hne.2.2.2.2.1.symm
          · rfl
          · exact absurd h hne.2.2.2.2.2.2.2.1
          · exact absurd h hne.2.2.2.2.2.2.2.2.1
      · have hb3 : (s == .swamp) = false := beq_false_of_ne h3
        simp only [hb3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : s = .mountain
        · subst h4
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
          constructor
          · intro hc; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, hc.symm⟩)))
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩)
            · exact absurd h hne.2.2.1.symm
            · exact absurd h hne.2.2.2.2.2.1.symm
            · exact absurd h hne.2.2.2.2.2.2.2.1.symm
            · rfl
            · exact absurd h hne.2.2.2.2.2.2.2.2.2
        · have hb4 : (s == .mountain) = false := beq_false_of_ne h4
          simp only [hb4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : s = .forest
          · subst h5
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
            constructor
            · intro hc; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, hc.symm⟩)))
            · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩)
              · exact absurd h hne.2.2.2.1.symm
              · exact absurd h hne.2.2.2.2.2.2.1.symm
              · exact absurd h hne.2.2.2.2.2.2.2.2.1.symm
              · exact absurd h hne.2.2.2.2.2.2.2.2.2.symm
              · rfl
          · have hb5 : (s == .forest) = false := beq_false_of_ne h5
            simp only [hb5, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
            rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
            · exact h1 h
            · exact h2 h
            · exact h3 h
            · exact h4 h
            · exact h5 h

end CardSubtype

/-! ### 4. Oracle Color Parsing & Layer-3 Text-Change Closure (CR 105.1 / 107.13 / 612.2 / 613.1c) -/

namespace Parser

private def matchColorWordLow : String → Option Color
  | "white" => some .white
  | "blue" => some .blue
  | "black" => some .black
  | "red" => some .red
  | "green" => some .green
  | _ => none

private theorem parseColorWord?_of_lower (raw low : String)
    (hcomma : stripTrailingComma raw = raw)
    (hlow : lower raw = low) :
    parseColorWord? raw = matchColorWordLow low := by
  unfold parseColorWord?
  rw [hcomma]
  change matchColorWordLow (lower raw) = matchColorWordLow low
  exact congrArg matchColorWordLow hlow

/-- CR 105.1: `parseColorWord?` round-trips every color's English name. -/
theorem parseColorWord?_englishName (c : Color) :
    parseColorWord? c.englishName = some c := by
  cases c with
  | white =>
    exact parseColorWord?_of_lower "white" "white"
      (stripTrailingComma_eq_self "white" (by decide))
      (lowerAscii_eq "white" "white" (by decide))
  | blue =>
    exact parseColorWord?_of_lower "blue" "blue"
      (stripTrailingComma_eq_self "blue" (by decide))
      (lowerAscii_eq "blue" "blue" (by decide))
  | black =>
    exact parseColorWord?_of_lower "black" "black"
      (stripTrailingComma_eq_self "black" (by decide))
      (lowerAscii_eq "black" "black" (by decide))
  | red =>
    exact parseColorWord?_of_lower "red" "red"
      (stripTrailingComma_eq_self "red" (by decide))
      (lowerAscii_eq "red" "red" (by decide))
  | green =>
    exact parseColorWord?_of_lower "green" "green"
      (stripTrailingComma_eq_self "green" (by decide))
      (lowerAscii_eq "green" "green" (by decide))

/-- CR 105.1: `parseColorWord?` accepts uppercase color names for all five colors. -/
theorem parseColorWord?_upper (c : Color) :
    parseColorWord? c.englishName.toUpper = some c := by
  cases c with
  | white =>
    rw [show Color.white.englishName.toUpper = "WHITE" from str_toUpper_eq _ _ (by decide)]
    exact parseColorWord?_of_lower "WHITE" "white"
      (stripTrailingComma_eq_self "WHITE" (by decide))
      (lowerAscii_eq "WHITE" "white" (by decide))
  | blue =>
    rw [show Color.blue.englishName.toUpper = "BLUE" from str_toUpper_eq _ _ (by decide)]
    exact parseColorWord?_of_lower "BLUE" "blue"
      (stripTrailingComma_eq_self "BLUE" (by decide))
      (lowerAscii_eq "BLUE" "blue" (by decide))
  | black =>
    rw [show Color.black.englishName.toUpper = "BLACK" from str_toUpper_eq _ _ (by decide)]
    exact parseColorWord?_of_lower "BLACK" "black"
      (stripTrailingComma_eq_self "BLACK" (by decide))
      (lowerAscii_eq "BLACK" "black" (by decide))
  | red =>
    rw [show Color.red.englishName.toUpper = "RED" from str_toUpper_eq _ _ (by decide)]
    exact parseColorWord?_of_lower "RED" "red"
      (stripTrailingComma_eq_self "RED" (by decide))
      (lowerAscii_eq "RED" "red" (by decide))
  | green =>
    rw [show Color.green.englishName.toUpper = "GREEN" from str_toUpper_eq _ _ (by decide)]
    exact parseColorWord?_of_lower "GREEN" "green"
      (stripTrailingComma_eq_self "GREEN" (by decide))
      (lowerAscii_eq "GREEN" "green" (by decide))

/-- CR 105.1 / 105.2c: `"colorless"` is not parsed as a color word. -/
theorem parseColorWord?_colorless_none :
    parseColorWord? "colorless" = none :=
  parseColorWord?_of_lower "colorless" "colorless"
    (stripTrailingComma_eq_self "colorless" (by decide))
    (lowerAscii_eq "colorless" "colorless" (by decide))

/-- CR 105.1 / 105.4: `"multicolored"` is not parsed as a color word. -/
theorem parseColorWord?_multicolored_none :
    parseColorWord? "multicolored" = none :=
  parseColorWord?_of_lower "multicolored" "multicolored"
    (stripTrailingComma_eq_self "multicolored" (by decide))
    (lowerAscii_eq "multicolored" "multicolored" (by decide))

theorem parseColorWord?_noncolor_none :
    parseColorWord? "purple" = none ∧
    parseColorWord? "gold" = none ∧
    parseColorWord? "" = none :=
  ⟨parseColorWord?_of_lower "purple" "purple"
      (stripTrailingComma_eq_self "purple" (by decide))
      (lowerAscii_eq "purple" "purple" (by decide)),
   parseColorWord?_of_lower "gold" "gold"
      (stripTrailingComma_eq_self "gold" (by decide))
      (lowerAscii_eq "gold" "gold" (by decide)),
   parseColorWord?_of_lower "" ""
      (stripTrailingComma_eq_self "" (by decide))
      (lowerAscii_eq "" "" (by decide))⟩

private def matchColorNameLow : String → Option Color
  | "white" | "w" => some .white
  | "blue" | "u" => some .blue
  | "black" | "b" => some .black
  | "red" | "r" => some .red
  | "green" | "g" => some .green
  | _ => none

private theorem parseColorName_of_norm (w low : String)
    (htr : w.trimAscii.copy = w)
    (hlow : OracleNorm.lowerAscii w = low) :
    parseColorName w = matchColorNameLow low := by
  unfold parseColorName
  rw [htr]
  change matchColorNameLow (OracleNorm.lowerAscii w) = matchColorNameLow low
  exact congrArg matchColorNameLow hlow

/-- CR 105.1 / 107.13: `parseColorName` accepts every color's English name. -/
theorem parseColorName_englishName (c : Color) :
    parseColorName c.englishName = some c := by
  cases c with
  | white =>
    exact parseColorName_of_norm "white" "white"
      (trimAscii_copy_eq_self_of_no_ws "white" (by decide))
      (lowerAscii_eq "white" "white" (by decide))
  | blue =>
    exact parseColorName_of_norm "blue" "blue"
      (trimAscii_copy_eq_self_of_no_ws "blue" (by decide))
      (lowerAscii_eq "blue" "blue" (by decide))
  | black =>
    exact parseColorName_of_norm "black" "black"
      (trimAscii_copy_eq_self_of_no_ws "black" (by decide))
      (lowerAscii_eq "black" "black" (by decide))
  | red =>
    exact parseColorName_of_norm "red" "red"
      (trimAscii_copy_eq_self_of_no_ws "red" (by decide))
      (lowerAscii_eq "red" "red" (by decide))
  | green =>
    exact parseColorName_of_norm "green" "green"
      (trimAscii_copy_eq_self_of_no_ws "green" (by decide))
      (lowerAscii_eq "green" "green" (by decide))

/-- CR 105.1 / 107.13: `parseColorName` accepts every color's WUBRG letter. -/
theorem parseColorName_letter (c : Color) :
    parseColorName c.letter = some c := by
  cases c with
  | white =>
    exact parseColorName_of_norm "W" "w"
      (trimAscii_copy_eq_self_of_no_ws "W" (by decide))
      (lowerAscii_eq "W" "w" (by decide))
  | blue =>
    exact parseColorName_of_norm "U" "u"
      (trimAscii_copy_eq_self_of_no_ws "U" (by decide))
      (lowerAscii_eq "U" "u" (by decide))
  | black =>
    exact parseColorName_of_norm "B" "b"
      (trimAscii_copy_eq_self_of_no_ws "B" (by decide))
      (lowerAscii_eq "B" "b" (by decide))
  | red =>
    exact parseColorName_of_norm "R" "r"
      (trimAscii_copy_eq_self_of_no_ws "R" (by decide))
      (lowerAscii_eq "R" "r" (by decide))
  | green =>
    exact parseColorName_of_norm "G" "g"
      (trimAscii_copy_eq_self_of_no_ws "G" (by decide))
      (lowerAscii_eq "G" "g" (by decide))

/-- CR 105.1 / 105.2c / 107.13: `parseColorName` rejects `"colorless"` and `"C"`. -/
theorem parseColorName_colorless_none :
    parseColorName "colorless" = none :=
  parseColorName_of_norm "colorless" "colorless"
    (trimAscii_copy_eq_self_of_no_ws "colorless" (by decide))
    (lowerAscii_eq "colorless" "colorless" (by decide))

theorem parseColorName_letter_C_none :
    parseColorName "C" = none :=
  parseColorName_of_norm "C" "c"
    (trimAscii_copy_eq_self_of_no_ws "C" (by decide))
    (lowerAscii_eq "C" "c" (by decide))

theorem parseColorName_multicolored_none :
    parseColorName "multicolored" = none :=
  parseColorName_of_norm "multicolored" "multicolored"
    (trimAscii_copy_eq_self_of_no_ws "multicolored" (by decide))
    (lowerAscii_eq "multicolored" "multicolored" (by decide))

end Parser

/-- CR 105.1 / 612.2: Replacing color word `fromC` with `toC` maps `fromC` to `toC`. -/
theorem TextChange.applyColor_replaceColorWord_same (fromC toC : Color) :
    TextChange.applyColor #[.replaceColorWord fromC toC] fromC = toC := by
  cases fromC <;> cases toC <;> decide

/-- CR 105.1 / 612.2: Replacing color word `fromC` with `toC` leaves any other
color `c ≠ fromC` unchanged. -/
theorem TextChange.applyColor_replaceColorWord_other {fromC toC c : Color} (hne : c ≠ fromC) :
    TextChange.applyColor #[.replaceColorWord fromC toC] c = c := by
  cases fromC <;> cases toC <;> cases c <;> first | exact absurd rfl hne | decide

/-- CR 105.1 / 612.2: Creature-type text changes leave color words unchanged. -/
theorem TextChange.applyColor_replaceCreatureType_eq (fromSub toSub : CardSubtype) (c : Color) :
    TextChange.applyColor #[.replaceCreatureType fromSub toSub] c = c := by
  cases c <;> rfl

/-- CR 105.1 / 105.2c / 612.2: Layer-3 text changes never turn a colorless
`ColorSet` into a colored one. -/
theorem ColorSet.applyTextChanges_isColorless_preserves (tcs : Array TextChange)
    {s : ColorSet} (h : s.isColorless = true) :
    HasTextChange.applyTextChanges tcs s = s := by
  change (if tcs.isEmpty || s.isColorless then s
    else ColorSet.ofList (s.toList.map (HasTextChange.applyTextChanges tcs))) = s
  simp [h]

/-! ### 5. Runtime Five-Color Choice Enforcement & Concrete Witnesses (CR 105.1 / 105.4 / 105.5 / 614.1c / 616.1e) -/

namespace Game

/-- Post-choice state produced after logging and delivering a chosen color `c`
for a `manaLeft = 0` color-choice prompt. -/
def deliverColorChoiceResult (g : Game) (p : PlayerId) (c : Color) : Game :=
  let g1 := g.logMsg s!"{g.playerName p} chooses {c.englishName}"
  match g1.deliverStepOutcomeToInterp? { chosenColor? := some c, succeeded := true } with
  | some g' => g'.finishResolutionChoice
  | none => g1.finishResolutionChoice

private theorem answerChooseOption_color_eq (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec) (answer : ChoiceAnswer) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec) answer =
      g.answerChooseOptionBasic p (.color 0 restriction? prompt addSpec) answer := rfl

/-- CR 105.1 / 105.4: Answering a color-choice prompt (`manaLeft = 0`,
`allowColorless = false`) with `.mode c.wubrgIndex` (`0`..`4`) succeeds for each
of the five colors and delivers `chosenColor? := some c`. -/
theorem answerChooseOption_color_mode_valid (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hno : addSpec.allowColorless = false) (c : Color) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec)
        (.mode c.wubrgIndex) =
      .ok (deliverColorChoiceResult g p c) := by
  rw [answerChooseOption_color_eq]
  unfold answerChooseOptionBasic deliverColorChoiceResult
  have hget : Color.all[c.wubrgIndex]? = some c := Color.all_getElem?_wubrgIndex c
  simp only [Nat.not_lt_zero, ↓reduceIte, hno, Bool.and_false, hget]
  cases hdel :
      (g.logMsg s!"{g.playerName p} chooses {c.englishName}").deliverStepOutcomeToInterp?
        { chosenColor? := some c, succeeded := true } <;> rfl

/-- CR 105.1 / 105.4: Answering a color-choice prompt (`manaLeft = 0`,
`allowColorless = false`) with any mode index `idx ≥ 5` (including `5` for
colorless) is rejected. -/
theorem answerChooseOption_color_mode_ge_five_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hno : addSpec.allowColorless = false) {idx : Nat} (hge : 5 ≤ idx) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec) (.mode idx) =
      .error "Choose white, blue, black, red, or green (0-4)" := by
  rw [answerChooseOption_color_eq]
  unfold answerChooseOptionBasic
  have hnone : Color.all[idx]? = none := Color.all_getElem?_ge_five_none hge
  simp [hno, hnone, throw, throwThe, MonadExceptOf.throw]

/-- CR 105.1 / 105.4: Declining a color-choice prompt (`manaLeft = 0`,
`allowColorless = false`) is rejected. -/
theorem answerChooseOption_color_decline_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hno : addSpec.allowColorless = false) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec) .decline =
      .error "Choose a color (mode 0-4 or color name)" := by
  rw [answerChooseOption_color_eq]
  unfold answerChooseOptionBasic
  simp [hno, throw, throwThe, MonadExceptOf.throw]

/-- CR 105.1 / 105.4: Answering a color-choice prompt by naming any of the five
colors (`"white"`, `"blue"`, `"black"`, `"red"`, `"green"`) succeeds and
delivers `chosenColor? := some c`. -/
theorem answerChooseOption_color_name_valid (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hno : addSpec.allowColorless = false) (c : Color) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec)
        (.name c.englishName) =
      .ok (deliverColorChoiceResult g p c) := by
  rw [answerChooseOption_color_eq]
  unfold answerChooseOptionBasic deliverColorChoiceResult
  have htr : c.englishName.trimAscii.toString = c.englishName := by
    cases c <;> exact trimAscii_toString_eq_self_of_no_ws _ (by decide)
  have hnorm : c.englishName.trimAscii.toString.toLower = c.englishName := by
    rw [htr, Color.englishName_toLower_eq c]
  have hfind : Color.all.find? (fun d => d.englishName.toLower == c.englishName) = some c :=
    Color.all_find_englishName c
  simp only [Nat.not_lt_zero, ↓reduceIte, hno, Bool.and_false, hnorm, hfind]
  cases hdel :
      (g.logMsg s!"{g.playerName p} chooses {c.englishName}").deliverStepOutcomeToInterp?
        { chosenColor? := some c, succeeded := true } <;> rfl

/-- CR 105.1 / 105.4: Any name that does not match one of the five colors (after
ASCII trimming and lowercasing) is rejected by `answerChooseOption`. -/
theorem answerChooseOption_color_name_rejects_noncolor (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hno : addSpec.allowColorless = false) (s : String)
    (hnone : Color.all.find? (fun d => d.englishName.toLower == s.trimAscii.toString.toLower) = none) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec) (.name s) =
      .error "Choose a color" := by
  rw [answerChooseOption_color_eq]
  unfold answerChooseOptionBasic
  have hnone' : Color.all.find? (fun d => d.englishName.toLower == s.trimAscii.copy.toLower) = none := hnone
  simp [hno, hnone', throw, throwThe, MonadExceptOf.throw]

/-- CR 105.1 / 105.4: Naming `"colorless"` on a color-choice prompt
(`allowColorless = false`) is rejected. -/
theorem answerChooseOption_color_name_colorless_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hno : addSpec.allowColorless = false) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec)
        (.name "colorless") =
      .error "Choose a color" := by
  have htr : "colorless".trimAscii.toString = "colorless" :=
    trimAscii_toString_eq_self_of_no_ws "colorless" (by decide)
  have hlow : "colorless".toLower = "colorless" := str_toLower_eq _ _ (by decide)
  exact answerChooseOption_color_name_rejects_noncolor g p resolvingForObj restriction? prompt addSpec
    hno "colorless" (by rw [htr, hlow]; exact Color.all_find_colorless_none)

/-- CR 105.1 / 105.4: Naming `"multicolored"` on a color-choice prompt
(`allowColorless = false`) is rejected. -/
theorem answerChooseOption_color_name_multicolored_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (restriction? : Option ManaSpendRestriction)
    (prompt : String) (addSpec : ManaAddChoiceSpec)
    (hno : addSpec.allowColorless = false) :
    g.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec)
        (.name "multicolored") =
      .error "Choose a color" := by
  have htr : "multicolored".trimAscii.toString = "multicolored" :=
    trimAscii_toString_eq_self_of_no_ws "multicolored" (by decide)
  have hlow : "multicolored".toLower = "multicolored" := str_toLower_eq _ _ (by decide)
  exact answerChooseOption_color_name_rejects_noncolor g p resolvingForObj restriction? prompt addSpec
    hno "multicolored" (by rw [htr, hlow]; exact Color.all_find_multicolored_none)

private theorem withFreshTaskScopeM_ok {ε : Type} (g g1 : Game) (f : Game → Except ε Game)
    (h : f { g with taskInsertBase := some g.tasks.size } = .ok g1) :
    g.withFreshTaskScopeM f =
      .ok { g1 with taskInsertBase := g.taskInsertBase.map (remapTaskInsertBase g.tasks g1.tasks) } := by
  unfold withFreshTaskScopeM withFreshTaskScopeReturnM
  simp [h, bind, Except.bind, pure, Except.pure]

private theorem withFreshTaskScopeM_error {ε : Type} (g : Game) (e : ε) (f : Game → Except ε Game)
    (h : f { g with taskInsertBase := some g.tasks.size } = .error e) :
    g.withFreshTaskScopeM f = .error e := by
  unfold withFreshTaskScopeM withFreshTaskScopeReturnM
  simp [h, bind, Except.bind]

private theorem answerResolutionChoice_color_reduce (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (answer : ChoiceAnswer)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.answerResolutionChoice p answer =
      g.withFreshTaskScopeM (fun g0 =>
        let g1 := g0.change (.pending .none)
        let resolvingForObj :=
          g1.resolvingAbility <|>
            g1.resolvingSpell <|>
            (g1.currentResolvingContext?.bind Prod.fst)
        g1.answerChooseOption p resolvingForObj (.color 0 restriction? prompt addSpec) answer) := by
  unfold answerResolutionChoice
  rw [hpending]
  have hpne : (p != p) = false := by
    cases p with
    | mk n =>
      change (!(n == n)) = false
      simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte]

/-- CR 105.1 / 105.4: `answerResolutionChoice` accepts each of the five colors'
WUBRG mode indices (`0`..`4`). -/
theorem answerResolutionChoice_color_mode_valid (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false) (c : Color)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    (g.answerResolutionChoice p (.mode c.wubrgIndex)).isOk = true := by
  rw [answerResolutionChoice_color_reduce g p restriction? prompt addSpec _ hpending]
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  let res := g1.resolvingAbility <|> g1.resolvingSpell <|> (g1.currentResolvingContext?.bind Prod.fst)
  have hstep :
      g1.answerChooseOption p res (.color 0 restriction? prompt addSpec) (.mode c.wubrgIndex) =
        .ok (deliverColorChoiceResult g1 p c) :=
    answerChooseOption_color_mode_valid g1 p res restriction? prompt addSpec hno c
  rw [withFreshTaskScopeM_ok g (deliverColorChoiceResult g1 p c) _ hstep]
  rfl

/-- CR 105.1 / 105.4: `answerResolutionChoice` rejects any mode index `≥ 5` on a
color-choice prompt (`allowColorless = false`). -/
theorem answerResolutionChoice_color_mode_ge_five_error (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    {idx : Nat} (hge : 5 ≤ idx)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.answerResolutionChoice p (.mode idx) =
      .error "Choose white, blue, black, red, or green (0-4)" := by
  rw [answerResolutionChoice_color_reduce g p restriction? prompt addSpec _ hpending]
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  let res := g1.resolvingAbility <|> g1.resolvingSpell <|> (g1.currentResolvingContext?.bind Prod.fst)
  exact withFreshTaskScopeM_error g _ _
    (answerChooseOption_color_mode_ge_five_error g1 p res restriction? prompt addSpec hno hge)

/-- CR 105.1 / 105.4: `answerResolutionChoice` accepts each of the five color
names on a color-choice prompt (`allowColorless = false`). -/
theorem answerResolutionChoice_color_name_valid (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false) (c : Color)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    (g.answerResolutionChoice p (.name c.englishName)).isOk = true := by
  rw [answerResolutionChoice_color_reduce g p restriction? prompt addSpec _ hpending]
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  let res := g1.resolvingAbility <|> g1.resolvingSpell <|> (g1.currentResolvingContext?.bind Prod.fst)
  have hstep :
      g1.answerChooseOption p res (.color 0 restriction? prompt addSpec) (.name c.englishName) =
        .ok (deliverColorChoiceResult g1 p c) :=
    answerChooseOption_color_name_valid g1 p res restriction? prompt addSpec hno c
  rw [withFreshTaskScopeM_ok g (deliverColorChoiceResult g1 p c) _ hstep]
  rfl

/-- CR 105.1 / 105.4: `answerResolutionChoice` rejects `"colorless"` on a
color-choice prompt (`allowColorless = false`). -/
theorem answerResolutionChoice_color_name_colorless_error (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.answerResolutionChoice p (.name "colorless") = .error "Choose a color" := by
  rw [answerResolutionChoice_color_reduce g p restriction? prompt addSpec _ hpending]
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  let res := g1.resolvingAbility <|> g1.resolvingSpell <|> (g1.currentResolvingContext?.bind Prod.fst)
  exact withFreshTaskScopeM_error g _ _
    (answerChooseOption_color_name_colorless_error g1 p res restriction? prompt addSpec hno)

/-- CR 105.1 / 105.4: `answerResolutionChoice` rejects `"multicolored"` on a
color-choice prompt (`allowColorless = false`). -/
theorem answerResolutionChoice_color_name_multicolored_error (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.answerResolutionChoice p (.name "multicolored") = .error "Choose a color" := by
  rw [answerResolutionChoice_color_reduce g p restriction? prompt addSpec _ hpending]
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  let res := g1.resolvingAbility <|> g1.resolvingSpell <|> (g1.currentResolvingContext?.bind Prod.fst)
  exact withFreshTaskScopeM_error g _ _
    (answerChooseOption_color_name_multicolored_error g1 p res restriction? prompt addSpec hno)

/-- CR 105.1 / 105.4: `answerResolutionChoice` rejects `.decline` on a
color-choice prompt (`allowColorless = false`). -/
theorem answerResolutionChoice_color_decline_error (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.answerResolutionChoice p .decline = .error "Choose a color (mode 0-4 or color name)" := by
  rw [answerResolutionChoice_color_reduce g p restriction? prompt addSpec _ hpending]
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  let res := g1.resolvingAbility <|> g1.resolvingSpell <|> (g1.currentResolvingContext?.bind Prod.fst)
  exact withFreshTaskScopeM_error g _ _
    (answerChooseOption_color_decline_error g1 p res restriction? prompt addSpec hno)

/-- CR 105.1 / 105.4: Top-level `applyActionFor` accepts `Action.chooseMode c.wubrgIndex`
for each of the five colors on a color-choice prompt. -/
theorem applyActionFor_chooseMode_color_valid (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false) (c : Color)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    (g.applyActionFor p (.chooseMode c.wubrgIndex)).isOk = true := by
  unfold applyActionFor
  rw [hpending]
  exact answerResolutionChoice_color_mode_valid g p restriction? prompt addSpec hno c hpending

/-- CR 105.1 / 105.4: Top-level `applyActionFor` rejects `Action.chooseMode idx`
for any `idx ≥ 5` on a color-choice prompt (`allowColorless = false`). -/
theorem applyActionFor_chooseMode_color_ge_five_error (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    {idx : Nat} (hge : 5 ≤ idx)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.applyActionFor p (.chooseMode idx) =
      .error "Choose white, blue, black, red, or green (0-4)" := by
  unfold applyActionFor
  rw [hpending]
  exact answerResolutionChoice_color_mode_ge_five_error g p restriction? prompt addSpec hno hge hpending

/-- CR 105.1 / 105.4: Top-level `applyActionFor` accepts `Action.chooseName c.englishName`
for each of the five colors on a color-choice prompt. -/
theorem applyActionFor_chooseName_color_valid (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false) (c : Color)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    (g.applyActionFor p (.chooseName c.englishName)).isOk = true := by
  unfold applyActionFor
  rw [hpending]
  exact answerResolutionChoice_color_name_valid g p restriction? prompt addSpec hno c hpending

/-- CR 105.1 / 105.4: Top-level `applyActionFor` rejects `Action.chooseName "colorless"`
on a color-choice prompt (`allowColorless = false`). -/
theorem applyActionFor_chooseName_color_colorless_error (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.applyActionFor p (.chooseName "colorless") = .error "Choose a color" := by
  unfold applyActionFor
  rw [hpending]
  exact answerResolutionChoice_color_name_colorless_error g p restriction? prompt addSpec hno hpending

/-- CR 105.1 / 105.4: Top-level `applyActionFor` rejects `Action.chooseName "multicolored"`
on a color-choice prompt (`allowColorless = false`). -/
theorem applyActionFor_chooseName_color_multicolored_error (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.applyActionFor p (.chooseName "multicolored") = .error "Choose a color" := by
  unfold applyActionFor
  rw [hpending]
  exact answerResolutionChoice_color_name_multicolored_error g p restriction? prompt addSpec hno hpending

/-- CR 105.1 / 105.4: Top-level `applyActionFor` rejects `Action.decline` on a
color-choice prompt (`allowColorless = false`). -/
theorem applyActionFor_decline_color_error (g : Game) (p : PlayerId)
    (restriction? : Option ManaSpendRestriction) (prompt : String)
    (addSpec : ManaAddChoiceSpec) (hno : addSpec.allowColorless = false)
    (hpending : g.pending = .resolutionChoice p (.chooseOption (.color 0 restriction? prompt addSpec))) :
    g.applyActionFor p .decline = .error "Choose a color (mode 0-4 or color name)" := by
  unfold applyActionFor
  rw [hpending]
  exact answerResolutionChoice_color_decline_error g p restriction? prompt addSpec hno hpending

/-- CR 105.1 / 614.1c / 616.1e: Applying an `.asEntersChooseColor` replacement
records the chosen `Color` on `cur.status.chosenColor`. -/
theorem applyEtbCandidateChoice_asEntersChooseColor (st : EtbLoopState)
    (oid : ObjectId) (col : Color) :
    (applyEtbCandidateChoice st (.asEntersChooseColor oid col)).1.cur.status.chosenColor =
      some col := rfl

/-- CR 105.1 / 105.5 / 614.1c / 616.1e: Applying an `.asEntersChooseTwoColors`
replacement records the pair `ColorSet.ofList [c1, c2]` on `cur.status.chosenColors`. -/
theorem applyEtbCandidateChoice_asEntersChooseTwoColors (st : EtbLoopState)
    (oid : ObjectId) (c1 c2 : Color) :
    (applyEtbCandidateChoice st (.asEntersChooseTwoColors oid c1 c2)).1.cur.status.chosenColors =
      ColorSet.ofList [c1, c2] := rfl

/-! #### Concrete End-to-End Runtime Witnesses -/

/-- Minimal two-player `Game` paused on a CR 105.4 color-choice prompt for
player 0 (`Alice`), used for the concrete `Game.applyAction` witness below. -/
def concreteTwoPlayerColorGame : Game :=
  { players := #[{ id := ⟨0⟩, name := "Alice" }, { id := ⟨1⟩, name := "Bob" }]
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .precombatMain
    pending := .resolutionChoice ⟨0⟩ (.chooseOption (.color 0 none "choose a color" {})) }

private theorem concreteTwoPlayerColorGame_applyAction_eq (a : Action)
    (hnonSpecial : a ≠ .concede ∧ (∀ ids, a ≠ .supplyOrder ids) ∧ (∀ i, a ≠ .supplyIndex i)) :
    concreteTwoPlayerColorGame.applyAction ⟨0⟩ a =
      concreteTwoPlayerColorGame.applyActionFor ⟨0⟩ a := by
  cases a with
  | concede => exact absurd rfl hnonSpecial.1
  | supplyOrder ids => exact absurd rfl (hnonSpecial.2.1 ids)
  | supplyIndex i => exact absurd rfl (hnonSpecial.2.2 i)
  | _ =>
    unfold applyAction
    have hover : concreteTwoPlayerColorGame.over = false := rfl
    have hraw : concreteTwoPlayerColorGame.rawActor = some ⟨0⟩ := rfl
    have hdec : concreteTwoPlayerColorGame.decidesFor ⟨0⟩ ⟨0⟩ = true := by
      unfold decidesFor controllingPlayerOf?
      rfl
    simp [hover, hraw, hdec]

private theorem concreteTwoPlayerColorGame_applyAction_chooseMode (idx : Nat) :
    concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseMode idx) =
      concreteTwoPlayerColorGame.applyActionFor ⟨0⟩ (.chooseMode idx) :=
  concreteTwoPlayerColorGame_applyAction_eq (.chooseMode idx)
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩

private theorem concreteTwoPlayerColorGame_applyAction_chooseName (s : String) :
    concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseName s) =
      concreteTwoPlayerColorGame.applyActionFor ⟨0⟩ (.chooseName s) :=
  concreteTwoPlayerColorGame_applyAction_eq (.chooseName s)
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩

private theorem concreteTwoPlayerColorGame_applyAction_decline :
    concreteTwoPlayerColorGame.applyAction ⟨0⟩ .decline =
      concreteTwoPlayerColorGame.applyActionFor ⟨0⟩ .decline :=
  concreteTwoPlayerColorGame_applyAction_eq .decline
    ⟨(fun h => by cases h), ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩

/-- Concrete runtime `Game.applyAction` witness: choosing each of the five colors
by mode index `0`..`4` or English name succeeds, while mode index `5`,
`"colorless"`, `"multicolored"`, and `.decline` are rejected. -/
theorem concrete_applyAction_five_colors_witness :
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseMode 0)).isOk = true ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseMode 1)).isOk = true ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseMode 2)).isOk = true ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseMode 3)).isOk = true ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseMode 4)).isOk = true ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseMode 5)).isOk = false ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseName "white")).isOk = true ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseName "blue")).isOk = true ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseName "black")).isOk = true ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseName "red")).isOk = true ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseName "green")).isOk = true ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseName "colorless")).isOk = false ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ (.chooseName "multicolored")).isOk = false ∧
    (concreteTwoPlayerColorGame.applyAction ⟨0⟩ .decline).isOk = false := by
  have h0 : concreteTwoPlayerColorGame.pending =
      .resolutionChoice ⟨0⟩ (.chooseOption (.color 0 none "choose a color" {})) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [concreteTwoPlayerColorGame_applyAction_chooseMode]
    exact applyActionFor_chooseMode_color_valid _ _ _ _ _ rfl .white h0
  · rw [concreteTwoPlayerColorGame_applyAction_chooseMode]
    exact applyActionFor_chooseMode_color_valid _ _ _ _ _ rfl .blue h0
  · rw [concreteTwoPlayerColorGame_applyAction_chooseMode]
    exact applyActionFor_chooseMode_color_valid _ _ _ _ _ rfl .black h0
  · rw [concreteTwoPlayerColorGame_applyAction_chooseMode]
    exact applyActionFor_chooseMode_color_valid _ _ _ _ _ rfl .red h0
  · rw [concreteTwoPlayerColorGame_applyAction_chooseMode]
    exact applyActionFor_chooseMode_color_valid _ _ _ _ _ rfl .green h0
  · rw [concreteTwoPlayerColorGame_applyAction_chooseMode]
    rw [applyActionFor_chooseMode_color_ge_five_error _ _ _ _ _ rfl (Nat.le_refl 5) h0]; rfl
  · rw [concreteTwoPlayerColorGame_applyAction_chooseName]
    exact applyActionFor_chooseName_color_valid _ _ _ _ _ rfl .white h0
  · rw [concreteTwoPlayerColorGame_applyAction_chooseName]
    exact applyActionFor_chooseName_color_valid _ _ _ _ _ rfl .blue h0
  · rw [concreteTwoPlayerColorGame_applyAction_chooseName]
    exact applyActionFor_chooseName_color_valid _ _ _ _ _ rfl .black h0
  · rw [concreteTwoPlayerColorGame_applyAction_chooseName]
    exact applyActionFor_chooseName_color_valid _ _ _ _ _ rfl .red h0
  · rw [concreteTwoPlayerColorGame_applyAction_chooseName]
    exact applyActionFor_chooseName_color_valid _ _ _ _ _ rfl .green h0
  · rw [concreteTwoPlayerColorGame_applyAction_chooseName]
    rw [applyActionFor_chooseName_color_colorless_error _ _ _ _ _ rfl h0]; rfl
  · rw [concreteTwoPlayerColorGame_applyAction_chooseName]
    rw [applyActionFor_chooseName_color_multicolored_error _ _ _ _ _ rfl h0]; rfl
  · rw [concreteTwoPlayerColorGame_applyAction_decline]
    rw [applyActionFor_decline_color_error _ _ _ _ _ rfl h0]; rfl

/-- Helper building the `ReplacementSpec` for choosing one color as `curId` enters. -/
def mkAsEntersColorSpec (curId : ObjectId) (ctrl : PlayerId) (col : Color) : ReplacementSpec :=
  { id := { kind := .asEntersChooseColor col, object := some curId, player := some ctrl }
    source := some curId
    controller := some ctrl
    affectedPlayer := ctrl
    kind := .asEntersChooseColor curId col }

/-- Helper building the `ReplacementSpec` for choosing two colors as `curId` enters. -/
def mkAsEntersTwoColorSpec (curId : ObjectId) (ctrl : PlayerId) (c1 c2 : Color) : ReplacementSpec :=
  { id := { kind := .asEntersChooseTwoColors c1 c2, object := some curId, player := some ctrl }
    source := some curId
    controller := some ctrl
    affectedPlayer := ctrl
    kind := .asEntersChooseTwoColors curId c1 c2 }

private theorem array_push_eq_append {α : Type} (xs : Array α) (x : α) :
    xs.push x = xs ++ #[x] := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    by_cases hlt : i < xs.size
    · simp [Array.getElem_push_lt hlt]
    · have heq : i = xs.size := by simp at hi1; omega
      subst heq
      simp

private theorem array_toArray_append {α : Type} (xs ys : List α) :
    xs.toArray ++ ys.toArray = (xs ++ ys).toArray := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    by_cases hlt : i < xs.length
    · simp [List.getElem_append_left hlt]
    · have hle : xs.length ≤ i := Nat.le_of_not_lt hlt
      simp [List.getElem_append_right hle]

private theorem forIn_range_zero_id {β : Type} (init : β)
    (f : Nat → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) [0:0] init f = pure init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp

private theorem forIn_array_toArray_id {α β : Type} (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) xs.toArray init f = ForIn.forIn (m := Id) xs init f := by
  rw [← Array.forIn_toList]

private theorem forIn_list_nil_id {α β : Type} (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) ([] : List α) init f = pure init := rfl

private theorem forIn_list_cons_id {α β : Type} (x : α) (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) (x :: xs) init f =
      match (f x init).run with
      | .done b => pure b
      | .yield b => ForIn.forIn (m := Id) xs b f := by
  change forIn (x :: xs) init f = _
  rw [List.forIn_cons]
  rfl

/-- CR 105.1 / 105.4 / 614.1c / 616.1e: For any non-battle entering permanent with
`"As this permanent enters, choose a color"` (no Devour/Riot/Unleash, face up,
not yet chosen), `collectEtbSelfInteractive` emits exactly the five colors in
canonical WUBRG order (`white`, `blue`, `black`, `red`, `green`). -/
theorem collectEtbSelfInteractive_asEntersChoose_color
    (g board : Game) (cur curBf : GameObject) (ctrl : PlayerId)
    (curOrder : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (specs : Array ReplacementSpec)
    (hface : cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hunchosen : cur.status.chosenColor = none) :
    collectEtbSelfInteractive g board cur curBf ctrl #[.asEntersChoose .color] #[] curOrder
      preBfOk originStackId? coEnteringIds specs =
      specs ++ (Color.all.map (mkAsEntersColorSpec cur.id ctrl)).toArray := by
  unfold collectEtbSelfInteractive
  simp only [hface, hnotBattle, hdev1, hdev2, hdev3, hriot, hunleash, hunchosen,
    Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte,
    Array.map_empty, Array.append_empty, Array.any_empty, Option.isNone_none,
    forIn_array_toArray_id, forIn_list_cons_id, forIn_list_nil_id, forIn_range_zero_id,
    pure_bind, Id.run_pure,
    Color.all, List.map_cons, List.map_nil]
  simp only [array_push_eq_append, Array.append_assoc, array_toArray_append,
    List.cons_append, List.nil_append, mkAsEntersColorSpec]

/-- CR 105.1 / 105.4 / 614.1c / 616.1e: For any excluded color `excluded`,
`"As this permanent enters, choose a color other than [excluded]"` emits the
exact four remaining colors from `Color.all.filter (· != excluded)`. -/
theorem collectEtbSelfInteractive_asEntersChoose_colorExcept
    (g board : Game) (cur curBf : GameObject) (ctrl : PlayerId)
    (curOrder : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (specs : Array ReplacementSpec) (excluded : Color)
    (hface : cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hunchosen : cur.status.chosenColor = none) :
    collectEtbSelfInteractive g board cur curBf ctrl #[.asEntersChoose (.colorExcept excluded)] #[] curOrder
      preBfOk originStackId? coEnteringIds specs =
      specs ++ ((Color.all.filter (· != excluded)).map (mkAsEntersColorSpec cur.id ctrl)).toArray := by
  have hfilt : Color.all.filter (· != excluded) =
      match excluded with
      | .white => [.blue, .black, .red, .green]
      | .blue  => [.white, .black, .red, .green]
      | .black => [.white, .blue, .red, .green]
      | .red   => [.white, .blue, .black, .green]
      | .green => [.white, .blue, .black, .red] := by
    cases excluded <;> decide
  unfold collectEtbSelfInteractive
  cases excluded <;>
    (simp only [hface, hnotBattle, hdev1, hdev2, hdev3, hriot, hunleash, hunchosen, hfilt,
      Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte,
      Array.map_empty, Array.append_empty, Array.any_empty, Option.isNone_none,
      forIn_array_toArray_id, forIn_list_cons_id, forIn_list_nil_id, forIn_range_zero_id,
      pure_bind, Id.run_pure, List.map_cons, List.map_nil];
     simp only [array_push_eq_append, Array.append_assoc, array_toArray_append,
       List.cons_append, List.nil_append, mkAsEntersColorSpec])

/-- CR 105.1 / 105.5 / 614.1c / 616.1e: For any non-battle entering permanent with
`"As this permanent enters, choose two colors"`, `collectEtbSelfInteractive`
emits the exact ten unordered pairs of the five colors, matching
`ColorSet.colorPairs`. -/
theorem collectEtbSelfInteractive_asEntersChoose_twoColors
    (g board : Game) (cur curBf : GameObject) (ctrl : PlayerId)
    (curOrder : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (specs : Array ReplacementSpec)
    (hface : cur.status.faceDown = false)
    (hnotBattle : board.isBattle curBf = false)
    (hdev1 : board.devourValues curBf = #[])
    (hdev2 : board.devourLandValues curBf = #[])
    (hdev3 : board.devourFoodValues curBf = #[])
    (hriot : board.riotCount curBf = 0)
    (hunleash : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isUnleash).unleashCount curBf = 0)
    (hunchosen : cur.status.chosenColors.isColorless = true) :
    let out := collectEtbSelfInteractive g board cur curBf ctrl #[.asEntersChoose .twoColors] #[] curOrder
      preBfOk originStackId? coEnteringIds specs
    out = specs ++ #[
      mkAsEntersTwoColorSpec cur.id ctrl .white .blue,
      mkAsEntersTwoColorSpec cur.id ctrl .white .black,
      mkAsEntersTwoColorSpec cur.id ctrl .white .red,
      mkAsEntersTwoColorSpec cur.id ctrl .white .green,
      mkAsEntersTwoColorSpec cur.id ctrl .blue .black,
      mkAsEntersTwoColorSpec cur.id ctrl .blue .red,
      mkAsEntersTwoColorSpec cur.id ctrl .blue .green,
      mkAsEntersTwoColorSpec cur.id ctrl .black .red,
      mkAsEntersTwoColorSpec cur.id ctrl .black .green,
      mkAsEntersTwoColorSpec cur.id ctrl .red .green
    ] ∧
    (out.extract specs.size out.size).toList.filterMap (fun sp =>
      match sp.id.kind with
      | .asEntersChooseTwoColors c1 c2 => some (ColorSet.ofList [c1, c2])
      | _ => none) = ColorSet.colorPairs := by
  have hout :
      collectEtbSelfInteractive g board cur curBf ctrl #[.asEntersChoose .twoColors] #[] curOrder
        preBfOk originStackId? coEnteringIds specs =
      specs ++ #[
        mkAsEntersTwoColorSpec cur.id ctrl .white .blue,
        mkAsEntersTwoColorSpec cur.id ctrl .white .black,
        mkAsEntersTwoColorSpec cur.id ctrl .white .red,
        mkAsEntersTwoColorSpec cur.id ctrl .white .green,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .black,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .red,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .green,
        mkAsEntersTwoColorSpec cur.id ctrl .black .red,
        mkAsEntersTwoColorSpec cur.id ctrl .black .green,
        mkAsEntersTwoColorSpec cur.id ctrl .red .green
      ] := by
    unfold collectEtbSelfInteractive
    simp only [hface, hnotBattle, hdev1, hdev2, hdev3, hriot, hunleash, hunchosen,
      Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte,
      Array.map_empty, Array.append_empty, Array.any_empty,
      forIn_array_toArray_id, forIn_list_cons_id, forIn_list_nil_id, forIn_range_zero_id,
      pure_bind, Id.run_pure]
    simp only [array_push_eq_append, Array.append_assoc, array_toArray_append,
      List.cons_append, List.nil_append, mkAsEntersTwoColorSpec]
  refine ⟨hout, ?_⟩
  rw [hout]
  have hex :
      (specs ++ #[
        mkAsEntersTwoColorSpec cur.id ctrl .white .blue,
        mkAsEntersTwoColorSpec cur.id ctrl .white .black,
        mkAsEntersTwoColorSpec cur.id ctrl .white .red,
        mkAsEntersTwoColorSpec cur.id ctrl .white .green,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .black,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .red,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .green,
        mkAsEntersTwoColorSpec cur.id ctrl .black .red,
        mkAsEntersTwoColorSpec cur.id ctrl .black .green,
        mkAsEntersTwoColorSpec cur.id ctrl .red .green
      ]).extract specs.size (specs ++ #[
        mkAsEntersTwoColorSpec cur.id ctrl .white .blue,
        mkAsEntersTwoColorSpec cur.id ctrl .white .black,
        mkAsEntersTwoColorSpec cur.id ctrl .white .red,
        mkAsEntersTwoColorSpec cur.id ctrl .white .green,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .black,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .red,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .green,
        mkAsEntersTwoColorSpec cur.id ctrl .black .red,
        mkAsEntersTwoColorSpec cur.id ctrl .black .green,
        mkAsEntersTwoColorSpec cur.id ctrl .red .green
      ]).size = #[
        mkAsEntersTwoColorSpec cur.id ctrl .white .blue,
        mkAsEntersTwoColorSpec cur.id ctrl .white .black,
        mkAsEntersTwoColorSpec cur.id ctrl .white .red,
        mkAsEntersTwoColorSpec cur.id ctrl .white .green,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .black,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .red,
        mkAsEntersTwoColorSpec cur.id ctrl .blue .green,
        mkAsEntersTwoColorSpec cur.id ctrl .black .red,
        mkAsEntersTwoColorSpec cur.id ctrl .black .green,
        mkAsEntersTwoColorSpec cur.id ctrl .red .green
      ] := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp
  rw [hex]
  rfl

end Game

end Mtg.Engine
