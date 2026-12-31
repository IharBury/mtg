import Mtg.Engine.Card.Parser.FrameSplit
import Mtg.Engine.Card.ParseOracle
import Mtg.Engine.Deck
import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.ManaCost
import Mtg.Engine.Proofs.Deck

/-!
# CR 204 Color Indicator & CR 202.2 Object Color Proofs (`Mtg.Engine.Proofs.RulesColorIndicator`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 204
(Color Indicator: CR 204.1–204.2)**, **CR 107.13 (Color indicator symbol)**,
and **CR 202.2 (Object colors: CR 202.2a–f)**, together with their interactions
with **CR 105.2–105.3**, **CR 305.7**, **CR 406.3a**, **CR 604.3 / 613.1c,e,f /
613.3**, **CR 612.1**, **CR 702.102 / 709.4–709.5**, **CR 702.114a**,
**CR 707.2 / 707.9b,d**, **CR 708.2a**, **CR 719.3b**, and **CR 903.4**:

1. **CR 204.1 / CR 107.13 — Color Indicator Parsing, Non-Empty Enforcement &
   Canonical Oracle Round-Trip (`Parser.parseColorIndicator`, `renderColors`)**:
   - `parseColorIndicator_nonprefix_none`, `parseColorIndicator_empty_none`,
     `parseColorIndicator_whitespace_none`, `parseColorIndicator_colorless_none`,
     `parseColorIndicator_invalid_none`, `parseColorIndicator_singleton`,
     `parseColorIndicator_letter`, `parseColorIndicator_some_nonempty`,
     `parseColorIndicator_renderColors_roundtrip`,
     `parseColorIndicator_renderColors_empty_none`.
2. **CR 202.2 / CR 202.2a–e / CR 204.2 / CR 709.4–709.5 / CR 719.3b — Mana Cost
   & Color Indicator Union Semantics (`ManaSymbol.colorContribution`,
   `ManaCost.colors`, `CardDef.colors`, `CardDef.roomActiveCardDef`,
   `CardDef.prototypedCardDef`, `Game.fusedCardDef?`)**:
   - `ManaSymbol.colorContribution_colored_eq`,
     `ManaSymbol.colorContribution_hybrid`,
     `ManaSymbol.colorContribution_colorlessHybrid`,
     `ManaSymbol.colorContribution_twobrid`,
     `ManaSymbol.colorContribution_phyrexian`,
     `ManaSymbol.colorContribution_noncolored_empty`,
     `ManaCost.colors_empty`, `ManaCost.colors_zero`,
     `CardDef.colors_of_no_overrides_single`,
     `CardDef.colors_of_colorIndicator_union`,
     `CardDef.colors_of_colorIndicator_none`,
     `CardDef.colors_noManaCost_colorIndicator`,
     `CardDef.colors_zeroManaCost_colorIndicator`,
     `CardDef.colors_contains_of_colorIndicator`,
     `CardDef.colors_contains_of_manaCost`,
     `CardDef.colors_contains_iff_union`,
     `CardDef.colors_split_union`,
     `CardDef.roomActiveCardDef_bothUnlocked_colors`,
     `CardDef.roomActiveCardDef_bothLocked_colors`,
     `CardDef.prototypedCardDef_colors`,
     `Game.fusedCardDef?_colorIndicator`,
     `Game.fusedCardDef?_colors`.
3. **CR 707.2 / CR 707.9b / CR 707.9d — Layer-1a Copy Modifications &
   Color-Indicator Non-Copying (`StaticAbility.isColorDefiningCDA`,
   `Game.applyCopyModification`)**:
   - `StaticAbility.isColorDefiningCDA_iff`,
     `Game.applyCopyModification_setColors_fields`,
     `Game.applyCopyModification_setColors_strips_devoid`,
     `Game.applyCopyModification_setColors_strips_colorCda`,
     `Game.applyCopyModification_setColors_colors`,
     `Game.applyCopyModification_addColors_empty`,
     `Game.applyCopyModification_addColors_nonDevoid_noCopy`,
     `Game.applyCopyModification_addColors_after_setColors`.
4. **CR 105.2–105.3 / CR 202.2e–f / CR 204.2 / CR 305.7 / CR 406.3a /
   CR 604.3 / CR 612.1 / CR 613.1c,e,f / CR 613.3 / CR 708.2a — Layer-5
   Runtime Evaluation (`Game.baseColorsL5`, `Game.colors`, `Game.snapshot`,
   `ColorSetMod.apply`)**:
   - `Game.baseColorsL5_faceUp_colorIndicator_allZones`,
     `Game.baseColorsL5_faceUp_colorIndicator_contains`,
     `Game.baseColorsL5_faceDownMasked_empty`,
     `Game.baseColorsL5_faceDownExiled_empty`,
     `Game.baseColorsL5_bloodMoon_preserves_colorIndicator`,
     `Game.baseColorsL5_colorCda_overrides_colorIndicator`,
     `Game.baseColorsL5_setColors_copy`,
     `Game.colors_colorIndicator_allZones_noL5`,
     `Game.colors_colorIndicator_invariant_under_layer3_textChange`,
     `Game.colors_colorIndicator_invariant_under_layer6_abilityRemoval`,
     `Game.colors_setColors_copy_noL5`,
     `ColorSetMod.apply_set_replaces_colorIndicator`,
     `ColorSetMod.apply_add_unions_colorIndicator`,
     `ColorSetMod.apply_remove_diffs_colorIndicator`,
     `Game.snapshot_colors_eq_colors`,
     `Game.colors_lkiEventObjectAsGameObject_snapshot_eq`.
5. **CR 903.4 / CR 204.2 — Commander Color Identity Integration
   (`CardDef.faceColorIdentity`, `CardDef.colorIdentity`,
   `faceFullColorIdentity`, `cardFullColorIdentity`)**:
   - `CardDef.faceColorIdentity_contains_colorIndicator`,
     `CardDef.faceColorIdentity_contains_manaCost`,
     `CardDef.colorIdentity_contains_front_colorIndicator`,
     `CardDef.colorIdentity_contains_back_colorIndicator`,
     `faceFullColorIdentity_contains_colorIndicator`,
     `cardFullColorIdentity_contains_front_colorIndicator`,
     `cardFullColorIdentity_contains_back_colorIndicator`.
-/

namespace Mtg.Engine

/-! ### Private `ColorSet`, `String`, & `Array` Helpers -/

private theorem colorSet_union_empty_left (s : ColorSet) : ColorSet.empty.union s = s := by
  cases s with | mk w u b r g => cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl

private theorem colorSet_union_empty_right (s : ColorSet) : s.union ColorSet.empty = s := by
  cases s with | mk w u b r g => cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl

private theorem colorSet_insert_isColorless_false (s : ColorSet) (c : Color) :
    (s.insert c).isColorless = false := by
  cases s with
  | mk w u b r g =>
    cases c <;> cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl

private theorem colorSet_foldl_insert_isColorless_false (xs : List Color) (s : ColorSet)
    (hs : s.isColorless = false) :
    (xs.foldl ColorSet.insert s).isColorless = false := by
  induction xs generalizing s with
  | nil => exact hs
  | cons c rest ih =>
    simp only [List.foldl_cons]
    exact ih (s.insert c) (colorSet_insert_isColorless_false s c)

private theorem colorSet_foldl_union_contains_of_init {α : Type} (f : α → ColorSet)
    (xs : List α) (init : ColorSet) (col : Color) (h : init.contains col = true) :
    (xs.foldl (fun acc x => acc.union (f x)) init).contains col = true := by
  induction xs generalizing init with
  | nil => exact h
  | cons x rest ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ColorSet.union_contains, h, Bool.true_or]

private theorem colorSet_foldl_insert_contains_of_init {α : Type} (f : α → Option Color)
    (xs : List α) (init : ColorSet) (col : Color) (h : init.contains col = true) :
    (xs.foldl (fun acc x => match f x with | some c => acc.insert c | none => acc) init).contains col = true := by
  induction xs generalizing init with
  | nil => exact h
  | cons x rest ih =>
    simp only [List.foldl_cons]
    apply ih
    cases hf : f x with
    | none => exact h
    | some c =>
      cases init with
      | mk w u b r g =>
        cases c <;> cases col <;> cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
          simp_all [ColorSet.insert, ColorSet.contains]

private theorem colorSet_eq_empty_of_isColorless (cs : ColorSet) (h : cs.isColorless = true) :
    cs = ColorSet.empty := by
  cases cs with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
      simp [ColorSet.isColorless, ColorSet.count] at h ⊢
    rfl

private theorem splitFaces_of_subFaces_empty (c : CardDef) (h : c.subFaces = #[]) :
    c.splitFaces = #[] := by
  unfold CardDef.splitFaces
  rw [h]
  rfl

private theorem list_getLast?_append_of_ne_nil {α : Type} (xs ys : List α) (h : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hne : rest ++ ys ≠ [] := List.append_ne_nil_of_right_ne_nil _ h
    simp only [List.cons_append, List.getLast?_cons_of_ne_nil hne]
    exact ih

private theorem splitFaces_eq_empty_of_splitFace_none (c : CardDef) (h : c.splitFace = none) :
    c.splitFaces = #[] := by
  unfold CardDef.splitFace at h
  unfold CardDef.splitFaces
  by_cases hemp : c.subFaces.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    apply Array.ext'
    rw [Array.toList_filter]
    simp only [List.filter_eq_nil_iff]
    intro sf hmem
    have hmemArr : sf ∈ c.subFaces := Array.mem_toList_iff.mp hmem
    exact Array.find?_eq_none.mp h sf hmemArr

private theorem colorSet_union_contains_left (a b : ColorSet) (col : Color)
    (h : a.contains col = true) : (a.union b).contains col = true := by
  rw [ColorSet.union_contains, h, Bool.true_or]

private theorem colorSet_union_contains_right (a b : ColorSet) (col : Color)
    (h : b.contains col = true) : (a.union b).contains col = true := by
  rw [ColorSet.union_contains, h, Bool.or_true]

private theorem list_split_unique_ws (p : Char → Bool) (a1 b1 a2 b2 : List Char)
    (heq : a1 ++ b1 = a2 ++ b2)
    (ha1 : ∀ c ∈ a1, p c = true) (hb1 : b1.head?.any p = false)
    (ha2 : ∀ c ∈ a2, p c = true) (hb2 : b2.head?.any p = false) :
    a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil => exact ⟨rfl, heq⟩
    | cons c rest =>
      simp only [List.nil_append, List.cons_append] at heq
      rw [heq] at hb1
      have hc := ha2 c List.mem_cons_self
      simp [hc] at hb1
  | cons c1 r1 ih =>
    cases a2 with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      rw [← heq] at hb2
      have hc := ha1 c1 List.mem_cons_self
      simp [hc] at hb2
    | cons c2 r2 =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have ⟨hr, hb⟩ := ih r2 htail
        (fun x hx => ha1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => ha2 x (List.mem_cons_of_mem _ hx))
      exact ⟨congrArg (c1 :: ·) hr, hb⟩

private theorem list_split_unique_ws_end (p : Char → Bool) (a1 b1 a2 b2 : List Char)
    (heq : a1 ++ b1 = a2 ++ b2)
    (ha1 : a1.getLast?.any p = false) (hb1 : ∀ c ∈ b1, p c = true)
    (ha2 : a2.getLast?.any p = false) (hb2 : ∀ c ∈ b2, p c = true) :
    a1 = a2 ∧ b1 = b2 := by
  have hrev : b1.reverse ++ a1.reverse = b2.reverse ++ a2.reverse := by
    rw [← List.reverse_append, ← List.reverse_append, heq]
  have hhead1 : a1.reverse.head?.any p = false := by
    rw [List.head?_reverse]; exact ha1
  have hhead2 : a2.reverse.head?.any p = false := by
    rw [List.head?_reverse]; exact ha2
  have ⟨hrb, hra⟩ := list_split_unique_ws p b1.reverse a1.reverse b2.reverse a2.reverse hrev
    (fun c hc => hb1 c (List.mem_reverse.mp hc)) hhead1
    (fun c hc => hb2 c (List.mem_reverse.mp hc)) hhead2
  exact ⟨List.reverse_inj.mp hra, List.reverse_inj.mp hrb⟩

private theorem dropWhile_copy_eq (s lws rest : String)
    (heq : s = lws ++ rest)
    (hlws : ∀ c ∈ lws.toList, c.isWhitespace = true)
    (hhead : rest.toList.head?.any Char.isWhitespace = false) :
    (s.dropWhile Char.isWhitespace).copy = rest := by
  have hsplit := String.takeWhile_append_dropWhile (s := s) (pat := Char.isWhitespace)
  have hall : (s.takeWhile Char.isWhitespace).all Char.isWhitespace = true :=
    String.all_takeWhile (s := s) (pat := Char.isWhitespace)
  have htw : ∀ c ∈ (s.takeWhile Char.isWhitespace).copy.toList, c.isWhitespace = true := by
    rw [String.Slice.all_bool_eq, List.all_eq_true] at hall
    exact hall
  have hdwStart : (s.dropWhile Char.isWhitespace).startsWith Char.isWhitespace = false :=
    String.startsWith_dropWhile (s := s) (pat := Char.isWhitespace)
  have hdwHead : (s.dropWhile Char.isWhitespace).copy.toList.head?.any Char.isWhitespace = false := by
    rwa [String.Slice.startsWith_bool_eq_head?] at hdwStart
  have hlistEq :
      (s.takeWhile Char.isWhitespace).copy.toList ++ (s.dropWhile Char.isWhitespace).copy.toList =
        lws.toList ++ rest.toList := by
    rw [← String.toList_append, ← String.toList_append, hsplit, heq]
  have ⟨_, hdw⟩ := list_split_unique_ws Char.isWhitespace _ _ _ _ hlistEq htw hdwHead hlws hhead
  exact String.toList_inj.mp hdw

private theorem dropEndWhile_copy_eq (sl : String.Slice) (t rws : String)
    (heq : sl.copy = t ++ rws)
    (hrws : ∀ c ∈ rws.toList, c.isWhitespace = true)
    (hlast : t.toList.getLast?.any Char.isWhitespace = false) :
    (sl.dropEndWhile Char.isWhitespace).copy = t := by
  have hsplit := String.Slice.dropEndWhile_append_takeEndWhile (s := sl) (pat := Char.isWhitespace)
  have hall : (sl.takeEndWhile Char.isWhitespace).revAll Char.isWhitespace = true :=
    String.Slice.revAll_takeEndWhile (s := sl) (pat := Char.isWhitespace)
  have htew : ∀ c ∈ (sl.takeEndWhile Char.isWhitespace).copy.toList, c.isWhitespace = true := by
    rw [String.Slice.revAll_bool_eq, List.all_eq_true] at hall
    exact hall
  have hdewEnd : (sl.dropEndWhile Char.isWhitespace).endsWith Char.isWhitespace = false :=
    String.Slice.endsWith_dropEndWhile (s := sl) (pat := Char.isWhitespace)
  have hdewLast :
      (sl.dropEndWhile Char.isWhitespace).copy.toList.getLast?.any Char.isWhitespace = false := by
    rwa [String.Slice.endsWith_bool_eq_getLast?] at hdewEnd
  have hlistEq :
      (sl.dropEndWhile Char.isWhitespace).copy.toList ++ (sl.takeEndWhile Char.isWhitespace).copy.toList =
        t.toList ++ rws.toList := by
    rw [← String.toList_append, ← String.toList_append, hsplit, heq]
  have ⟨hdew, _⟩ := list_split_unique_ws_end Char.isWhitespace _ _ _ _ hlistEq hdewLast htew hlast hrws
  exact String.toList_inj.mp hdew

private theorem trimAscii_copy_eq (s lws t rws : String)
    (heq : s = lws ++ t ++ rws)
    (hlws : ∀ c ∈ lws.toList, c.isWhitespace = true)
    (hrws : ∀ c ∈ rws.toList, c.isWhitespace = true)
    (htHead : t.toList.head?.any Char.isWhitespace = false)
    (htLast : t.toList.getLast?.any Char.isWhitespace = false) :
    s.trimAscii.copy = t := by
  change (s.toSlice.trimAsciiStart.trimAsciiEnd).copy = t
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice]
  by_cases hte : t = ""
  · subst hte
    have hall : ∀ c ∈ (lws ++ "" ++ rws).toList, c.isWhitespace = true := by
      intro c hc
      rw [String.toList_append, String.toList_append] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases List.mem_append.mp h1 with h11 | h12
        · exact hlws c h11
        · cases h12
      · exact hrws c h2
    have hdw : (s.dropWhile Char.isWhitespace).copy = "" :=
      dropWhile_copy_eq s (lws ++ "" ++ rws) "" (by rw [heq]; simp) hall rfl
    exact dropEndWhile_copy_eq (s.dropWhile Char.isWhitespace) "" "" (by rw [hdw]; rfl)
      (fun _ h => by cases h) rfl
  · have hheadTR : (t ++ rws).toList.head?.any Char.isWhitespace = false := by
      cases hl : t.toList with
      | nil =>
        exfalso
        apply hte
        exact String.toList_inj.mp hl
      | cons c rest =>
        rw [hl] at htHead
        rw [String.toList_append, hl, List.cons_append]
        exact htHead
    have hdw : (s.dropWhile Char.isWhitespace).copy = t ++ rws :=
      dropWhile_copy_eq s lws (t ++ rws) (by rw [heq, String.append_assoc]) hlws hheadTR
    exact dropEndWhile_copy_eq (s.dropWhile Char.isWhitespace) t rws hdw hrws htLast

private theorem trimAscii_copy_eq_self (s : String)
    (hhead : s.toList.head?.any Char.isWhitespace = false)
    (hlast : s.toList.getLast?.any Char.isWhitespace = false) :
    s.trimAscii.copy = s :=
  trimAscii_copy_eq s "" s "" (by simp) (fun _ h => by cases h) (fun _ h => by cases h) hhead hlast

private theorem lowerAscii_eq (s t : String)
    (h : s.toList.map Char.toLower = t.toList) : OracleNorm.lowerAscii s = t :=
  String.toList_inj.mp (by
    unfold OracleNorm.lowerAscii
    rw [String.toList_map]
    exact h)

private theorem slice_dropWhile_copy_congr (sl1 sl2 : String.Slice) (h : sl1.copy = sl2.copy) :
    (sl1.dropWhile Char.isWhitespace).copy = (sl2.dropWhile Char.isWhitespace).copy := by
  have hs1 := String.Slice.takeWhile_append_dropWhile (s := sl1) (pat := Char.isWhitespace)
  have hs2 := String.Slice.takeWhile_append_dropWhile (s := sl2) (pat := Char.isWhitespace)
  have ha1 : ∀ c ∈ (sl1.takeWhile Char.isWhitespace).copy.toList, c.isWhitespace = true := by
    have hall := String.Slice.all_takeWhile (s := sl1) (pat := Char.isWhitespace)
    rw [String.Slice.all_bool_eq, List.all_eq_true] at hall
    exact hall
  have ha2 : ∀ c ∈ (sl2.takeWhile Char.isWhitespace).copy.toList, c.isWhitespace = true := by
    have hall := String.Slice.all_takeWhile (s := sl2) (pat := Char.isWhitespace)
    rw [String.Slice.all_bool_eq, List.all_eq_true] at hall
    exact hall
  have hb1 : (sl1.dropWhile Char.isWhitespace).copy.toList.head?.any Char.isWhitespace = false := by
    have hst := String.Slice.startsWith_dropWhile (s := sl1) (pat := Char.isWhitespace)
    rwa [String.Slice.startsWith_bool_eq_head?] at hst
  have hb2 : (sl2.dropWhile Char.isWhitespace).copy.toList.head?.any Char.isWhitespace = false := by
    have hst := String.Slice.startsWith_dropWhile (s := sl2) (pat := Char.isWhitespace)
    rwa [String.Slice.startsWith_bool_eq_head?] at hst
  have heq :
      (sl1.takeWhile Char.isWhitespace).copy.toList ++ (sl1.dropWhile Char.isWhitespace).copy.toList =
        (sl2.takeWhile Char.isWhitespace).copy.toList ++ (sl2.dropWhile Char.isWhitespace).copy.toList := by
    rw [← String.toList_append, ← String.toList_append, hs1, hs2, h]
  have ⟨_, hdw⟩ := list_split_unique_ws Char.isWhitespace _ _ _ _ heq ha1 hb1 ha2 hb2
  exact String.toList_inj.mp hdw

private theorem slice_dropEndWhile_copy_congr (sl1 sl2 : String.Slice) (h : sl1.copy = sl2.copy) :
    (sl1.dropEndWhile Char.isWhitespace).copy = (sl2.dropEndWhile Char.isWhitespace).copy := by
  have hs1 := String.Slice.dropEndWhile_append_takeEndWhile (s := sl1) (pat := Char.isWhitespace)
  have hs2 := String.Slice.dropEndWhile_append_takeEndWhile (s := sl2) (pat := Char.isWhitespace)
  have hb1 : ∀ c ∈ (sl1.takeEndWhile Char.isWhitespace).copy.toList, c.isWhitespace = true := by
    have hall := String.Slice.revAll_takeEndWhile (s := sl1) (pat := Char.isWhitespace)
    rw [String.Slice.revAll_bool_eq, List.all_eq_true] at hall
    exact hall
  have hb2 : ∀ c ∈ (sl2.takeEndWhile Char.isWhitespace).copy.toList, c.isWhitespace = true := by
    have hall := String.Slice.revAll_takeEndWhile (s := sl2) (pat := Char.isWhitespace)
    rw [String.Slice.revAll_bool_eq, List.all_eq_true] at hall
    exact hall
  have ha1 : (sl1.dropEndWhile Char.isWhitespace).copy.toList.getLast?.any Char.isWhitespace = false := by
    have hen := String.Slice.endsWith_dropEndWhile (s := sl1) (pat := Char.isWhitespace)
    rwa [String.Slice.endsWith_bool_eq_getLast?] at hen
  have ha2 : (sl2.dropEndWhile Char.isWhitespace).copy.toList.getLast?.any Char.isWhitespace = false := by
    have hen := String.Slice.endsWith_dropEndWhile (s := sl2) (pat := Char.isWhitespace)
    rwa [String.Slice.endsWith_bool_eq_getLast?] at hen
  have heq :
      (sl1.dropEndWhile Char.isWhitespace).copy.toList ++ (sl1.takeEndWhile Char.isWhitespace).copy.toList =
        (sl2.dropEndWhile Char.isWhitespace).copy.toList ++ (sl2.takeEndWhile Char.isWhitespace).copy.toList := by
    rw [← String.toList_append, ← String.toList_append, hs1, hs2, h]
  have ⟨hdew, _⟩ := list_split_unique_ws_end Char.isWhitespace _ _ _ _ heq ha1 hb1 ha2 hb2
  exact String.toList_inj.mp hdew

private theorem slice_trimAscii_copy_eq_of_copy (sl : String.Slice) (s : String) (h : sl.copy = s) :
    sl.trimAscii.copy = s.trimAscii.copy := by
  change (sl.trimAsciiStart.trimAsciiEnd).copy = (s.toSlice.trimAsciiStart.trimAsciiEnd).copy
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  apply slice_dropEndWhile_copy_congr
  exact slice_dropWhile_copy_congr sl s.toSlice (by simpa using h)

private theorem startsWith_append_left (p t : String) : (p ++ t).startsWith p = true :=
  String.startsWith_string_iff.mpr ⟨t.toList, (String.toList_append (s := p) (t := t)).symm⟩

private theorem drop_append_left_copy (p t : String) : ((p ++ t).drop p.length).copy = t := by
  apply String.toList_inj.mp
  rw [String.toList_copy_drop, String.toList_append, ← String.length_toList, List.drop_left]

private theorem drop_append_left_trimAscii_copy (p t : String) :
    ((p ++ t).drop p.length).trimAscii.copy = t.trimAscii.copy :=
  slice_trimAscii_copy_eq_of_copy _ t (drop_append_left_copy p t)

-- ASCII `String.splitOn s ","` equivalence to pure list splitting.

private theorem utf8ByteSize_ofList_ascii (cs : List Char) (h : ∀ c ∈ cs, c.utf8Size = 1) :
    (String.ofList cs).utf8ByteSize = cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hsplit : String.ofList (c :: rest) = String.singleton c ++ String.ofList rest := by
      apply String.toList_inj.mp
      simp [String.toList_append]
    rw [hsplit, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
        h c List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [Nat.add_comm]

private theorem utf8ByteSize_ascii (s : String) (h : ∀ c ∈ s.toList, c.utf8Size = 1) :
    s.utf8ByteSize = s.toList.length := by
  have := utf8ByteSize_ofList_ascii s.toList h
  simpa [String.ofList_toList] using this

private theorem rawPos_add_char_eq (off : Nat) (c : Char) (hc : c.utf8Size = 1) :
    (⟨off⟩ : String.Pos.Raw) + c = ⟨off + 1⟩ := by
  change (⟨off + c.utf8Size⟩ : String.Pos.Raw) = ⟨off + 1⟩
  rw [hc]

private theorem utf8GetAux_ascii (cs : List Char) (off k : Nat)
    (h : ∀ c ∈ cs, c.utf8Size = 1) (hk : k < cs.length) :
    String.Pos.Raw.utf8GetAux cs ⟨off⟩ ⟨off + k⟩ = cs[k] := by
  induction cs generalizing off k with
  | nil => simp at hk
  | cons c rest ih =>
    cases k with
    | zero =>
      simp [String.Pos.Raw.utf8GetAux]
    | succ k' =>
      have hc : c.utf8Size = 1 := h c List.mem_cons_self
      have hne : (⟨off⟩ : String.Pos.Raw) ≠ ⟨off + (k' + 1)⟩ := by
        intro heq; cases heq
      have hadd : (⟨off⟩ : String.Pos.Raw) + c = ⟨off + 1⟩ := rawPos_add_char_eq off c hc
      simp only [String.Pos.Raw.utf8GetAux, hne, ↓reduceIte, hadd, List.getElem_cons_succ]
      have heqIdx : off + (k' + 1) = (off + 1) + k' := by omega
      rw [heqIdx]
      exact ih (off + 1) k' (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simp at hk; omega)

private theorem rawGet_ascii (s : String) (k : Nat)
    (h : ∀ c ∈ s.toList, c.utf8Size = 1) (hk : k < s.toList.length) :
    (⟨k⟩ : String.Pos.Raw).get s = s.toList[k] := by
  have := utf8GetAux_ascii s.toList 0 k h hk
  simpa [String.Pos.Raw.get] using this

private theorem rawNext_ascii (s : String) (k : Nat)
    (h : ∀ c ∈ s.toList, c.utf8Size = 1) (hk : k < s.toList.length) :
    (⟨k⟩ : String.Pos.Raw).next s = ⟨k + 1⟩ := by
  have hget := rawGet_ascii s k h hk
  have hc : s.toList[k].utf8Size = 1 := h s.toList[k] (List.getElem_mem hk)
  unfold String.Pos.Raw.next
  rw [hget]
  exact rawPos_add_char_eq k s.toList[k] hc

private theorem extract_go2_ascii (cs : List Char) (off len : Nat)
    (h : ∀ c ∈ cs, c.utf8Size = 1) (hlen : len ≤ cs.length) :
    String.Pos.Raw.extract.go₂ cs ⟨off⟩ ⟨off + len⟩ = cs.take len := by
  induction cs generalizing off len with
  | nil =>
    have h0 : len = 0 := by simp at hlen; omega
    subst h0
    simp [String.Pos.Raw.extract.go₂]
  | cons c rest ih =>
    cases len with
    | zero =>
      simp [String.Pos.Raw.extract.go₂]
    | succ len' =>
      have hc : c.utf8Size = 1 := h c List.mem_cons_self
      have hne : (⟨off⟩ : String.Pos.Raw) ≠ ⟨off + (len' + 1)⟩ := by
        intro heq; cases heq
      have hadd : (⟨off⟩ : String.Pos.Raw) + c = ⟨off + 1⟩ := rawPos_add_char_eq off c hc
      simp only [String.Pos.Raw.extract.go₂, hne, ↓reduceIte, hadd, List.take_succ_cons]
      have heqIdx : off + (len' + 1) = (off + 1) + len' := by omega
      rw [heqIdx]
      exact congrArg (c :: ·) (ih (off + 1) len' (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simp at hlen; omega))

private theorem extract_go1_ascii (cs : List Char) (off b e : Nat)
    (h : ∀ c ∈ cs, c.utf8Size = 1) (hbe : b ≤ e) (he : e ≤ cs.length) :
    String.Pos.Raw.extract.go₁ cs ⟨off⟩ ⟨off + b⟩ ⟨off + e⟩ = (cs.drop b).take (e - b) := by
  induction cs generalizing off b e with
  | nil =>
    have hb0 : b = 0 := by simp at he; omega
    have he0 : e = 0 := by simp at he; omega
    subst hb0; subst he0
    simp [String.Pos.Raw.extract.go₁]
  | cons c rest ih =>
    cases b with
    | zero =>
      simp only [Nat.add_zero, String.Pos.Raw.extract.go₁, ↓reduceIte, List.drop_zero, Nat.sub_zero]
      exact extract_go2_ascii (c :: rest) off e h he
    | succ b' =>
      have hc : c.utf8Size = 1 := h c List.mem_cons_self
      have hne : (⟨off⟩ : String.Pos.Raw) ≠ ⟨off + (b' + 1)⟩ := by
        intro heq; cases heq
      have hadd : (⟨off⟩ : String.Pos.Raw) + c = ⟨off + 1⟩ := rawPos_add_char_eq off c hc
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

private theorem rawExtract_ascii (s : String) (b e : Nat)
    (h : ∀ c ∈ s.toList, c.utf8Size = 1) (hbe : b ≤ e) (he : e ≤ s.toList.length) :
    (⟨b⟩ : String.Pos.Raw).extract s ⟨e⟩ = String.ofList ((s.toList.drop b).take (e - b)) := by
  unfold String.Pos.Raw.extract
  dsimp only
  split
  · rename_i hge
    have hbeq : b = e := by
      have : b ≥ e := hge
      omega
    subst hbeq
    simp
  · exact congrArg String.ofList (by simpa using extract_go1_ascii s.toList 0 b e h hbe he)

private def splitCommaListGo : List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | c :: rest, cur, acc =>
    if c == ',' then splitCommaListGo rest [] (cur.reverse :: acc)
    else splitCommaListGo rest (c :: cur) acc

private def splitCommaChars (cs : List Char) : List String :=
  (splitCommaListGo cs [] []).map String.ofList

private theorem splitCommaListGo_eq (cs : List Char) (cur : List Char) (acc : List (List Char)) :
    ∀ (s : String) (b i : Nat) (r : List String),
      (∀ c ∈ s.toList, c.utf8Size = 1) →
      b ≤ i → i ≤ s.toList.length →
      cs = s.toList.drop i →
      cur.reverse = (s.toList.drop b).take (i - b) →
      acc.map String.ofList = r →
      String.splitOnAux s "," ⟨b⟩ ⟨i⟩ 0 r =
        (splitCommaListGo cs cur acc).map String.ofList := by
  induction cs generalizing cur acc with
  | nil =>
    intro s b i r hascii hbi hile hdrop hcur hacc
    have hiEq : i = s.toList.length := by
      have h0 : (s.toList.drop i).length = 0 := by rw [← hdrop]; rfl
      simp at h0; omega
    have hatEnd : (⟨i⟩ : String.Pos.Raw).atEnd s = true := by
      simp [String.Pos.Raw.atEnd, utf8ByteSize_ascii s hascii, hiEq]
    unfold String.splitOnAux
    simp only [hatEnd, ↓reduceIte, splitCommaListGo, List.map_reverse, List.map_cons, hacc]
    rw [rawExtract_ascii s b i hascii hbi hile, ← hcur]
  | cons c rest ih =>
    intro s b i r hascii hbi hile hdrop hcur hacc
    have hilt : i < s.toList.length := by
      have hpos : (s.toList.drop i).length = rest.length + 1 := by rw [← hdrop]; rfl
      simp at hpos; omega
    have hatEnd : (⟨i⟩ : String.Pos.Raw).atEnd s = false := by
      simp [String.Pos.Raw.atEnd, utf8ByteSize_ascii s hascii]
      omega
    have hget : (⟨i⟩ : String.Pos.Raw).get s = c := by
      rw [rawGet_ascii s i hascii hilt]
      have hcons : s.toList[i] :: s.toList.drop (i + 1) = c :: rest := by
        rw [← List.drop_eq_getElem_cons hilt, ← hdrop]
      exact (List.cons.inj hcons).1
    have hdropNext : rest = s.toList.drop (i + 1) := by
      have hcons : s.toList[i] :: s.toList.drop (i + 1) = c :: rest := by
        rw [← List.drop_eq_getElem_cons hilt, ← hdrop]
      exact (List.cons.inj hcons).2.symm
    have hnext : (⟨i⟩ : String.Pos.Raw).next s = ⟨i + 1⟩ := rawNext_ascii s i hascii hilt
    have hsepGet : (0 : String.Pos.Raw).get "," = ',' := rfl
    have hsepNext : (0 : String.Pos.Raw).next "," = ⟨1⟩ := rfl
    have hsepEnd : (⟨1⟩ : String.Pos.Raw).atEnd "," = true := rfl
    unfold String.splitOnAux
    simp only [hatEnd, Bool.false_eq_true, ↓reduceIte, hget, hsepGet]
    by_cases hcomma : (c == ',') = true
    · have hunoff : (⟨i + 1⟩ : String.Pos.Raw).unoffsetBy ⟨1⟩ = ⟨i⟩ := by
        simp [String.Pos.Raw.unoffsetBy]
      simp only [hcomma, ↓reduceIte, hnext, hsepNext, hsepEnd, hunoff, splitCommaListGo]
      apply ih [] (cur.reverse :: acc) s (i + 1) (i + 1)
        ((⟨b⟩ : String.Pos.Raw).extract s ⟨i⟩ :: r) hascii (Nat.le_refl _)
        (by omega) hdropNext (by simp)
      simp only [List.map_cons, hacc, rawExtract_ascii s b i hascii hbi hile, ← hcur]
    · have hunoff0 : (⟨i⟩ : String.Pos.Raw).unoffsetBy 0 = ⟨i⟩ := by
        simp [String.Pos.Raw.unoffsetBy]
      simp only [hcomma, Bool.false_eq_true, ↓reduceIte, hunoff0, hnext, splitCommaListGo]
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

private theorem splitOn_comma_ascii (s : String) (hascii : ∀ c ∈ s.toList, c.utf8Size = 1) :
    s.splitOn "," = splitCommaChars s.toList := by
  unfold String.splitOn splitCommaChars
  have hne : ("," == "") = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact splitCommaListGo_eq s.toList [] [] s 0 0 [] hascii (Nat.le_refl _) (Nat.zero_le _)
    (by simp) (by simp) rfl

/-! ### 1. CR 204.1 / CR 107.13 — Color Indicator Parsing, Non-Empty Enforcement & Round-Trip -/

namespace Parser

private def matchColorWord (low : String) : Option Color :=
  match low with
  | "white" | "w" => some .white
  | "blue" | "u" => some .blue
  | "black" | "b" => some .black
  | "red" | "r" => some .red
  | "green" | "g" => some .green
  | _ => none

private theorem parseColorName_eq_of_norm (w low : String) (res : Option Color)
    (htr : w.trimAscii.copy = w)
    (hlow : OracleNorm.lowerAscii w = low)
    (hres : matchColorWord low = res) :
    parseColorName w = res := by
  unfold parseColorName
  rw [htr, hlow]
  unfold matchColorWord at hres
  split <;> simp_all

private theorem parseColorName_englishName_ci (c : Color) :
    parseColorName c.englishName = some c := by
  cases c with
  | white => exact parseColorName_eq_of_norm "white" "white" (some .white) (trimAscii_copy_eq_self "white" (by decide) (by decide)) (lowerAscii_eq "white" "white" (by decide)) rfl
  | blue => exact parseColorName_eq_of_norm "blue" "blue" (some .blue) (trimAscii_copy_eq_self "blue" (by decide) (by decide)) (lowerAscii_eq "blue" "blue" (by decide)) rfl
  | black => exact parseColorName_eq_of_norm "black" "black" (some .black) (trimAscii_copy_eq_self "black" (by decide) (by decide)) (lowerAscii_eq "black" "black" (by decide)) rfl
  | red => exact parseColorName_eq_of_norm "red" "red" (some .red) (trimAscii_copy_eq_self "red" (by decide) (by decide)) (lowerAscii_eq "red" "red" (by decide)) rfl
  | green => exact parseColorName_eq_of_norm "green" "green" (some .green) (trimAscii_copy_eq_self "green" (by decide) (by decide)) (lowerAscii_eq "green" "green" (by decide)) rfl

private theorem parseColorName_letter_ci (c : Color) :
    parseColorName c.letter = some c := by
  cases c with
  | white => exact parseColorName_eq_of_norm "W" "w" (some .white) (trimAscii_copy_eq_self "W" (by decide) (by decide)) (lowerAscii_eq "W" "w" (by decide)) rfl
  | blue => exact parseColorName_eq_of_norm "U" "u" (some .blue) (trimAscii_copy_eq_self "U" (by decide) (by decide)) (lowerAscii_eq "U" "u" (by decide)) rfl
  | black => exact parseColorName_eq_of_norm "B" "b" (some .black) (trimAscii_copy_eq_self "B" (by decide) (by decide)) (lowerAscii_eq "B" "b" (by decide)) rfl
  | red => exact parseColorName_eq_of_norm "R" "r" (some .red) (trimAscii_copy_eq_self "R" (by decide) (by decide)) (lowerAscii_eq "R" "r" (by decide)) rfl
  | green => exact parseColorName_eq_of_norm "G" "g" (some .green) (trimAscii_copy_eq_self "G" (by decide) (by decide)) (lowerAscii_eq "G" "g" (by decide)) rfl

private def evalColorIndicatorWords (words : List String) : Option ColorSet :=
  let colors := words.filterMap parseColorName
  if colors.isEmpty || colors.length != words.length then none
  else some (colors.foldl (fun acc c => acc.insert c) ColorSet.empty)

private theorem parseColorIndicator_prefix_eval (line rest rest' : String)
    (htrimLine : line.trimAscii.copy = "Color indicator:" ++ rest)
    (htrimRest : rest.trimAscii.copy = rest') :
    parseColorIndicator line =
      evalColorIndicatorWords
        ((rest'.splitOn ",").map (·.trimAscii.copy) |>.filter (· != "")) := by
  unfold parseColorIndicator evalColorIndicatorWords
  dsimp only
  rw [htrimLine, startsWith_append_left "Color indicator:" rest,
      drop_append_left_trimAscii_copy "Color indicator:" rest, htrimRest]
  rfl

/-- CR 204.1: Lines without the `"Color indicator:"` prefix do not parse as a color indicator. -/
theorem parseColorIndicator_nonprefix_none (line : String)
    (h : (line.trimAscii.copy).startsWith "Color indicator:" = false) :
    parseColorIndicator line = none := by
  unfold parseColorIndicator
  simp [h]

/-- CR 204.1: An empty `"Color indicator:"` line is rejected because a color indicator must be
filled in with one or more colors. -/
theorem parseColorIndicator_empty_none :
    parseColorIndicator "Color indicator:" = none := by
  have htr0 : "".trimAscii.copy = "" := trimAscii_copy_eq_self "" (by decide) (by decide)
  have hsp0 : splitCommaChars "".toList = [""] := by decide
  rw [parseColorIndicator_prefix_eval "Color indicator:" "" ""
    (trimAscii_copy_eq_self "Color indicator:" (by decide) (by decide)) htr0,
    splitOn_comma_ascii "" (by decide), hsp0]
  simp [evalColorIndicatorWords, htr0]

/-- CR 204.1: A whitespace-only `"Color indicator:   "` line is rejected. -/
theorem parseColorIndicator_whitespace_none :
    parseColorIndicator "Color indicator:   " = none := by
  have hline : "Color indicator:   ".trimAscii.copy = "Color indicator:" ++ "" :=
    trimAscii_copy_eq "Color indicator:   " "" "Color indicator:" "   "
      rfl (fun _ h => by cases h) (by decide) (by decide) (by decide)
  have htr0 : "".trimAscii.copy = "" := trimAscii_copy_eq_self "" (by decide) (by decide)
  have hsp0 : splitCommaChars "".toList = [""] := by decide
  rw [parseColorIndicator_prefix_eval "Color indicator:   " "" "" hline htr0,
    splitOn_comma_ascii "" (by decide), hsp0]
  simp [evalColorIndicatorWords, htr0]

/-- CR 204.1 / CR 105.1: `"Colorless"` is not a color and is rejected as a color indicator. -/
theorem parseColorIndicator_colorless_none :
    parseColorIndicator "Color indicator: Colorless" = none := by
  have hline : "Color indicator: Colorless".trimAscii.copy = "Color indicator:" ++ " Colorless" :=
    trimAscii_copy_eq_self "Color indicator: Colorless" (by decide) (by decide)
  have hrest : " Colorless".trimAscii.copy = "Colorless" :=
    trimAscii_copy_eq " Colorless" " " "Colorless" "" rfl (by decide) (fun _ h => by cases h) (by decide) (by decide)
  have hself : "Colorless".trimAscii.copy = "Colorless" :=
    trimAscii_copy_eq_self "Colorless" (by decide) (by decide)
  have hcl : parseColorName "Colorless" = none :=
    parseColorName_eq_of_norm "Colorless" "colorless" none hself (lowerAscii_eq "Colorless" "colorless" (by decide)) rfl
  have hsp : splitCommaChars "Colorless".toList = ["Colorless"] := by decide
  rw [parseColorIndicator_prefix_eval _ _ _ hline hrest,
    splitOn_comma_ascii "Colorless" (by decide), hsp]
  simp [evalColorIndicatorWords, hself, hcl]

/-- CR 204.1 / CR 105.1: Unknown color words are rejected even alongside valid color names. -/
theorem parseColorIndicator_invalid_none :
    parseColorIndicator "Color indicator: Blue, Purple" = none := by
  have hline : "Color indicator: Blue, Purple".trimAscii.copy = "Color indicator:" ++ " Blue, Purple" :=
    trimAscii_copy_eq_self "Color indicator: Blue, Purple" (by decide) (by decide)
  have hrest : " Blue, Purple".trimAscii.copy = "Blue, Purple" :=
    trimAscii_copy_eq " Blue, Purple" " " "Blue, Purple" "" rfl (by decide) (fun _ h => by cases h) (by decide) (by decide)
  have hsp : splitCommaChars "Blue, Purple".toList = ["Blue", " Purple"] := by decide
  have htrB : "Blue".trimAscii.copy = "Blue" := trimAscii_copy_eq_self "Blue" (by decide) (by decide)
  have htrP : " Purple".trimAscii.copy = "Purple" :=
    trimAscii_copy_eq " Purple" " " "Purple" "" rfl (by decide) (fun _ h => by cases h) (by decide) (by decide)
  have htrP2 : "Purple".trimAscii.copy = "Purple" := trimAscii_copy_eq_self "Purple" (by decide) (by decide)
  have hpB : parseColorName "Blue" = some .blue :=
    parseColorName_eq_of_norm "Blue" "blue" (some .blue) htrB (lowerAscii_eq "Blue" "blue" (by decide)) rfl
  have hpP : parseColorName "Purple" = none :=
    parseColorName_eq_of_norm "Purple" "purple" none htrP2 (lowerAscii_eq "Purple" "purple" (by decide)) rfl
  rw [parseColorIndicator_prefix_eval _ _ _ hline hrest,
    splitOn_comma_ascii "Blue, Purple" (by decide), hsp]
  simp [evalColorIndicatorWords, htrB, htrP, hpB, hpP]

/-- CR 204.1 / CR 105.1: Each of the five English color names parses to its singleton `ColorSet`. -/
theorem parseColorIndicator_singleton (c : Color) :
    parseColorIndicator ("Color indicator: " ++ c.englishName) = some (ColorSet.singleton c) := by
  have h1 : ∀ (w : String) (col : Color),
      w = col.englishName →
      (∀ ch ∈ w.toList, ch.utf8Size = 1) →
      w.toList.head?.any Char.isWhitespace = false →
      w.toList.getLast?.any Char.isWhitespace = false →
      splitCommaChars w.toList = [w] →
      (w != "") = true →
      parseColorIndicator ("Color indicator: " ++ w) = some (ColorSet.singleton col) := by
    intro w col hw hascii hhead hlast hsp hne
    have hline : ("Color indicator: " ++ w).trimAscii.copy = "Color indicator:" ++ (" " ++ w) := by
      have heq : "Color indicator: " ++ w = "Color indicator:" ++ (" " ++ w) := by
        rw [← String.append_assoc]; rfl
      rw [heq]
      apply trimAscii_copy_eq_self
      · rw [String.toList_append]; rfl
      · rw [String.toList_append, String.toList_append]
        have hneW : w.toList ≠ [] := by
          intro hem; subst hw; cases col <;> cases hem
        rw [list_getLast?_append_of_ne_nil _ _ (List.append_ne_nil_of_right_ne_nil _ hneW),
            list_getLast?_append_of_ne_nil _ _ hneW]
        exact hlast
    have hrest : (" " ++ w).trimAscii.copy = w :=
      trimAscii_copy_eq (" " ++ w) " " w "" (by simp) (by decide) (fun _ h => by cases h) hhead hlast
    have hself : w.trimAscii.copy = w := trimAscii_copy_eq_self w hhead hlast
    rw [parseColorIndicator_prefix_eval _ _ _ hline hrest, splitOn_comma_ascii w hascii, hsp]
    have hpc : parseColorName w = some col := hw ▸ parseColorName_englishName_ci col
    simp [evalColorIndicatorWords, hself, hne, hpc]
    cases col <;> rfl
  cases c
  · exact h1 "white" .white rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 "blue" .blue rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 "black" .black rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 "red" .red rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 "green" .green rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- CR 204.1 / CR 105.1: Each of the five single-letter color codes parses to its singleton
`ColorSet`. -/
theorem parseColorIndicator_letter (c : Color) :
    parseColorIndicator ("Color indicator: " ++ c.letter) = some (ColorSet.singleton c) := by
  have h1 : ∀ (w : String) (col : Color),
      w = col.letter →
      (∀ ch ∈ w.toList, ch.utf8Size = 1) →
      w.toList.head?.any Char.isWhitespace = false →
      w.toList.getLast?.any Char.isWhitespace = false →
      splitCommaChars w.toList = [w] →
      (w != "") = true →
      parseColorIndicator ("Color indicator: " ++ w) = some (ColorSet.singleton col) := by
    intro w col hw hascii hhead hlast hsp hne
    have hline : ("Color indicator: " ++ w).trimAscii.copy = "Color indicator:" ++ (" " ++ w) := by
      have heq : "Color indicator: " ++ w = "Color indicator:" ++ (" " ++ w) := by
        rw [← String.append_assoc]; rfl
      rw [heq]
      apply trimAscii_copy_eq_self
      · rw [String.toList_append]; rfl
      · rw [String.toList_append, String.toList_append]
        have hneW : w.toList ≠ [] := by
          intro hem; subst hw; cases col <;> cases hem
        rw [list_getLast?_append_of_ne_nil _ _ (List.append_ne_nil_of_right_ne_nil _ hneW),
            list_getLast?_append_of_ne_nil _ _ hneW]
        exact hlast
    have hrest : (" " ++ w).trimAscii.copy = w :=
      trimAscii_copy_eq (" " ++ w) " " w "" (by simp) (by decide) (fun _ h => by cases h) hhead hlast
    have hself : w.trimAscii.copy = w := trimAscii_copy_eq_self w hhead hlast
    rw [parseColorIndicator_prefix_eval _ _ _ hline hrest, splitOn_comma_ascii w hascii, hsp]
    have hpc : parseColorName w = some col := hw ▸ parseColorName_letter_ci col
    simp [evalColorIndicatorWords, hself, hne, hpc]
    cases col <;> rfl
  cases c
  · exact h1 "W" .white rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 "U" .blue rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 "B" .black rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 "R" .red rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 "G" .green rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- CR 204.1: Any successfully parsed color indicator denotes at least one of the five colors
(`cs.isColorless = false`). -/
theorem parseColorIndicator_some_nonempty (line : String) (cs : ColorSet)
    (h : parseColorIndicator line = some cs) :
    cs.isColorless = false := by
  unfold parseColorIndicator at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hne
      have hne' : (((((line.trimAscii.copy).drop "Color indicator:".length).trimAscii.copy).splitOn "," |>.map (·.trimAscii.copy) |>.filter (· != "")).filterMap parseColorName).isEmpty = false := by
        cases hemp : (((((line.trimAscii.copy).drop "Color indicator:".length).trimAscii.copy).splitOn "," |>.map (·.trimAscii.copy) |>.filter (· != "")).filterMap parseColorName).isEmpty
        · rfl
        · simp [hemp] at hne
      cases Option.some.inj h
      cases hlist : (((((line.trimAscii.copy).drop "Color indicator:".length).trimAscii.copy).splitOn "," |>.map (·.trimAscii.copy) |>.filter (· != "")).filterMap parseColorName) with
      | nil => simp [hlist] at hne'
      | cons c rest =>
        simp only [List.foldl_cons]
        exact colorSet_foldl_insert_isColorless_false rest (ColorSet.empty.insert c)
          (colorSet_insert_isColorless_false ColorSet.empty c)

private theorem splitCommaListGo_append_noComma (a b : List Char) (cur : List Char)
    (acc : List (List Char)) (ha : ∀ ch ∈ a, (ch == ',') = false) :
    splitCommaListGo (a ++ b) cur acc = splitCommaListGo b (a.reverse ++ cur) acc := by
  induction a generalizing cur with
  | nil => simp
  | cons ch rest ih =>
    have hch : (ch == ',') = false := ha ch List.mem_cons_self
    simp only [List.cons_append, splitCommaListGo, hch, Bool.false_eq_true, ↓reduceIte]
    rw [ih (ch :: cur) (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
    simp [List.reverse_cons, List.append_assoc]

private theorem color_englishName_props (c : Color) :
    (∀ ch ∈ c.englishName.toList, ch.utf8Size = 1) ∧
    (∀ ch ∈ c.englishName.toList, (ch == ',') = false) ∧
    c.englishName.toList.head?.any Char.isWhitespace = false ∧
    c.englishName.toList.getLast?.any Char.isWhitespace = false ∧
    c.englishName.toList ≠ [] ∧
    (c.englishName != "") = true := by
  cases c <;> decide

private theorem intercalate_color_ascii (cs : List Color) :
    ∀ ch ∈ (String.intercalate ", " (cs.map Color.englishName)).toList, ch.utf8Size = 1 := by
  induction cs with
  | nil => decide
  | cons c rest ih =>
    cases rest with
    | nil =>
      exact (color_englishName_props c).1
    | cons d ds =>
      have hjoin : String.intercalate ", " ((c :: d :: ds).map Color.englishName) =
          c.englishName ++ ", " ++ String.intercalate ", " ((d :: ds).map Color.englishName) := by
        simp only [List.map_cons, String.intercalate_cons_cons]
      rw [hjoin]
      intro ch hmem
      rw [String.toList_append, String.toList_append] at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · rcases List.mem_append.mp h1 with h11 | h12
        · exact (color_englishName_props c).1 ch h11
        · exact (by decide : ∀ x ∈ (", ").toList, x.utf8Size = 1) ch h12
      · exact ih ch h2

private theorem intercalate_color_ends (c : Color) (rest : List Color) :
    (String.intercalate ", " ((c :: rest).map Color.englishName)).toList.head?.any Char.isWhitespace = false ∧
    (String.intercalate ", " ((c :: rest).map Color.englishName)).toList.getLast?.any Char.isWhitespace = false ∧
    (String.intercalate ", " ((c :: rest).map Color.englishName)).toList ≠ [] := by
  induction rest generalizing c with
  | nil =>
    have hp := color_englishName_props c
    exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  | cons d ds ih =>
    have hjoin : String.intercalate ", " ((c :: d :: ds).map Color.englishName) =
        c.englishName ++ ", " ++ String.intercalate ", " ((d :: ds).map Color.englishName) := by
      simp only [List.map_cons, String.intercalate_cons_cons]
    rw [hjoin]
    have hpc := color_englishName_props c
    have htail := ih d
    refine ⟨?_, ?_, ?_⟩
    · rw [String.toList_append, String.toList_append, List.append_assoc]
      cases hl : c.englishName.toList with
      | nil => exact absurd hl hpc.2.2.2.2.1
      | cons ch rs =>
        have hh := hpc.2.2.1
        rw [hl] at hh
        simpa using hh
    · rw [String.toList_append, list_getLast?_append_of_ne_nil _ _ htail.2.2]
      exact htail.2.1
    · rw [String.toList_append]
      exact List.append_ne_nil_of_right_ne_nil _ htail.2.2

private theorem splitCommaListGo_intercalate_colors (c : Color) (rest : List Color)
    (lead : List Char) (hleadNoComma : ∀ ch ∈ lead, (ch == ',') = false)
    (acc : List (List Char)) :
    (splitCommaListGo (lead ++ (String.intercalate ", " ((c :: rest).map Color.englishName)).toList) [] acc).map String.ofList =
      acc.reverse.map String.ofList ++
        ((String.ofList (lead ++ c.englishName.toList)) ::
          rest.map (fun d => " " ++ d.englishName)) := by
  induction rest generalizing c lead acc with
  | nil =>
    have hpc := color_englishName_props c
    have hnoC : ∀ ch ∈ (lead ++ c.englishName.toList), (ch == ',') = false := by
      intro ch hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hleadNoComma ch h1
      · exact hpc.2.1 ch h2
    have hstr : String.intercalate ", " ([c].map Color.englishName) = c.englishName := rfl
    rw [hstr, ← List.append_nil (lead ++ c.englishName.toList),
        splitCommaListGo_append_noComma _ [] [] acc hnoC]
    simp [splitCommaListGo]
  | cons d ds ih =>
    have hjoin : String.intercalate ", " ((c :: d :: ds).map Color.englishName) =
        c.englishName ++ ", " ++ String.intercalate ", " ((d :: ds).map Color.englishName) := by
      simp only [List.map_cons, String.intercalate_cons_cons]
    rw [hjoin]
    have hpc := color_englishName_props c
    have hnoC : ∀ ch ∈ (lead ++ c.englishName.toList), (ch == ',') = false := by
      intro ch hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hleadNoComma ch h1
      · exact hpc.2.1 ch h2
    have hcomma : (", ").toList = [',', ' '] := rfl
    have hreassoc :
        lead ++ (c.englishName ++ ", " ++ String.intercalate ", " ((d :: ds).map Color.englishName)).toList =
          (lead ++ c.englishName.toList) ++
            ([',', ' '] ++ (String.intercalate ", " ((d :: ds).map Color.englishName)).toList) := by
      rw [String.toList_append, String.toList_append, hcomma]
      simp [List.append_assoc]
    rw [hreassoc, splitCommaListGo_append_noComma (lead ++ c.englishName.toList) _ [] acc hnoC]
    simp only [List.append_nil, List.cons_append, splitCommaListGo, beq_self_eq_true, ↓reduceIte,
      List.reverse_reverse]
    have hih := ih d [' '] (by decide) ((lead ++ c.englishName.toList) :: acc)
    have hih' :
        (splitCommaListGo (String.intercalate ", " ((d :: ds).map Color.englishName)).toList [' ']
            ((lead ++ c.englishName.toList) :: acc)).map String.ofList =
          (((lead ++ c.englishName.toList) :: acc).reverse).map String.ofList ++
            (String.ofList (' ' :: d.englishName.toList) :: ds.map (fun d => " " ++ d.englishName)) := by
      simpa [List.cons_append, splitCommaListGo] using hih
    have hspHead : String.ofList (' ' :: d.englishName.toList) = " " ++ d.englishName := by
      apply String.toList_inj.mp
      simp [String.toList_append]
    have hspNe : (' ' == ',') = false := rfl
    simp only [hspNe, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [hih', hspHead]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem parseColorIndicator_intercalate_colors (c : Color) (rest : List Color) :
    parseColorIndicator ("Color indicator: " ++ String.intercalate ", " ((c :: rest).map Color.englishName)) =
      some ((c :: rest).foldl ColorSet.insert ColorSet.empty) := by
  let tail := String.intercalate ", " ((c :: rest).map Color.englishName)
  have hends := intercalate_color_ends c rest
  have hascii := intercalate_color_ascii (c :: rest)
  have hline : ("Color indicator: " ++ tail).trimAscii.copy = "Color indicator:" ++ (" " ++ tail) := by
    have heq : "Color indicator: " ++ tail = "Color indicator:" ++ (" " ++ tail) := by
      rw [← String.append_assoc]; rfl
    rw [heq]
    apply trimAscii_copy_eq_self
    · rw [String.toList_append]; rfl
    · rw [String.toList_append, String.toList_append,
          list_getLast?_append_of_ne_nil _ _ (List.append_ne_nil_of_right_ne_nil _ hends.2.2),
          list_getLast?_append_of_ne_nil _ _ hends.2.2]
      exact hends.2.1
  have hrest : (" " ++ tail).trimAscii.copy = tail :=
    trimAscii_copy_eq (" " ++ tail) " " tail "" (by simp) (by decide) (fun _ h => by cases h)
      hends.1 hends.2.1
  rw [parseColorIndicator_prefix_eval _ _ _ hline hrest, splitOn_comma_ascii tail hascii]
  have hsp : splitCommaChars tail.toList = c.englishName :: rest.map (fun d => " " ++ d.englishName) := by
    unfold splitCommaChars
    have h := splitCommaListGo_intercalate_colors c rest [] (fun _ h => by cases h) []
    simp only [List.nil_append, List.reverse_nil, List.map_nil, String.ofList_toList] at h
    exact h
  rw [hsp]
  have htrHead : c.englishName.trimAscii.copy = c.englishName :=
    trimAscii_copy_eq_self c.englishName (color_englishName_props c).2.2.1 (color_englishName_props c).2.2.2.1
  have htrMap : (rest.map (fun d => " " ++ d.englishName)).map (·.trimAscii.copy) =
      rest.map Color.englishName := by
    rw [List.map_map]
    apply List.map_congr_left
    intro d _
    have hpd := color_englishName_props d
    exact trimAscii_copy_eq (" " ++ d.englishName) " " d.englishName "" (by simp) (by decide)
      (fun _ h => by cases h) hpd.2.2.1 hpd.2.2.2.1
  have hfilt : ((c :: rest).map Color.englishName).filter (· != "") = (c :: rest).map Color.englishName := by
    rw [List.filter_eq_self]
    intro s hs
    rcases List.mem_map.mp hs with ⟨d, _, rfl⟩
    exact (color_englishName_props d).2.2.2.2.2
  have hfm : ((c :: rest).map Color.englishName).filterMap parseColorName = c :: rest := by
    rw [List.filterMap_map]
    induction (c :: rest) with
    | nil => rfl
    | cons x xs ihx =>
      simp only [List.filterMap_cons, Function.comp_apply, parseColorName_englishName_ci, ihx]
  simp only [evalColorIndicatorWords, List.map_cons, htrHead, htrMap]
  change (let words := ((c :: rest).map Color.englishName).filter (· != "")
    let colors := words.filterMap parseColorName
    if colors.isEmpty || colors.length != words.length then none
    else some (colors.foldl ColorSet.insert ColorSet.empty)) = _
  simp only [hfilt, hfm, List.isEmpty_cons, List.length_map, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]

/-- CR 204.1 / CR 107.13: Canonical Oracle formatting (`renderColors`) followed by
`parseColorIndicator` round-trips identically for every non-empty `ColorSet` (all 31 non-empty
subsets of the five colors). -/
theorem parseColorIndicator_renderColors_roundtrip (cs : ColorSet)
    (hne : cs.isColorless = false) :
    parseColorIndicator ("Color indicator: " ++ renderColors cs) = some cs := by
  unfold renderColors
  have hlist : Color.all.filter cs.contains = cs.toList := rfl
  rw [hlist]
  cases htl : cs.toList with
  | nil =>
    have h0 : cs.count = 0 := by
      rw [← ColorSet.toList_length, htl]; rfl
    have hcl : cs.isColorless = true := (ColorSet.isColorless_iff_count_zero cs).mpr h0
    rw [hcl] at hne
    cases hne
  | cons c rest =>
    rw [parseColorIndicator_intercalate_colors c rest]
    have hof : (c :: rest).foldl ColorSet.insert ColorSet.empty = ColorSet.ofList cs.toList := by
      rw [htl]; rfl
    rw [hof, ColorSet.ofList_toList]

/-- CR 204.1: Canonical rendering of `ColorSet.empty` is rejected by `parseColorIndicator`. -/
theorem parseColorIndicator_renderColors_empty_none :
    parseColorIndicator ("Color indicator: " ++ renderColors ColorSet.empty) = none := by
  have he : "Color indicator: " ++ renderColors ColorSet.empty = "Color indicator: " := rfl
  rw [he]
  have hline : "Color indicator: ".trimAscii.copy = "Color indicator:" ++ "" :=
    trimAscii_copy_eq "Color indicator: " "" "Color indicator:" " "
      rfl (fun _ h => by cases h) (by decide) (by decide) (by decide)
  have htr0 : "".trimAscii.copy = "" := trimAscii_copy_eq_self "" (by decide) (by decide)
  have hsp0 : splitCommaChars "".toList = [""] := by decide
  rw [parseColorIndicator_prefix_eval "Color indicator: " "" "" hline htr0,
    splitOn_comma_ascii "" (by decide), hsp0]
  simp [evalColorIndicatorWords, htr0]

end Parser

/-! ### 2. CR 202.2 / CR 202.2a–e / CR 204.2 / CR 709.4–709.5 / CR 719.3b — Mana Cost & Color Indicator Union -/

namespace ManaSymbol

/-- CR 202.2a: Each colored mana symbol contributes exactly its color. -/
theorem colorContribution_colored_eq (c : Color) :
    (ManaSymbol.colored c).colorContribution = ColorSet.singleton c := rfl

/-- CR 202.2d: A two-color hybrid mana symbol contributes both of its colors. -/
theorem colorContribution_hybrid (a b : Color) :
    (ManaSymbol.hybrid a b).colorContribution =
      (ColorSet.singleton a).union (ColorSet.singleton b) := rfl

/-- CR 202.2d: A colorless/colored hybrid mana symbol `{C/X}` contributes `X`. -/
theorem colorContribution_colorlessHybrid (c : Color) :
    (ManaSymbol.colorlessHybrid c).colorContribution = ColorSet.singleton c := rfl

/-- CR 202.2d: A monocolored two-generic hybrid mana symbol `{2/X}` contributes `X`. -/
theorem colorContribution_twobrid (c : Color) :
    (ManaSymbol.twobrid c).colorContribution = ColorSet.singleton c := rfl

/-- CR 202.2d: A colored Phyrexian mana symbol `{X/P}` contributes `X`. -/
theorem colorContribution_phyrexian (c : Color) :
    (ManaSymbol.phyrexian c).colorContribution = ColorSet.singleton c := rfl

/-- CR 202.2b: Generic, colorless, colorless Phyrexian, snow, land-drop, legendary, and `{X}`
mana symbols contribute no colors. -/
theorem colorContribution_noncolored_empty (n : Nat) :
    (ManaSymbol.generic n).colorContribution = ColorSet.empty ∧
    ManaSymbol.colorless.colorContribution = ColorSet.empty ∧
    ManaSymbol.phyrexianColorless.colorContribution = ColorSet.empty ∧
    ManaSymbol.snow.colorContribution = ColorSet.empty ∧
    ManaSymbol.landDrop.colorContribution = ColorSet.empty ∧
    ManaSymbol.legendary.colorContribution = ColorSet.empty ∧
    ManaSymbol.x.colorContribution = ColorSet.empty :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ManaSymbol

namespace ManaCost

/-- CR 202.2b: An absent mana cost contributes no colors. -/
theorem colors_empty : ManaCost.empty.colors = ColorSet.empty := rfl

/-- CR 202.2b: A `{0}` mana cost contributes no colors. -/
theorem colors_zero : ManaCost.zero.colors = ColorSet.empty := by decide

end ManaCost

namespace CardDef

/-- CR 202.2 / CR 202.2e / CR 204.2: On any non-split, non-devoid printed card
(`lkiColors? = none`, `copyColors? = none`), `CardDef.colors` is the union of `c.manaCost.colors`
and `c.colorIndicator` (when present), or `c.manaCost.colors` when `colorIndicator = none`. -/
theorem colors_of_no_overrides_single (c : CardDef)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hsplit : c.splitFace = none)
    (hnd : KeywordAbility.hasDevoid c.keywords = false) :
    c.colors =
      match c.colorIndicator with
      | some cs => c.manaCost.colors.union cs
      | none => c.manaCost.colors := by
  have hsf := splitFaces_eq_empty_of_splitFace_none c hsplit
  unfold CardDef.colors
  simp only [hlki, hcopy, hsf, hnd, Bool.false_eq_true, ↓reduceIte, Array.foldl_empty]
  rfl

/-- CR 202.2 / CR 202.2e / CR 204.2: When a non-split, non-devoid printed card has both a mana
cost and a color indicator `ci`, its color set is the exact union `c.manaCost.colors.union ci`. -/
theorem colors_of_colorIndicator_union (c : CardDef) (ci : ColorSet)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hsplit : c.splitFace = none)
    (hnd : KeywordAbility.hasDevoid c.keywords = false)
    (hci : c.colorIndicator = some ci) :
    c.colors = c.manaCost.colors.union ci := by
  rw [colors_of_no_overrides_single c hlki hcopy hsplit hnd, hci]

/-- CR 202.2: When a non-split, non-devoid printed card has no color indicator, its color set is
`c.manaCost.colors`. -/
theorem colors_of_colorIndicator_none (c : CardDef)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hsplit : c.splitFace = none)
    (hnd : KeywordAbility.hasDevoid c.keywords = false)
    (hci : c.colorIndicator = none) :
    c.colors = c.manaCost.colors := by
  rw [colors_of_no_overrides_single c hlki hcopy hsplit hnd, hci]

/-- CR 204.1–204.2 / CR 202.2e: A non-split, non-devoid card with no mana cost (`ManaCost.empty`,
such as *Dryad Arbor*, a transforming DFC back face, or a token) and color indicator `ci` has
exact color set `ci`. -/
theorem colors_noManaCost_colorIndicator (c : CardDef) (ci : ColorSet)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hsplit : c.splitFace = none)
    (hnd : KeywordAbility.hasDevoid c.keywords = false)
    (hmc : c.manaCost = ManaCost.empty)
    (hci : c.colorIndicator = some ci) :
    c.colors = ci := by
  rw [colors_of_colorIndicator_union c ci hlki hcopy hsplit hnd hci, hmc,
    ManaCost.colors_empty, colorSet_union_empty_left]

/-- CR 204.1–204.2 / CR 202.2e: A non-split, non-devoid card with mana cost `{0}` (such as
*Pact of Negation* or *Kobolds of Kher Keep*) and color indicator `ci` has exact color set `ci`. -/
theorem colors_zeroManaCost_colorIndicator (c : CardDef) (ci : ColorSet)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hsplit : c.splitFace = none)
    (hnd : KeywordAbility.hasDevoid c.keywords = false)
    (hmc : c.manaCost = ManaCost.zero)
    (hci : c.colorIndicator = some ci) :
    c.colors = ci := by
  rw [colors_of_colorIndicator_union c ci hlki hcopy hsplit hnd hci, hmc,
    ManaCost.colors_zero, colorSet_union_empty_left]

/-- CR 204.2 / CR 202.2e: Any non-devoid printed card (single-faced or split) with color
indicator `ci` is each color denoted by `ci`. -/
theorem colors_contains_of_colorIndicator (c : CardDef) (ci : ColorSet) (col : Color)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hnd : KeywordAbility.hasDevoid c.keywords = false)
    (hci : c.colorIndicator = some ci)
    (hcol : ci.contains col = true) :
    c.colors.contains col = true := by
  unfold CardDef.colors
  simp only [hlki, hcopy, hnd, Bool.false_eq_true, ↓reduceIte, hci]
  rw [← Array.foldl_toList]
  exact colorSet_foldl_union_contains_of_init _ c.splitFaces.toList
    (c.manaCost.colors.union ci) col (colorSet_union_contains_right _ _ col hcol)

/-- CR 202.2: Any non-devoid printed card (single-faced or split) is each color of the mana
symbols in its mana cost, even when it also has a color indicator. -/
theorem colors_contains_of_manaCost (c : CardDef) (col : Color)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hnd : KeywordAbility.hasDevoid c.keywords = false)
    (hcol : c.manaCost.colors.contains col = true) :
    c.colors.contains col = true := by
  unfold CardDef.colors
  simp only [hlki, hcopy, hnd, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  cases hci : c.colorIndicator with
  | none =>
    exact colorSet_foldl_union_contains_of_init _ c.splitFaces.toList c.manaCost.colors col hcol
  | some ci =>
    exact colorSet_foldl_union_contains_of_init _ c.splitFaces.toList
      (c.manaCost.colors.union ci) col (colorSet_union_contains_left _ _ col hcol)

/-- CR 202.2 / CR 202.2e / CR 204.2: Exact color-membership biconditional on a non-split,
non-devoid printed card with color indicator `ci`: `c` has color `col` iff `col` is contributed
by `c.manaCost` or denoted by `ci`. -/
theorem colors_contains_iff_union (c : CardDef) (ci : ColorSet) (col : Color)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hsplit : c.splitFace = none)
    (hnd : KeywordAbility.hasDevoid c.keywords = false)
    (hci : c.colorIndicator = some ci) :
    c.colors.contains col = true ↔
      c.manaCost.colors.contains col = true ∨ ci.contains col = true := by
  rw [colors_of_colorIndicator_union c ci hlki hcopy hsplit hnd hci, ColorSet.union_contains]
  simp

/-- CR 709.4 / CR 202.2e / CR 204.2: A printed split card (`splitFaces = #[sf]`, neither half
devoid) has colors equal to the union of both halves' mana-cost colors and color indicators. -/
theorem colors_split_union (c : CardDef) (sf : SubFace)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hsplit : c.splitFaces = #[sf])
    (hndLeft : KeywordAbility.hasDevoid c.keywords = false)
    (hndRight : KeywordAbility.hasDevoid sf.keywords = false) :
    c.colors =
      (match c.colorIndicator with | some cs => c.manaCost.colors.union cs | none => c.manaCost.colors).union
      (match sf.colorIndicator with | some cs => sf.manaCost.colors.union cs | none => sf.manaCost.colors) := by
  unfold CardDef.colors
  simp only [hlki, hcopy, hsplit, hndLeft, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, hndRight, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- CR 709.5 / CR 202.2e / CR 204.2: On a Room permanent with both doors unlocked (`true, true`),
when neither door has devoid and there are no LKI/copy color overrides, `roomActiveCardDef`
combines both doors' mana costs and color indicators so `colors` equals the union of all four
color sources. -/
theorem roomActiveCardDef_bothUnlocked_colors (c : CardDef) (sf : SubFace)
    (hroom : c.isRoomCard = true)
    (hsplit : c.splitFace = some sf)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hndBoth : KeywordAbility.hasDevoid (c.keywords ++ sf.keywords) = false) :
    (c.roomActiveCardDef true true).colors =
      (c.manaCost.colors.union sf.manaCost.colors).union
        (match c.colorIndicator, sf.colorIndicator with
         | none, none => ColorSet.empty
         | some a, none => a
         | none, some b => b
         | some a, some b => a.union b) := by
  unfold CardDef.roomActiveCardDef
  simp only [hroom, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsplit]
  have hmc : ({ symbols := c.manaCost.symbols ++ sf.manaCost.symbols } : ManaCost).colors =
      c.manaCost.colors.union sf.manaCost.colors :=
    ManaCost.colors_addCost c.manaCost sf.manaCost
  unfold CardDef.colors
  rw [splitFaces_of_subFaces_empty _ rfl]
  simp only [hlki, hcopy, hndBoth, Bool.false_eq_true, ↓reduceIte, Array.foldl_empty, hmc]
  cases c.colorIndicator with
  | none =>
    cases sf.colorIndicator with
    | none => exact (colorSet_union_empty_right _).symm
    | some _ => rfl
  | some _ =>
    cases sf.colorIndicator with
    | none => rfl
    | some _ => rfl

/-- CR 709.5a: A Room permanent with both doors locked (`false, false`) and no LKI/copy color
override is colorless (`ColorSet.empty`). -/
theorem roomActiveCardDef_bothLocked_colors (c : CardDef)
    (hroom : c.isRoomCard = true)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none) :
    (c.roomActiveCardDef false false).colors = ColorSet.empty := by
  unfold CardDef.roomActiveCardDef
  simp only [hroom, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold CardDef.colors
  rw [splitFaces_of_subFaces_empty _ rfl]
  have hnd : KeywordAbility.hasDevoid (#[] : Array KeywordAbility) = false := by
    simp [KeywordAbility.hasDevoid, KeywordAbility.hasSimple]
  simp only [hlki, hcopy, hnd, Bool.false_eq_true, ↓reduceIte, Array.foldl_empty,
    ManaCost.colors_empty]

/-- CR 719.3b / CR 204.2: Casting a non-split, non-devoid Prototype card with prototype mana cost
`mc` gives the prototyped spell/permanent the union of `mc.colors` and any color indicator `ci`
printed on `c`. -/
theorem prototypedCardDef_colors (c : CardDef) (mc : ManaCost) (p t : Int) (ci : ColorSet)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hsplit : c.splitFace = none)
    (hnd : KeywordAbility.hasDevoid c.keywords = false)
    (hci : c.colorIndicator = some ci) :
    (c.prototypedCardDef mc p t).colors = mc.colors.union ci := by
  unfold prototypedCardDef
  exact colors_of_colorIndicator_union _ ci hlki hcopy hsplit hnd hci

end CardDef

namespace Game

/-- CR 702.102 / CR 709.4d / CR 204.1: `Game.fusedCardDef?` combines only the two halves'
color indicators into `fused.colorIndicator` (never leaking mana-cost colors into the color
indicator field). -/
theorem fusedCardDef?_colorIndicator (c fused : CardDef) (sf : SubFace)
    (hfuse : c.hasFuse = true)
    (hsplit : c.splitFace = some sf)
    (hfused : Game.fusedCardDef? c = some fused) :
    fused.colorIndicator =
      match c.colorIndicator, sf.colorIndicator with
      | some a, some b => some (a.union b)
      | some a, none => some a
      | none, some b => some b
      | none, none => none := by
  unfold Game.fusedCardDef? at hfused
  simp only [hfuse, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsplit] at hfused
  cases Option.some.inj hfused
  rfl

/-- CR 702.102 / CR 709.4d / CR 202.2e / CR 204.2: A fused split spell on the stack whose merged
keywords do not contain Devoid has color set equal to the union of both halves' mana-cost colors
and color indicators. -/
theorem fusedCardDef?_colors (c fused : CardDef) (sf : SubFace)
    (hfuse : c.hasFuse = true)
    (hsplit : c.splitFace = some sf)
    (hfused : Game.fusedCardDef? c = some fused)
    (hnd : KeywordAbility.hasDevoid (KeywordAbility.merge c.keywords sf.keywords) = false) :
    fused.colors =
      (c.manaCost.colors.union sf.manaCost.colors).union
        (match c.colorIndicator, sf.colorIndicator with
         | some a, some b => a.union b
         | some a, none => a
         | none, some b => b
         | none, none => ColorSet.empty) := by
  unfold Game.fusedCardDef? at hfused
  simp only [hfuse, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsplit] at hfused
  cases Option.some.inj hfused
  unfold CardDef.colors
  rw [splitFaces_of_subFaces_empty _ rfl]
  have hmc : (c.manaCost.addCost sf.manaCost).colors = c.manaCost.colors.union sf.manaCost.colors :=
    ManaCost.colors_addCost c.manaCost sf.manaCost
  simp only [hnd, Bool.false_eq_true, ↓reduceIte, Array.foldl_empty, hmc]
  cases c.colorIndicator with
  | none =>
    cases sf.colorIndicator with
    | none => exact (colorSet_union_empty_right _).symm
    | some _ => rfl
  | some _ =>
    cases sf.colorIndicator with
    | none => rfl
    | some _ => rfl

end Game

/-! ### 3. CR 707.2 / CR 707.9b / CR 707.9d — Layer-1a Copy Modifications & Color-Indicator Non-Copying -/

namespace StaticAbility

/-- `StaticAbility.isColorDefiningCDA` characterizes `.characteristicDefining (.setColors _)`. -/
theorem isColorDefiningCDA_iff (ab : StaticAbility) :
    ab.isColorDefiningCDA = true ↔ ∃ cs : ColorSet, ab = .characteristicDefining (.setColors cs) := by
  cases ab with
  | characteristicDefining spec =>
    cases spec with
    | setColors cs =>
      exact ⟨fun _ => ⟨cs, rfl⟩, fun _ => rfl⟩
    | _ =>
      exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
  | _ =>
    exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩

end StaticAbility

namespace Game

/-- CR 707.9b / CR 707.9d: `CopyModification.setColors cols` clears `colorIndicator` (the copied
object's CR 204 color indicator is not copied), sets `copyColors? := some cols`, clears
`lkiColors?`, and preserves `manaCost`. -/
theorem applyCopyModification_setColors_fields (c : CardDef) (cols : ColorSet)
    (selfAbility? : Option GrantedAbility := none)
    (origPT? : Option (Int × Int) := none)
    (selfCard? : Option CardDef := none) :
    let c' := applyCopyModification c (.setColors cols) selfAbility? origPT? selfCard?
    c'.colorIndicator = none ∧
    c'.copyColors? = some cols ∧
    c'.lkiColors? = none ∧
    c'.manaCost = c.manaCost :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem beq_devoid_symm (kw : KeywordAbility) :
    (Keyword.devoid == kw) = (kw == Keyword.devoid) := by
  cases kw with
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | _ => rfl
  | _ => rfl

/-- CR 707.9d / CR 702.114a: `CopyModification.setColors` does not copy `Keyword.devoid`. -/
theorem applyCopyModification_setColors_strips_devoid (c : CardDef) (cols : ColorSet)
    (selfAbility? : Option GrantedAbility := none)
    (origPT? : Option (Int × Int) := none)
    (selfCard? : Option CardDef := none) :
    KeywordAbility.hasDevoid
      (applyCopyModification c (.setColors cols) selfAbility? origPT? selfCard?).keywords = false := by
  unfold applyCopyModification KeywordAbility.hasDevoid KeywordAbility.hasSimple
  dsimp only
  rw [Array.contains_eq_any_beq, ← Array.any_toList, Array.toList_filter, List.any_eq_false]
  intro kw hmem
  have hflt := List.mem_filter.mp hmem
  have hne : (kw != Keyword.devoid) = true := hflt.2
  simp only [bne, Bool.not_eq_true'] at hne
  intro hbeq
  have hsymm : (kw == Keyword.devoid) = true := by
    rw [← beq_devoid_symm kw]
    exact hbeq
  rw [hne] at hsymm
  cases hsymm

/-- CR 707.9d / CR 604.3: `CopyModification.setColors` does not copy any color-defining
characteristic-defining ability (`.characteristicDefining (.setColors _)`). -/
theorem applyCopyModification_setColors_strips_colorCda (c : CardDef) (cols : ColorSet)
    (selfAbility? : Option GrantedAbility := none)
    (origPT? : Option (Int × Int) := none)
    (selfCard? : Option CardDef := none) :
    ((applyCopyModification c (.setColors cols) selfAbility? origPT? selfCard?).staticAbilities.any
      StaticAbility.isColorDefiningCDA) = false := by
  unfold applyCopyModification
  dsimp only
  rw [← Array.any_toList, Array.toList_filter, List.any_eq_false]
  intro ab hmem
  have hflt := List.mem_filter.mp hmem
  have hnot : (!ab.isColorDefiningCDA) = true := hflt.2
  simp at hnot
  simp [hnot]

/-- CR 707.9b / CR 707.9d: Applying `CopyModification.setColors cols` sets `CardDef.colors` to
exactly `cols` — even when `c` has a colored `manaCost`, a CR 204 `colorIndicator`,
`Keyword.devoid`, or `cols = ColorSet.empty` (colorless). -/
theorem applyCopyModification_setColors_colors (c : CardDef) (cols : ColorSet)
    (selfAbility? : Option GrantedAbility := none)
    (origPT? : Option (Int × Int) := none)
    (selfCard? : Option CardDef := none) :
    (applyCopyModification c (.setColors cols) selfAbility? origPT? selfCard?).colors = cols := by
  have hnd := applyCopyModification_setColors_strips_devoid c cols selfAbility? origPT? selfCard?
  unfold CardDef.colors
  have hf := applyCopyModification_setColors_fields c cols selfAbility? origPT? selfCard?
  simp [hf.2.1, hf.2.2.1, hnd]

/-- CR 707.9b: `CopyModification.addColors ColorSet.empty` is a no-op. -/
theorem applyCopyModification_addColors_empty (c : CardDef)
    (selfAbility? : Option GrantedAbility := none)
    (origPT? : Option (Int × Int) := none)
    (selfCard? : Option CardDef := none) :
    applyCopyModification c (.addColors ColorSet.empty) selfAbility? origPT? selfCard? = c := by
  unfold applyCopyModification
  simp [ColorSet.empty_isColorless]

/-- CR 707.9b / CR 204.2: Applying `CopyModification.addColors cols` to a non-split, non-devoid
printed card (`lkiColors? = none`, `copyColors? = none`) yields `c.colors.union cols`. -/
theorem applyCopyModification_addColors_nonDevoid_noCopy (c : CardDef) (cols : ColorSet)
    (hlki : c.lkiColors? = none)
    (hcopy : c.copyColors? = none)
    (hsplit : c.splitFace = none)
    (hnd : KeywordAbility.hasDevoid c.keywords = false)
    (selfAbility? : Option GrantedAbility := none)
    (origPT? : Option (Int × Int) := none)
    (selfCard? : Option CardDef := none) :
    (applyCopyModification c (.addColors cols) selfAbility? origPT? selfCard?).colors =
      c.colors.union cols := by
  by_cases hcl : cols.isColorless = true
  · have hempty : cols = ColorSet.empty := colorSet_eq_empty_of_isColorless cols hcl
    rw [hempty, applyCopyModification_addColors_empty c selfAbility? origPT? selfCard?,
        colorSet_union_empty_right]
  · have hclF : cols.isColorless = false := Bool.eq_false_iff.mpr hcl
    unfold applyCopyModification
    simp only [hclF, Bool.false_eq_true, ↓reduceIte, hcopy]
    have hres := CardDef.colors_of_colorIndicator_union
      { c with colorIndicator := some (c.colors.union cols), lkiColors? := none, copyColors? := none }
      (c.colors.union cols) rfl rfl hsplit hnd rfl
    rw [hres]
    have hc : c.colors =
        match c.colorIndicator with
        | some ci => c.manaCost.colors.union ci
        | none => c.manaCost.colors :=
      CardDef.colors_of_no_overrides_single c hlki hcopy hsplit hnd
    rw [hc]
    cases c.colorIndicator with
    | none =>
      cases c.manaCost.colors with
      | mk w1 u1 b1 r1 g1 =>
        cases cols with
        | mk w2 u2 b2 r2 g2 =>
          simp [ColorSet.union]
    | some ci =>
      cases c.manaCost.colors with
      | mk w1 u1 b1 r1 g1 =>
        cases ci with
        | mk w2 u2 b2 r2 g2 =>
          cases cols with
          | mk w3 u3 b3 r3 g3 =>
            simp [ColorSet.union, Bool.or_assoc]

/-- CR 707.9b / CR 707.9d: Chaining `.addColors cols1` after `.setColors cols0` produces
`cols0.union cols1` without leaking `c.manaCost.colors` back into the copy. -/
theorem applyCopyModification_addColors_after_setColors (c : CardDef) (cols0 cols1 : ColorSet)
    (selfAbility? : Option GrantedAbility := none)
    (origPT? : Option (Int × Int) := none)
    (selfCard? : Option CardDef := none) :
    let c1 := applyCopyModification c (.setColors cols0) selfAbility? origPT? selfCard?
    let c2 := applyCopyModification c1 (.addColors cols1) selfAbility? origPT? selfCard?
    c2.colors = cols0.union cols1 := by
  intro c1 c2
  by_cases hcl : cols1.isColorless = true
  · have hempty : cols1 = ColorSet.empty := colorSet_eq_empty_of_isColorless cols1 hcl
    dsimp only [c2]
    rw [hempty, applyCopyModification_addColors_empty c1 selfAbility? origPT? selfCard?,
        colorSet_union_empty_right]
    exact applyCopyModification_setColors_colors c cols0 selfAbility? origPT? selfCard?
  · have hclF : cols1.isColorless = false := Bool.eq_false_iff.mpr hcl
    have hnd : KeywordAbility.hasDevoid c1.keywords = false :=
      applyCopyModification_setColors_strips_devoid c cols0 selfAbility? origPT? selfCard?
    have hcopy : c1.copyColors? = some cols0 :=
      (applyCopyModification_setColors_fields c cols0 selfAbility? origPT? selfCard?).2.1
    have hc2 : c2 = { c1 with copyColors? := some (cols0.union cols1), lkiColors? := none } := by
      change applyCopyModification c1 (.addColors cols1) selfAbility? origPT? selfCard? = _
      unfold applyCopyModification
      simp only [hclF, Bool.false_eq_true, ↓reduceIte, hcopy]
    rw [hc2]
    unfold CardDef.colors
    simp [hnd]

end Game

/-! ### 4. CR 105.2–105.3 / CR 202.2e–f / CR 204.2 / CR 305.7 / CR 406.3a / CR 612.1 / CR 613.1c,e,f / CR 708.2a — Layer-5 Runtime Evaluation -/

namespace Game

/-- CR 202.2 / CR 202.2e / CR 204.2: In *any* zone (battlefield, stack, hand, library, graveyard,
exile, command, ante, or outside), a face-up non-LKI object whose Layer-1 base card is non-split,
non-devoid, with no color-defining CDA and color indicator `ci`, has
`g.baseColorsL5 o = (g.baseCard o).manaCost.colors.union ci`. -/
theorem baseColorsL5_faceUp_colorIndicator_allZones (g : Game) (o : GameObject) (ci : ColorSet)
    (hlki : o.isLkiSnapshot = false)
    (hfdm : isFaceDownMasked o = false)
    (hfde : isFaceDownExiled o = false)
    (hlkiColors : (g.baseCard o).lkiColors? = none)
    (hcopy : (g.baseCard o).copyColors? = none)
    (hsplit : (g.baseCard o).splitFace = none)
    (hnd : KeywordAbility.hasDevoid (g.baseCard o).keywords = false)
    (hnoCda : ((g.baseCard o).staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false) = false)
    (hci : (g.baseCard o).colorIndicator = some ci) :
    g.baseColorsL5 o = (g.baseCard o).manaCost.colors.union ci := by
  unfold baseColorsL5
  simp only [hlki, hfdm, hfde, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hfunEq : ∀ (f : StaticAbility → Bool),
      (∀ ab, f ab = match ab with | .characteristicDefining (.setColors _) => true | _ => false) →
      (g.baseCard o).staticAbilities.any f = false := by
    intro f hf
    have hfeq : f = fun ab =>
        match ab with | .characteristicDefining (.setColors _) => true | _ => false := funext hf
    rw [hfeq]
    exact hnoCda
  rw [hfunEq _ (fun ab => by cases ab with | characteristicDefining c => cases c <;> rfl | _ => rfl)]
  simp only [Bool.not_false, ↓reduceIte]
  exact CardDef.colors_of_colorIndicator_union (g.baseCard o) ci hlkiColors hcopy hsplit hnd hci

/-- CR 204.2 / CR 202.2e: Under the conditions of `baseColorsL5_faceUp_colorIndicator_allZones`,
the object has every color denoted by its color indicator `ci` and every color in its mana cost. -/
theorem baseColorsL5_faceUp_colorIndicator_contains (g : Game) (o : GameObject) (ci : ColorSet)
    (col : Color)
    (hlki : o.isLkiSnapshot = false)
    (hfdm : isFaceDownMasked o = false)
    (hfde : isFaceDownExiled o = false)
    (hlkiColors : (g.baseCard o).lkiColors? = none)
    (hcopy : (g.baseCard o).copyColors? = none)
    (hsplit : (g.baseCard o).splitFace = none)
    (hnd : KeywordAbility.hasDevoid (g.baseCard o).keywords = false)
    (hnoCda : ((g.baseCard o).staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false) = false)
    (hci : (g.baseCard o).colorIndicator = some ci) :
    (g.baseColorsL5 o).contains col = true ↔
      (g.baseCard o).manaCost.colors.contains col = true ∨ ci.contains col = true := by
  rw [baseColorsL5_faceUp_colorIndicator_allZones g o ci hlki hfdm hfde hlkiColors hcopy hsplit
    hnd hnoCda hci, ColorSet.union_contains]
  simp

/-- CR 708.2a: A face-down permanent or spell on the battlefield or stack (`isFaceDownMasked`)
has no color (`ColorSet.empty`), hiding any printed color indicator. -/
theorem baseColorsL5_faceDownMasked_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hfdm : isFaceDownMasked o = true) :
    g.baseColorsL5 o = ColorSet.empty := by
  unfold baseColorsL5
  simp [hlki, hfdm]

/-- CR 406.3a: A face-down exiled card (`isFaceDownExiled`) has no characteristics, including no
color (`ColorSet.empty`), hiding any printed color indicator. -/
theorem baseColorsL5_faceDownExiled_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hfde : isFaceDownExiled o = true) :
    g.baseColorsL5 o = ColorSet.empty := by
  unfold baseColorsL5
  simp [hlki, hfde]

/-- CR 305.7 / CR 204.2: A Layer-4 basic-land-type-setting effect (such as *Blood Moon* turning
*Dryad Arbor* into a Mountain) strips printed rules text/abilities, NOT printed CR 204 color
indicators — `g.baseColorsL5 o` still equals `(g.baseCard o).manaCost.colors.union ci`. -/
theorem baseColorsL5_bloodMoon_preserves_colorIndicator (g : Game) (o : GameObject) (ci : ColorSet)
    (hlki : o.isLkiSnapshot = false)
    (hfdm : isFaceDownMasked o = false)
    (hfde : isFaceDownExiled o = false)
    (hbf : o.isOnBattlefield = true)
    (hstripped : (g.evalLayer4Full o).strippedRulesTextByBasicLandSet = true)
    (hlkiColors : (g.baseCard o).lkiColors? = none)
    (hcopy : (g.baseCard o).copyColors? = none)
    (hsplit : (g.baseCard o).splitFace = none)
    (hnd : KeywordAbility.hasDevoid (g.baseCard o).keywords = false)
    (hci : (g.baseCard o).colorIndicator = some ci) :
    g.baseColorsL5 o = (g.baseCard o).manaCost.colors.union ci := by
  unfold baseColorsL5
  simp only [hlki, hfdm, hfde, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hbf, hstripped,
    Bool.and_self]
  have hbc : (g.baseCard o).colors = (g.baseCard o).manaCost.colors.union ci :=
    CardDef.colors_of_colorIndicator_union (g.baseCard o) ci hlkiColors hcopy hsplit hnd hci
  split
  · exact hbc
  · exact hbc

/-- CR 604.3 / CR 613.3: When a face-up non-stripped object carries a color-defining CDA
`#[.characteristicDefining (.setColors cdaCols)]` (and no active Layer-3 text changes), the CDA
defines its Layer-5 base color, overriding both mana cost and color indicator. -/
theorem baseColorsL5_colorCda_overrides_colorIndicator (g : Game) (o : GameObject)
    (cdaCols : ColorSet)
    (hlki : o.isLkiSnapshot = false)
    (hfdm : isFaceDownMasked o = false)
    (hfde : isFaceDownExiled o = false)
    (hnoText : g.layerSummary.hasText = false)
    (hcda : (g.baseCard o).staticAbilities = #[.characteristicDefining (.setColors cdaCols)])
    (hnotStripped :
      (o.isOnBattlefield && (g.evalLayer4Full o).strippedRulesTextByBasicLandSet) = false) :
    g.baseColorsL5 o = cdaCols := by
  have htcs : g.evalLayer3 o = #[] := by
    unfold evalLayer3
    simp [hnoText]
  have hanyEq : ∀ (f : StaticAbility → Bool),
      f (.characteristicDefining (.setColors cdaCols)) = true →
      #[StaticAbility.characteristicDefining (.setColors cdaCols)].any f = true := by
    intro f hf
    rw [← Array.any_toList]
    simp [hf]
  unfold baseColorsL5
  simp only [hlki, hfdm, hfde, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hcda, hnotStripped,
    htcs]
  rw [hanyEq _ rfl]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty]
  rfl

/-- CR 707.9b / CR 707.9d / CR 613.1a,e: A face-up non-LKI object whose Layer-1 base card is
`applyCopyModification src (.setColors cols)` has `g.baseColorsL5 o = cols` regardless of `src`'s
mana cost, color indicator, Devoid, or color-defining CDAs. -/
theorem baseColorsL5_setColors_copy (g : Game) (o : GameObject) (src : CardDef) (cols : ColorSet)
    (hlki : o.isLkiSnapshot = false)
    (hfdm : isFaceDownMasked o = false)
    (hfde : isFaceDownExiled o = false)
    (hbc : g.baseCard o = applyCopyModification src (.setColors cols)) :
    g.baseColorsL5 o = cols := by
  have hstrip := applyCopyModification_setColors_strips_colorCda src cols
  have hfunEq : ∀ (f : StaticAbility → Bool),
      (∀ ab, f ab = StaticAbility.isColorDefiningCDA ab) →
      (applyCopyModification src (.setColors cols)).staticAbilities.any f = false := by
    intro f hf
    rw [funext hf]
    exact hstrip
  unfold baseColorsL5
  simp only [hlki, hfdm, hfde, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hbc]
  rw [hfunEq _ (fun ab => by cases ab with | characteristicDefining c => cases c <;> rfl | _ => rfl)]
  simp only [Bool.not_false, ↓reduceIte]
  exact applyCopyModification_setColors_colors src cols

private theorem colors_eq_baseColorsL5_noL5 (g : Game) (o : GameObject)
    (hnoCol : g.layerSummary.hasColor = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    g.colors o = g.baseColorsL5 o := by
  by_cases hlki : o.isLkiSnapshot = true
  · unfold colors evalLayer5Aux evalLayer5Step baseColorsL5
    simp [hlki]
  · have hlkiF : o.isLkiSnapshot = false := Bool.eq_false_iff.mpr hlki
    have hbfAnyFalse :
        ∀ (p : GameObject → Bool),
          (∀ src ∈ g.battlefield, p src = false) →
          g.battlefield.any p = false := by
      intro p hp
      rw [← Array.any_toList, List.any_eq_false]
      intro src hsrc
      exact Bool.eq_false_iff.mp (hp src (Array.mem_toList_iff.mp hsrc))
    have hcmdAnyFalse :
        (g.zoneObjects .command).any (fun src =>
          !src.printed.staticAbilities.isEmpty &&
            Game.isCommandActiveCard src (if g.layerSummary.hasCopy then g.baseCard src else src.printed) &&
            src.printed.staticAbilities.any staticHasColorMod) = false := by
      rw [← Array.any_toList, List.any_eq_false]
      intro src hsrc
      have hsrc' : src ∈ g.zoneObjects .command := Array.mem_toList_iff.mp hsrc
      simp [hcmdNoStat src hsrc']
    unfold colors evalLayer5Aux evalLayer5Step
    simp only [hlkiF, Bool.false_eq_true, ↓reduceIte, hnoCol]
    rw [hbfAnyFalse _ (fun src hsrc => by
      rcases hbfNoStat src hsrc with hfd | hstat
      · simp [hfd]
      · simp [hstat]), hcmdAnyFalse]
    rfl

/-- CR 202.2 / CR 202.2e / CR 204.2 / CR 613.1e: In *any* zone, whenever no Layer-5 color
continuous effect applies, a face-up non-LKI object with color indicator `ci` evaluates under
`Game.colors` to `(g.baseCard o).manaCost.colors.union ci`. -/
theorem colors_colorIndicator_allZones_noL5 (g : Game) (o : GameObject) (ci : ColorSet)
    (hlki : o.isLkiSnapshot = false)
    (hfdm : isFaceDownMasked o = false)
    (hfde : isFaceDownExiled o = false)
    (hlkiColors : (g.baseCard o).lkiColors? = none)
    (hcopy : (g.baseCard o).copyColors? = none)
    (hsplit : (g.baseCard o).splitFace = none)
    (hnd : KeywordAbility.hasDevoid (g.baseCard o).keywords = false)
    (hnoCda : ((g.baseCard o).staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false) = false)
    (hci : (g.baseCard o).colorIndicator = some ci)
    (hnoCol : g.layerSummary.hasColor = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    g.colors o = (g.baseCard o).manaCost.colors.union ci :=
  (colors_eq_baseColorsL5_noL5 g o hnoCol hbfNoStat hcmdNoStat).trans
    (baseColorsL5_faceUp_colorIndicator_allZones g o ci hlki hfdm hfde hlkiColors hcopy hsplit
      hnd hnoCda hci)

/-- CR 707.9b / CR 707.9d / CR 613.1a,e: Whenever no Layer-5 color continuous effect applies, a
face-up non-LKI object whose Layer-1 base card is `applyCopyModification src (.setColors cols)`
evaluates under `Game.colors` to `cols`. -/
theorem colors_setColors_copy_noL5 (g : Game) (o : GameObject) (src : CardDef) (cols : ColorSet)
    (hlki : o.isLkiSnapshot = false)
    (hfdm : isFaceDownMasked o = false)
    (hfde : isFaceDownExiled o = false)
    (hbc : g.baseCard o = applyCopyModification src (.setColors cols))
    (hnoCol : g.layerSummary.hasColor = false)
    (hbfNoStat : ∀ s ∈ g.battlefield,
      s.status.faceDown = true ∨
        (g.fastBaseCard g.layerSummary.hasCopy s).staticAbilities = #[])
    (hcmdNoStat : ∀ s ∈ g.zoneObjects .command, s.printed.staticAbilities = #[]) :
    g.colors o = cols :=
  (colors_eq_baseColorsL5_noL5 g o hnoCol hbfNoStat hcmdNoStat).trans
    (baseColorsL5_setColors_copy g o src cols hlki hfdm hfde hbc)

private def layerSummaryStepCi (ls : LayerSummary) (entry : EffectId × ContinuousEffect) :
    LayerSummary :=
  match entry.2 with
  | .layered sc eff _ =>
    match eff with
    | .copy _ => { ls with hasCopy := true }
    | .control _ => { ls with hasControl := true }
    | .text _ => { ls with hasText := true }
    | .setName _ => { ls with hasSetName := true }
    | .types mode _ subs _ _ remSubs _ _ _ =>
      let isBasicSet :=
        mode == .set &&
          let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
          !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
      { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet }
    | .colors .. => { ls with hasColor := true }
    | .abilities add rem =>
      let hasGrantStat := !add.staticAbilities.isEmpty
      let isRemAll := rem == .all
      let hasStat := isRemAll || hasGrantStat
      let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
      let isCw := match sc with | .creaturesWithout _ => true | _ => false
      { ls with
        hasAbilities := true
        hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
        hasStaticAbilities := ls.hasStaticAbilities || hasStat
        hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
        hasCwAbilities := ls.hasCwAbilities || isCw
        hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
        hasBasicLandSet := ls.hasBasicLandSet || hasBasic }
    | .ptSet .. | .powerSet _ | .toughnessSet _ | .ptCda .cardsInHandPower =>
      { ls with hasPtSet := true }
    | .ptModify .. | .ptCda .pumpPerArtifact =>
      { ls with hasPtModify := true }
    | .ptSwitch =>
      { ls with hasPtSwitch := true }
  | .permission _ (.colorlessGrant ..) _ =>
    { ls with hasColorlessGrant := true }
  | .gameRule (.cantHaveKeywords _ _ kws) _ =>
    if !kws.isEmpty then { ls with hasCantHaveKeywords := true } else ls
  | .gameRule (.mergedPermanent _) _ =>
    { ls with hasCopy := true }
  | _ => ls

private theorem list_forIn_yield_eq_foldl_ci {α β : Type} (xs : List α) (init : β)
    (step : β → α → β) :
    (forIn xs init (fun x b => (pure (ForInStep.yield (step b x)) : Id (ForInStep β))) : Id β) =
      pure (xs.foldl step init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    exact ih (step init x)

private theorem forIn_array_eq_foldl_id_ci {α β : Type} (xs : Array α) (init : β)
    (f : α → β → Id (ForInStep β)) (step : β → α → β)
    (hf : ∀ x b, f x b = pure (.yield (step b x))) :
    (forIn xs init f : Id β).run = xs.toList.foldl step init := by
  have hfn : f = fun x b => pure (.yield (step b x)) := by
    funext x b
    exact hf x b
  rw [hfn, ← Array.forIn_toList, list_forIn_yield_eq_foldl_ci]
  rfl

private theorem layerSummary_eq_foldl_ci (g : Game) :
    g.layerSummary = g.activeEffects.toList.foldl layerSummaryStepCi {} := by
  unfold Game.layerSummary
  cases he : g.activeEffects.isEmpty with
  | true =>
    have hsz : g.activeEffects.size = 0 := Array.isEmpty_iff_size_eq_zero.mp he
    have hempty : g.activeEffects = #[] := Array.eq_empty_of_size_eq_zero hsz
    simp [hempty]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply forIn_array_eq_foldl_id_ci
    intro ⟨_, s⟩ ls
    cases s with
    | layered sc eff d =>
      cases eff with
      | ptCda c => cases c <;> rfl
      | _ => rfl
    | permission p ps d =>
      cases ps <;> rfl
    | gameRule r d =>
      cases r with
      | cantHaveKeywords _ _ kws =>
        dsimp only [layerSummaryStepCi]
        cases (!kws.isEmpty) <;> rfl
      | _ => rfl
    | _ => rfl

private theorem layerSummary_push_nonCopyColor (g : Game) (eid : EffectId)
    (eff : ContinuousEffect)
    (hcopy : ∀ ls, (layerSummaryStepCi ls (eid, eff)).hasCopy = ls.hasCopy)
    (hcol : ∀ ls, (layerSummaryStepCi ls (eid, eff)).hasColor = ls.hasColor) :
    ({ g with activeEffects := g.activeEffects.push (eid, eff) } : Game).layerSummary.hasCopy =
      g.layerSummary.hasCopy ∧
    ({ g with activeEffects := g.activeEffects.push (eid, eff) } : Game).layerSummary.hasColor =
      g.layerSummary.hasColor := by
  have h1 := layerSummary_eq_foldl_ci g
  have h2 := layerSummary_eq_foldl_ci { g with activeEffects := g.activeEffects.push (eid, eff) }
  have hstep :
      ({ g with activeEffects := g.activeEffects.push (eid, eff) } : Game).layerSummary =
        layerSummaryStepCi g.layerSummary (eid, eff) := by
    rw [h2, h1]
    simp [Array.toList_push, List.foldl_append]
  rw [hstep]
  exact ⟨hcopy _, hcol _⟩

private theorem baseCard_eq_of_noCopy_activeEffects (g : Game) (o : GameObject)
    (eid : EffectId) (eff : ContinuousEffect)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hcopyStep : ∀ ls, (layerSummaryStepCi ls (eid, eff)).hasCopy = ls.hasCopy)
    (hcolStep : ∀ ls, (layerSummaryStepCi ls (eid, eff)).hasColor = ls.hasColor) :
    ({ g with activeEffects := g.activeEffects.push (eid, eff) } : Game).baseCard o =
      g.baseCard o := by
  have hls := layerSummary_push_nonCopyColor g eid eff hcopyStep hcolStep
  have hnoCopy' :
      ({ g with activeEffects := g.activeEffects.push (eid, eff) } : Game).layerSummary.hasCopy =
        false := hls.1.trans hnoCopy
  unfold baseCard copiableValues unmaskedCopiableValues
  simp [hnoCopy, hnoCopy']

/-- CR 612.1 / CR 613.1c / CR 204.2: Appending a Layer-3 text-changing effect (`.text tc`)
never modifies an object's printed color indicator or evaluated Layer-5 colors when the object
has no color-defining CDA and no Layer-1 copy / Layer-5 color effects exist. -/
theorem colors_colorIndicator_invariant_under_layer3_textChange (g : Game) (o : GameObject)
    (ci : ColorSet) (eid : EffectId) (sc : ObjectScope) (tc : TextChange) (dur : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hfdm : isFaceDownMasked o = false)
    (hfde : isFaceDownExiled o = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoCol : g.layerSummary.hasColor = false)
    (hlkiColors : (g.baseCard o).lkiColors? = none)
    (hcopy : (g.baseCard o).copyColors? = none)
    (hsplit : (g.baseCard o).splitFace = none)
    (hnd : KeywordAbility.hasDevoid (g.baseCard o).keywords = false)
    (hnoCda : ((g.baseCard o).staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false) = false)
    (hci : (g.baseCard o).colorIndicator = some ci)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨ (g.fastBaseCard false src).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    let g' : Game := { g with activeEffects := g.activeEffects.push (eid, .layered sc (.text tc) dur) }
    g'.colors o = (g.baseCard o).manaCost.colors.union ci := by
  intro g'
  have hls := layerSummary_push_nonCopyColor g eid (.layered sc (.text tc) dur)
    (fun _ => rfl) (fun _ => rfl)
  have hbc : g'.baseCard o = g.baseCard o :=
    baseCard_eq_of_noCopy_activeEffects g o eid (.layered sc (.text tc) dur)
      hnoCopy (fun _ => rfl) (fun _ => rfl)
  have hnoCopy' : g'.layerSummary.hasCopy = false := hls.1.trans hnoCopy
  have hnoCol' : g'.layerSummary.hasColor = false := hls.2.trans hnoCol
  have hbf' : ∀ src ∈ g'.battlefield,
      src.status.faceDown = true ∨
        (g'.fastBaseCard g'.layerSummary.hasCopy src).staticAbilities = #[] := by
    intro src hsrc
    have hfbEq : g'.fastBaseCard g'.layerSummary.hasCopy src = g.fastBaseCard false src := by
      rw [hnoCopy']
      unfold fastBaseCard baseCard copiableValues unmaskedCopiableValues
      simp [hnoCopy, hnoCopy']
    rw [hfbEq]
    exact hbfNoStat src hsrc
  have hres := colors_colorIndicator_allZones_noL5 g' o ci hlki hfdm hfde
    (by rw [hbc]; exact hlkiColors) (by rw [hbc]; exact hcopy) (by rw [hbc]; exact hsplit)
    (by rw [hbc]; exact hnd) (by rw [hbc]; exact hnoCda) (by rw [hbc]; exact hci)
    hnoCol' hbf' hcmdNoStat
  rw [hbc] at hres
  exact hres

/-- CR 613.1e–f / CR 204.2: Appending a Layer-6 ability-removal effect (such as *Dress Down* or
*Humility*, `.abilities add rem`) never removes or alters an object's CR 204 color indicator
because a color indicator is a printed characteristic rather than an ability. -/
theorem colors_colorIndicator_invariant_under_layer6_abilityRemoval (g : Game) (o : GameObject)
    (ci : ColorSet) (eid : EffectId) (sc : ObjectScope) (add : AbilitySet)
    (rem : AbilityRemoval) (dur : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hfdm : isFaceDownMasked o = false)
    (hfde : isFaceDownExiled o = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoCol : g.layerSummary.hasColor = false)
    (hlkiColors : (g.baseCard o).lkiColors? = none)
    (hcopy : (g.baseCard o).copyColors? = none)
    (hsplit : (g.baseCard o).splitFace = none)
    (hnd : KeywordAbility.hasDevoid (g.baseCard o).keywords = false)
    (hnoCda : ((g.baseCard o).staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false) = false)
    (hci : (g.baseCard o).colorIndicator = some ci)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨ (g.fastBaseCard false src).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    let g' : Game := { g with activeEffects := g.activeEffects.push (eid, .layered sc (.abilities add rem) dur) }
    g'.colors o = (g.baseCard o).manaCost.colors.union ci := by
  intro g'
  have hls := layerSummary_push_nonCopyColor g eid (.layered sc (.abilities add rem) dur)
    (fun _ => rfl) (fun _ => rfl)
  have hbc : g'.baseCard o = g.baseCard o :=
    baseCard_eq_of_noCopy_activeEffects g o eid (.layered sc (.abilities add rem) dur)
      hnoCopy (fun _ => rfl) (fun _ => rfl)
  have hnoCopy' : g'.layerSummary.hasCopy = false := hls.1.trans hnoCopy
  have hnoCol' : g'.layerSummary.hasColor = false := hls.2.trans hnoCol
  have hbf' : ∀ src ∈ g'.battlefield,
      src.status.faceDown = true ∨
        (g'.fastBaseCard g'.layerSummary.hasCopy src).staticAbilities = #[] := by
    intro src hsrc
    have hfbEq : g'.fastBaseCard g'.layerSummary.hasCopy src = g.fastBaseCard false src := by
      rw [hnoCopy']
      unfold fastBaseCard baseCard copiableValues unmaskedCopiableValues
      simp [hnoCopy, hnoCopy']
    rw [hfbEq]
    exact hbfNoStat src hsrc
  have hres := colors_colorIndicator_allZones_noL5 g' o ci hlki hfdm hfde
    (by rw [hbc]; exact hlkiColors) (by rw [hbc]; exact hcopy) (by rw [hbc]; exact hsplit)
    (by rw [hbc]; exact hnd) (by rw [hbc]; exact hnoCda) (by rw [hbc]; exact hci)
    hnoCol' hbf' hcmdNoStat
  rw [hbc] at hres
  exact hres

/-- CR 113.7a / CR 613.1e: `Game.snapshot g o` directly records `g.colors o`. -/
theorem snapshot_colors_eq_colors (g : Game) (o : GameObject) :
    (g.snapshot o).colors = g.colors o := rfl

private theorem colors_lkiEventObjectAsGameObject_ci (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.colors (lkiEventObjectAsGameObject eo prepared) = eo.colors := by
  unfold colors evalLayer5Aux evalLayer5Step lkiEventObjectAsGameObject CardDef.colors
  rfl

/-- CR 113.7a / CR 608.2h / CR 613.1e: Round-tripping any object through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves `g.colors o` identically. -/
theorem colors_lkiEventObjectAsGameObject_snapshot_eq (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    g.colors (lkiEventObjectAsGameObject (g.snapshot o) prepared) = g.colors o :=
  colors_lkiEventObjectAsGameObject_ci g (g.snapshot o) prepared

end Game

namespace ColorSetMod

/-- CR 105.3 / CR 202.2f: A Layer-5 `.set` color-changing effect replaces all previous colors
(including colors from a mana cost or color indicator), or makes the object colorless when
`newCols = ColorSet.empty`. -/
theorem apply_set_replaces_colorIndicator (cur newCols : ColorSet) :
    ColorSetMod.apply { mode := .set, colors := newCols, removeColors := ColorSet.empty } cur =
      newCols := by
  unfold ColorSetMod.apply
  cases newCols with
  | mk w u b r g =>
    simp [ColorSet.diff, ColorSet.empty]

/-- CR 105.3 / CR 202.2f: A Layer-5 `.add` color-changing effect ("in addition to its other
colors") unions `added` with the object's existing colors (including its color indicator). -/
theorem apply_add_unions_colorIndicator (cur added : ColorSet) :
    ColorSetMod.apply { mode := .add, colors := added, removeColors := ColorSet.empty } cur =
      cur.union added := by
  unfold ColorSetMod.apply
  cases cur with
  | mk w1 u1 b1 r1 g1 =>
    cases added with
    | mk w2 u2 b2 r2 g2 =>
      simp [ColorSet.union, ColorSet.diff, ColorSet.empty]

/-- CR 105.3 / CR 202.2f: Removing colors via `removeColors` diffs them from `cur`. -/
theorem apply_remove_diffs_colorIndicator (cur rem : ColorSet) :
    ColorSetMod.apply { mode := .add, colors := ColorSet.empty, removeColors := rem } cur =
      cur.diff rem := by
  unfold ColorSetMod.apply
  simp [colorSet_union_empty_right]

end ColorSetMod

/-! ### 5. CR 903.4 / CR 204.2 — Commander Color Identity Integration -/

namespace CardDef

/-- CR 903.4 / CR 204.2: Every color denoted by a card face's color indicator belongs to its
`faceColorIdentity`. -/
theorem faceColorIdentity_contains_colorIndicator (c : CardDef) (ci : ColorSet) (col : Color)
    (hci : c.colorIndicator = some ci)
    (hcol : ci.contains col = true) :
    c.faceColorIdentity.contains col = true := by
  unfold CardDef.faceColorIdentity
  simp only [hci]
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  apply colorSet_foldl_insert_contains_of_init
  apply colorSet_foldl_union_contains_of_init
  exact colorSet_union_contains_right _ _ col hcol

/-- CR 903.4 / CR 202.2: Every color of a card face's mana cost belongs to its
`faceColorIdentity`, even when the face also has a color indicator. -/
theorem faceColorIdentity_contains_manaCost (c : CardDef) (col : Color)
    (hcol : c.manaCost.colors.contains col = true) :
    c.faceColorIdentity.contains col = true := by
  unfold CardDef.faceColorIdentity
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  apply colorSet_foldl_insert_contains_of_init
  apply colorSet_foldl_union_contains_of_init
  cases hci : c.colorIndicator with
  | none => exact hcol
  | some ci => exact colorSet_union_contains_left _ _ col hcol

/-- CR 903.4 / CR 204.2: Every color denoted by a card's front-face color indicator belongs to
its combined two-face `colorIdentity`. -/
theorem colorIdentity_contains_front_colorIndicator (c : CardDef) (ci : ColorSet) (col : Color)
    (hci : c.colorIndicator = some ci)
    (hcol : ci.contains col = true) :
    c.colorIdentity.contains col = true := by
  unfold CardDef.colorIdentity
  have hf := faceColorIdentity_contains_colorIndicator c ci col hci hcol
  cases c.otherFace with
  | none => exact hf
  | some back => exact colorSet_union_contains_left _ _ col hf

/-- CR 903.4 / CR 204.2: Every color denoted by a double-faced card's back-face color indicator
(such as the CR 903.4 *Civilized Scholar // Homicidal Brute* example) belongs to its combined
`colorIdentity`. -/
theorem colorIdentity_contains_back_colorIndicator (c back : CardDef) (ci : ColorSet) (col : Color)
    (hback : c.otherFace = some back)
    (hci : back.colorIndicator = some ci)
    (hcol : ci.contains col = true) :
    c.colorIdentity.contains col = true := by
  unfold CardDef.colorIdentity
  simp only [hback]
  exact colorSet_union_contains_right _ _ col
    (faceColorIdentity_contains_colorIndicator back ci col hci hcol)

end CardDef

/-- CR 903.4 / CR 204.2: Every color denoted by a card face's color indicator belongs to
`faceFullColorIdentity`. -/
theorem faceFullColorIdentity_contains_colorIndicator (c : CardDef) (ci : ColorSet) (col : Color)
    (hci : c.colorIndicator = some ci)
    (hcol : ci.contains col = true) :
    (faceFullColorIdentity c).contains col = true :=
  (colorSetSubset_iff c.faceColorIdentity (faceFullColorIdentity c)).mp
    (faceColorIdentity_subset_faceFullColorIdentity c) col
    (CardDef.faceColorIdentity_contains_colorIndicator c ci col hci hcol)

/-- CR 903.4 / CR 204.2: Every color denoted by a card's front-face color indicator belongs to
`cardFullColorIdentity`. -/
theorem cardFullColorIdentity_contains_front_colorIndicator (c : CardDef) (ci : ColorSet) (col : Color)
    (hci : c.colorIndicator = some ci)
    (hcol : ci.contains col = true) :
    (cardFullColorIdentity c).contains col = true := by
  unfold cardFullColorIdentity
  have hf := faceFullColorIdentity_contains_colorIndicator c ci col hci hcol
  cases c.otherFace with
  | none => exact hf
  | some back => exact colorSet_union_contains_left _ _ col hf

/-- CR 903.4 / CR 204.2: Every color denoted by a double-faced card's back-face color indicator
belongs to `cardFullColorIdentity`. -/
theorem cardFullColorIdentity_contains_back_colorIndicator (c back : CardDef) (ci : ColorSet) (col : Color)
    (hback : c.otherFace = some back)
    (hci : back.colorIndicator = some ci)
    (hcol : ci.contains col = true) :
    (cardFullColorIdentity c).contains col = true := by
  unfold cardFullColorIdentity
  simp only [hback]
  exact colorSet_union_contains_right _ _ col
    (faceFullColorIdentity_contains_colorIndicator back ci col hci hcol)

end Mtg.Engine
