import Mtg.Engine.Card.CardDef
import Mtg.Engine.Proofs.Primitives

/-!
# Layer-3 Text-Change Proofs (`Mtg.Engine.Proofs.CardAstTextChange`)

Non-precompiled Tier-B kernel-checked `HasTextChange` empty-change identity laws
across all Card AST layers plus non-empty Layer-3 composition and preservation
theorems (`TextChange`, `ColorSet`, `TypeSetMod`, `ColorSetMod`).
-/

namespace Mtg.Engine

private theorem array_map_id_of {α : Type} {xs : Array α} {f : α → α}
    (hf : ∀ x, f x = x) :
    xs.map f = xs := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map]
    exact hf xs[i]


/-! ### `HasTextChange` Identity Laws & Layer-3 Composition / Preservation -/

namespace HasTextChange

theorem applyTextChanges_empty_subtype (s : CardSubtype) :
    applyTextChanges #[] s = s := rfl

theorem applyTextChanges_empty_color (c : Color) :
    applyTextChanges #[] c = c := rfl

theorem applyTextChanges_empty_colorSet (cs : ColorSet) :
    applyTextChanges #[] cs = cs := rfl

theorem applyTextChanges_empty_option {α : Type} [HasTextChange α] (x : Option α) :
    applyTextChanges #[] x = x := rfl

theorem applyTextChanges_empty_array {α : Type} [HasTextChange α] (xs : Array α) :
    applyTextChanges #[] xs = xs := rfl

theorem applyTextChanges_empty_list {α : Type} [HasTextChange α] (xs : List α) :
    applyTextChanges #[] xs = xs := rfl

theorem applyTextChanges_empty_prod {α β : Type} [HasTextChange α] [HasTextChange β] (p : α × β) :
    applyTextChanges #[] p = p := rfl

theorem applyTextChanges_empty_typeSetMod (m : TypeSetMod) :
    applyTextChanges #[] m = m := rfl

theorem applyTextChanges_empty_colorSetMod (m : ColorSetMod) :
    applyTextChanges #[] m = m := rfl

theorem applyTextChanges_empty_subtypeRef (sr : SubtypeRef) :
    applyTextChanges #[] sr = sr := rfl

theorem applyTextChanges_empty_colorRef (cr : ColorRef) :
    applyTextChanges #[] cr = cr := rfl

theorem applyTextChanges_empty_objectPred (op : ObjectPred) :
    applyTextChanges #[] op = op := rfl

theorem applyTextChanges_empty_objectFilter (of : ObjectFilter) :
    applyTextChanges #[] of = of := rfl

theorem applyTextChanges_empty_objectExpr (oe : ObjectExpr) :
    applyTextChanges #[] oe = oe := rfl

theorem applyTextChanges_empty_valueExpr (ve : ValueExpr) :
    applyTextChanges #[] ve = ve := rfl

theorem applyTextChanges_empty_playerFilter (pf : PlayerFilter) :
    applyTextChanges #[] pf = pf := rfl

theorem applyTextChanges_empty_condition (c : Condition) :
    applyTextChanges #[] c = c := rfl

theorem applyTextChanges_empty_durationExpr (d : DurationExpr) :
    applyTextChanges #[] d = d := rfl

theorem applyTextChanges_empty_costItem (ci : CostItem) :
    applyTextChanges #[] ci = ci := rfl

theorem applyTextChanges_empty_costSpec (cs : CostSpec) :
    applyTextChanges #[] cs = cs := rfl

theorem applyTextChanges_empty_additionalCostSpec (ac : AdditionalCostSpec) :
    applyTextChanges #[] ac = ac := rfl

theorem applyTextChanges_empty_alternativeCostSpec (ac : AlternativeCostSpec) :
    applyTextChanges #[] ac = ac := rfl

theorem applyTextChanges_empty_keywordAbility (kw : KeywordAbility) :
    applyTextChanges #[] kw = kw := rfl

theorem applyTextChanges_empty_targetDomain (td : TargetDomain) :
    applyTextChanges #[] td = td := rfl

theorem applyTextChanges_empty_targetSlot (sl : TargetSlot) :
    applyTextChanges #[] sl = sl := rfl

theorem applyTextChanges_empty_targetSpec (ts : TargetSpec) :
    applyTextChanges #[] ts = ts := rfl

theorem applyTextChanges_empty_triggerPattern (tp : TriggerPattern) :
    applyTextChanges #[] tp = tp := rfl

theorem applyTextChanges_empty_ruleModification (rm : RuleModification) :
    applyTextChanges #[] rm = rm := rfl

theorem applyTextChanges_empty_instruction (instr : Instruction) :
    applyTextChanges #[] instr = instr := rfl

theorem applyTextChanges_empty_effect (eff : Effect) :
    applyTextChanges #[] eff = eff := rfl

theorem applyTextChanges_empty_activatedAbility (ab : ActivatedAbility) :
    applyTextChanges #[] ab = ab := rfl

theorem applyTextChanges_empty_triggeredAbility (ab : TriggeredAbility) :
    applyTextChanges #[] ab = ab := rfl

theorem applyTextChanges_empty_continuousModification (cm : ContinuousModification) :
    applyTextChanges #[] cm = cm := rfl

theorem applyTextChanges_empty_staticAbility (sa : StaticAbility) :
    applyTextChanges #[] sa = sa := rfl

theorem applyTextChanges_empty_spellAbility (sa : SpellAbility) :
    applyTextChanges #[] sa = sa := rfl

theorem applyTextChanges_empty_staticManaSpentInterest (i : StaticManaSpentInterest) :
    StaticManaSpentInterest.applyTextChanges #[] i = i := rfl

end HasTextChange

namespace TextChange

private def stepColor (cur : Color) : TextChange → Color
  | .replaceColorWord fromC toC => if cur == fromC then toC else cur
  | .replaceCreatureType _ _ => cur

private def stepSubtype (cur : CardSubtype) : TextChange → CardSubtype
  | .replaceCreatureType fromSub toSub => if cur == fromSub then toSub else cur
  | .replaceColorWord _ _ => cur

private theorem applyColor_eq_foldl (tcs : Array TextChange) (c : Color) :
    applyColor tcs c = tcs.foldl stepColor c := by
  unfold applyColor HasTextChange.applyTextChanges instHasTextChangeColor
  dsimp only
  split
  · rename_i hemp
    have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs; rfl
  · rfl

private theorem applySubtype_eq_foldl (tcs : Array TextChange) (s : CardSubtype) :
    applySubtype tcs s = tcs.foldl stepSubtype s := by
  unfold applySubtype HasTextChange.applyTextChanges instHasTextChangeCardSubtype
  dsimp only
  split
  · rename_i hemp
    have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs; rfl
  · rfl

theorem applyColor_empty (c : Color) : applyColor #[] c = c := rfl

theorem applyColor_append (a b : Array TextChange) (c : Color) :
    applyColor (a ++ b) c = applyColor b (applyColor a c) := by
  simp only [applyColor_eq_foldl, ← Array.foldl_toList, Array.toList_append, List.foldl_append]

theorem applyColor_replaceColorWord_hit (fromC toC : Color) :
    applyColor #[.replaceColorWord fromC toC] fromC = toC := by
  cases fromC <;> rfl

theorem applyColor_replaceColorWord_miss (fromC toC c : Color) (hne : c ≠ fromC) :
    applyColor #[.replaceColorWord fromC toC] c = c := by
  cases fromC <;> cases c <;> first | exact False.elim (hne rfl) | rfl

theorem applyColor_replaceCreatureType (fromSub toSub : CardSubtype) (c : Color) :
    applyColor #[.replaceCreatureType fromSub toSub] c = c := rfl

theorem applySubtype_empty (s : CardSubtype) : applySubtype #[] s = s := rfl

theorem applySubtype_append (a b : Array TextChange) (s : CardSubtype) :
    applySubtype (a ++ b) s = applySubtype b (applySubtype a s) := by
  simp only [applySubtype_eq_foldl, ← Array.foldl_toList, Array.toList_append, List.foldl_append]

private theorem cardSubtype_beq_self (s : CardSubtype) : (s == s) = true := by
  cases s with
  | mk id => show (id == id) = true; exact beq_self_eq_true id

private theorem cardSubtype_beq_false_of_ne {a b : CardSubtype} (h : a ≠ b) : (a == b) = false := by
  cases a with
  | mk id1 =>
    cases b with
    | mk id2 =>
      show (id1 == id2) = false
      exact beq_false_of_ne (fun heq => h (congrArg CardSubtype.mk heq))

theorem applySubtype_replaceCreatureType_hit (fromSub toSub : CardSubtype) :
    applySubtype #[.replaceCreatureType fromSub toSub] fromSub = toSub := by
  simp [applySubtype_eq_foldl, stepSubtype, cardSubtype_beq_self]

theorem applySubtype_replaceCreatureType_miss (fromSub toSub s : CardSubtype) (hne : s ≠ fromSub) :
    applySubtype #[.replaceCreatureType fromSub toSub] s = s := by
  have hbeq : (s == fromSub) = false := cardSubtype_beq_false_of_ne hne
  simp [applySubtype_eq_foldl, stepSubtype, hbeq]

theorem applySubtype_replaceColorWord (fromC toC : Color) (s : CardSubtype) :
    applySubtype #[.replaceColorWord fromC toC] s = s := rfl

end TextChange

namespace ColorSet

private theorem insert_contains (s : ColorSet) (x c : Color) :
    (s.insert x).contains c = (s.contains c || (x == c)) := by
  cases x <;> cases c <;> simp [ColorSet.insert, ColorSet.contains]

private theorem foldl_insert_contains (xs : List Color) (init : ColorSet) (c : Color) :
    (xs.foldl ColorSet.insert init).contains c = (init.contains c || xs.any (· == c)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.any_cons, ih, insert_contains, Bool.or_assoc]

theorem ofList_contains (xs : List Color) (c : Color) :
    (ColorSet.ofList xs).contains c = xs.any (· == c) := by
  unfold ColorSet.ofList
  rw [foldl_insert_contains]
  cases c <;> rfl

theorem toList_mem_iff (s : ColorSet) (c : Color) :
    c ∈ s.toList ↔ s.contains c = true := by
  simp only [ColorSet.toList, List.mem_filter, Color.all_complete, true_and]

private theorem ext_contains {a b : ColorSet} (h : ∀ c, a.contains c = b.contains c) : a = b := by
  cases a; cases b
  have hw := h .white
  have hu := h .blue
  have hb := h .black
  have hr := h .red
  have hg := h .green
  simp only [ColorSet.contains] at hw hu hb hr hg
  subst hw; subst hu; subst hb; subst hr; subst hg; rfl

theorem applyTextChanges_contains (tcs : Array TextChange) (cs : ColorSet) (c : Color) :
    (HasTextChange.applyTextChanges tcs cs).contains c = true ↔
      ∃ c0, cs.contains c0 = true ∧ TextChange.applyColor tcs c0 = c := by
  change (if tcs.isEmpty || cs.isColorless then cs
    else ColorSet.ofList (cs.toList.map (TextChange.applyColor tcs))).contains c = true ↔ _
  split
  · rename_i hcond
    rcases Bool.or_eq_true _ _ |>.mp hcond with hemp | hcl
    · have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
      subst htcs
      constructor
      · intro hc; exact ⟨c, hc, rfl⟩
      · rintro ⟨c0, hc0, rfl⟩; exact hc0
    · have hzero : cs.count = 0 := (ColorSet.isColorless_iff_count_zero cs).mp hcl
      have hnone : ∀ x, cs.contains x = false := by
        cases cs with
        | mk w u b r g =>
          cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
            simp [ColorSet.count] at hzero <;> intro x <;> cases x <;> rfl
      simp [hnone]
  · rw [ofList_contains, List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hxc⟩
      rcases List.mem_map.mp hx with ⟨c0, hc0, rfl⟩
      exact ⟨c0, (toList_mem_iff cs c0).mp hc0, beq_iff_eq.mp hxc⟩
    · rintro ⟨c0, hc0, rfl⟩
      exact ⟨TextChange.applyColor tcs c0,
        List.mem_map.mpr ⟨c0, (toList_mem_iff cs c0).mpr hc0, rfl⟩, beq_self_eq_true _⟩

theorem applyTextChanges_append (a b : Array TextChange) (cs : ColorSet) :
    HasTextChange.applyTextChanges (a ++ b) cs =
      HasTextChange.applyTextChanges b (HasTextChange.applyTextChanges a cs) := by
  apply ext_contains
  intro c
  apply Bool.eq_iff_iff.mpr
  rw [applyTextChanges_contains, applyTextChanges_contains]
  constructor
  · rintro ⟨c0, hc0, heq⟩
    refine ⟨TextChange.applyColor a c0, (applyTextChanges_contains a cs _).mpr ⟨c0, hc0, rfl⟩, ?_⟩
    rw [← TextChange.applyColor_append, heq]
  · rintro ⟨c1, hc1, rfl⟩
    rcases (applyTextChanges_contains a cs c1).mp hc1 with ⟨c0, hc0, rfl⟩
    exact ⟨c0, hc0, TextChange.applyColor_append a b c0⟩

end ColorSet

namespace TypeSetMod

theorem apply_empty_add (ts : Array CardType) (subs : Array CardSubtype) (sups : Array Supertype) :
    ({ mode := .add } : TypeSetMod).apply ts subs sups = (ts, subs, sups) := by
  simp [TypeSetMod.apply]
  exact ⟨rfl, rfl⟩

theorem applyTextChanges_append (a b : Array TextChange) (m : TypeSetMod) :
    HasTextChange.applyTextChanges (a ++ b) m =
      HasTextChange.applyTextChanges b (HasTextChange.applyTextChanges a m) := by
  have harr : ∀ (xs : Array CardSubtype),
      HasTextChange.applyTextChanges (a ++ b) xs =
        HasTextChange.applyTextChanges b (HasTextChange.applyTextChanges a xs) := by
    intro xs
    have hmap : ∀ (tcs : Array TextChange) (ys : Array CardSubtype),
        HasTextChange.applyTextChanges tcs ys = ys.map (TextChange.applySubtype tcs) := by
      intro tcs ys
      change (if tcs.isEmpty || ys.isEmpty then ys else ys.map (TextChange.applySubtype tcs)) = _
      split
      · rename_i hcond
        rcases Bool.or_eq_true _ _ |>.mp hcond with hemp | hys
        · have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
          subst htcs
          exact (array_map_id_of (fun _ => rfl)).symm
        · have hys' : ys = #[] := Array.isEmpty_iff.mp hys
          subst hys'; simp
      · rfl
    rw [hmap, hmap, hmap]
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hi : i < xs.size := by simpa using hi1
      simp only [Array.getElem_map]
      exact TextChange.applySubtype_append a b xs[i]
  have hm : ∀ (tcs : Array TextChange) (x : TypeSetMod),
      HasTextChange.applyTextChanges tcs x =
        { x with
          subtypes := HasTextChange.applyTextChanges tcs x.subtypes
          removeSubtypes := HasTextChange.applyTextChanges tcs x.removeSubtypes } := by
    intro tcs x
    change (if tcs.isEmpty then x else _) = _
    split
    · rename_i hemp
      have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
      subst htcs; cases x; rfl
    · rfl
  rw [hm, hm, hm, harr, harr]

end TypeSetMod

namespace ColorSetMod

theorem apply_set (colors removeColors cur : ColorSet) :
    ({ mode := .set, colors, removeColors } : ColorSetMod).apply cur =
      ColorSet.diff colors removeColors := rfl

theorem apply_empty_add (cur : ColorSet) :
    ({ mode := .add } : ColorSetMod).apply cur = cur := by
  cases cur with
  | mk w u b r g =>
    simp [ColorSetMod.apply, ColorSet.union, ColorSet.diff, ColorSet.empty]

theorem apply_contains (m : ColorSetMod) (cur : ColorSet) (c : Color) :
    (m.apply cur).contains c =
      ((match m.mode with
        | .set => m.colors.contains c
        | .add | .addDedup => cur.contains c || m.colors.contains c
        | .setAndKeepNoncreatureSubtypes | .setKeepCorrelatedNoncreature => cur.contains c) && !m.removeColors.contains c) := by
  unfold ColorSetMod.apply
  rw [ColorSet.diff_contains]
  cases m.mode <;> simp [ColorSet.union_contains]

theorem applyTextChanges_append (a b : Array TextChange) (m : ColorSetMod) :
    HasTextChange.applyTextChanges (a ++ b) m =
      HasTextChange.applyTextChanges b (HasTextChange.applyTextChanges a m) := by
  have hm : ∀ (tcs : Array TextChange) (x : ColorSetMod),
      HasTextChange.applyTextChanges tcs x =
        { x with
          colors := HasTextChange.applyTextChanges tcs x.colors
          removeColors := HasTextChange.applyTextChanges tcs x.removeColors } := by
    intro tcs x
    change (if tcs.isEmpty then x else _) = _
    split
    · rename_i hemp
      have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
      subst htcs; cases x; rfl
    · rfl
  rw [hm, hm, hm, ColorSet.applyTextChanges_append, ColorSet.applyTextChanges_append]

end ColorSetMod

end Mtg.Engine
