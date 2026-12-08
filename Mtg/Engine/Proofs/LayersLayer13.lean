import Mtg.Engine.Game.Layers.Layer13

/-!
# CR 613.7 Timestamps & Layer 1–3 Copiable-Value Proofs (`Mtg.Engine.Proofs.LayersLayer13`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for:
- CR 613.7 timestamp combinator `maxTs` (`TsLe`, `maxTs_comm`, `maxTs_assoc`,
  `maxTs_le_left`, `maxTs_le_right`, `maxTs_idem`)
- Layer 1 & 3 copiable values (`copiableValues_faceDown`, `unmaskedCopiableValues_lki`,
  `unmaskedCopiableValuesWithTs_fst`, `copiableValuesWithTs_fst`, `baseCardWithTs_fst`).
-/

namespace Mtg.Engine
namespace Game

/-! ### CR 613.7 Timestamps (`State/Queries.lean`) -/

/-- Lexicographic order `≤` on CR 613.7 `(tier, sub)` timestamps. -/
def TsLe (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

theorem maxTs_comm (a b : Nat × Nat) : maxTs a b = maxTs b a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  unfold maxTs
  by_cases h1 : a1 = b1
  · subst h1
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ge_iff_le]
    by_cases h2 : a2 = b2
    · subst h2; simp
    · split <;> split <;> first | rfl | omega
  · have hne1 : (a1 != b1) = true := bne_iff_ne.mpr h1
    have hne2 : (b1 != a1) = true := bne_iff_ne.mpr (Ne.symm h1)
    simp only [hne1, hne2, ↓reduceIte, gt_iff_lt]
    split <;> split <;> first | rfl | omega

theorem maxTs_assoc (a b c : Nat × Nat) :
    maxTs (maxTs a b) c = maxTs a (maxTs b c) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  unfold maxTs
  simp only [bne_iff_ne, gt_iff_lt, ge_iff_le]
  repeat (first | rfl | split | (exfalso; omega) | (congr 1 <;> omega))

theorem maxTs_le_left (a b : Nat × Nat) : TsLe a (maxTs a b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  unfold maxTs TsLe
  simp only [bne_iff_ne, gt_iff_lt, ge_iff_le]
  split
  · split
    · exact Or.inr ⟨rfl, Nat.le_refl _⟩
    · exact Or.inl (by omega)
  · split
    · exact Or.inr ⟨rfl, Nat.le_refl _⟩
    · exact Or.inr ⟨by omega, by omega⟩

theorem maxTs_le_right (a b : Nat × Nat) : TsLe b (maxTs a b) := by
  rw [maxTs_comm]
  exact maxTs_le_left b a

theorem maxTs_idem (a : Nat × Nat) : maxTs a a = a := by
  cases a with | mk a1 a2 =>
  unfold maxTs
  simp

/-! ### Layer 1 & 3 Copiable Values (`Layers/Layer13.lean`) -/

theorem copiableValues_faceDown (g : Game) (o : GameObject)
    (hfd : o.status.faceDown = true)
    (hz : o.zone = .battlefield ∨ o.zone = .stack) :
    g.copiableValues o =
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) } := by
  unfold copiableValues isFaceDownMasked
  have hm : (o.status.faceDown && (o.zone == .battlefield || o.zone == .stack)) = true := by
    rcases hz with hz | hz <;> rw [hfd, hz] <;> decide
  simp [hm]

theorem unmaskedCopiableValues_lki (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.unmaskedCopiableValues o = o.printed := by
  unfold unmaskedCopiableValues
  simp [hlki]

private theorem foldl_copyChain_fst (xs : List (EffectId × CardDef × (Nat × Nat)))
    (init : CardDef) (ts0 : Nat × Nat) :
    (xs.foldl (fun (_, curTs) (_, card, ts) => (card, maxTs curTs ts)) (init, ts0)).1 =
      match xs.getLast? with
      | some (_, card, _) => card
      | none => init := by
  induction xs generalizing init ts0 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨eid, card, ts⟩
    simp only [List.foldl_cons, ih]
    cases tl with
    | nil => rfl
    | cons hd2 tl2 =>
      simp only [List.getLast?_cons_cons]
      cases hgl : (hd2 :: tl2).getLast? with
      | none =>
        have hne : (hd2 :: tl2).getLast? ≠ none := by simp
        exact absurd hgl hne
      | some x => rfl

private theorem array_back?_eq_toList_getLast? {α : Type} (xs : Array α) :
    xs.back? = xs.toList.getLast? := by
  cases xs with
  | mk l =>
    simp [Array.back?, List.getLast?_eq_getElem?]

theorem unmaskedCopiableValuesWithTs_fst (g : Game) (o : GameObject) :
    (g.unmaskedCopiableValuesWithTs o).1 = g.unmaskedCopiableValues o := by
  unfold unmaskedCopiableValuesWithTs unmaskedCopiableValues
  split
  · rfl
  · rw [← Array.foldl_toList, foldl_copyChain_fst, array_back?_eq_toList_getLast?]
    split <;> simp [*]

theorem copiableValuesWithTs_fst (g : Game) (o : GameObject) :
    (g.copiableValuesWithTs o).1 = g.copiableValues o := by
  unfold copiableValuesWithTs copiableValues
  split
  · rfl
  · split
    · rfl
    · exact g.unmaskedCopiableValuesWithTs_fst o

theorem baseCardWithTs_fst (g : Game) (o : GameObject) :
    (g.baseCardWithTs o).1 = g.baseCard o :=
  g.copiableValuesWithTs_fst o

end Game
end Mtg.Engine
