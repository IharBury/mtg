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

private theorem maxTs_eq_ite (a b : Nat × Nat) [Decidable (TsLe b a)] :
    maxTs a b = if TsLe b a then a else b := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  unfold maxTs
  by_cases h1 : a1 = b1
  · subst h1
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ge_iff_le]
    by_cases h2 : b2 ≤ a2
    · have hle : TsLe (a1, b2) (a1, a2) := Or.inr ⟨rfl, h2⟩
      rw [ite_eq_left h2, ite_eq_left hle]
    · have hle : ¬TsLe (a1, b2) (a1, a2) := by unfold TsLe; omega
      rw [ite_eq_right h2, ite_eq_right hle]
  · have hne : (a1 != b1) = true := bne_iff_ne.mpr h1
    simp only [hne, ↓reduceIte, gt_iff_lt]
    by_cases hgt : b1 < a1
    · have hle : TsLe (b1, b2) (a1, a2) := Or.inl hgt
      rw [ite_eq_left hgt, ite_eq_left hle]
    · have hle : ¬TsLe (b1, b2) (a1, a2) := by unfold TsLe; omega
      rw [ite_eq_right hgt, ite_eq_right hle]

private theorem tsLe_trans {a b c : Nat × Nat} (hab : TsLe a b) (hbc : TsLe b c) : TsLe a c := by
  unfold TsLe at *
  omega

private theorem tsLe_total (a b : Nat × Nat) : TsLe a b ∨ TsLe b a := by
  unfold TsLe
  omega

private theorem tsLe_antisymm {a b : Nat × Nat} (hab : TsLe a b) (hba : TsLe b a) : a = b := by
  cases a; cases b; unfold TsLe at *; simp only [Prod.mk.injEq]; omega

theorem maxTs_comm (a b : Nat × Nat) : maxTs a b = maxTs b a := by
  classical
  rw [maxTs_eq_ite a b, maxTs_eq_ite b a]
  by_cases hba : TsLe b a
  · by_cases hab : TsLe a b
    · rw [ite_eq_left hba, ite_eq_left hab]
      exact tsLe_antisymm hab hba
    · rw [ite_eq_left hba, ite_eq_right hab]
  · have hab : TsLe a b := (tsLe_total a b).resolve_right hba
    rw [ite_eq_right hba, ite_eq_left hab]

theorem maxTs_assoc (a b c : Nat × Nat) :
    maxTs (maxTs a b) c = maxTs a (maxTs b c) := by
  classical
  rw [maxTs_eq_ite a b, maxTs_eq_ite b c]
  by_cases hba : TsLe b a <;> by_cases hcb : TsLe c b
  · have hca : TsLe c a := tsLe_trans hcb hba
    rw [ite_eq_left hba, ite_eq_left hcb, maxTs_eq_ite a c, maxTs_eq_ite a b,
      ite_eq_left hca, ite_eq_left hba]
  · rw [ite_eq_left hba, ite_eq_right hcb]
  · rw [ite_eq_right hba, ite_eq_left hcb, maxTs_eq_ite b c, maxTs_eq_ite a b,
      ite_eq_left hcb, ite_eq_right hba]
  · have hab : TsLe a b := (tsLe_total a b).resolve_right hba
    have hbc : TsLe b c := (tsLe_total b c).resolve_right hcb
    have hac : TsLe a c := tsLe_trans hab hbc
    rw [ite_eq_right hba, ite_eq_right hcb, maxTs_eq_ite b c, maxTs_eq_ite a c,
      ite_eq_right hcb]
    by_cases hca : TsLe c a
    · rw [ite_eq_left hca]
      exact tsLe_antisymm hca hac
    · rw [ite_eq_right hca]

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
    (hnf : o.status.faceDownForest = false)
    (hnc : o.status.faceDownCyberman = false := by rfl)
    (hnw : o.status.faceDownWard = false)
    (hz : o.zone = .battlefield ∨ o.zone = .stack) :
    g.copiableValues o =
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) } := by
  unfold copiableValues isFaceDownMasked
  have hm : (o.status.faceDown && (o.zone == .battlefield || o.zone == .stack)) = true := by
    rcases hz with hz | hz <;> rw [hfd, hz] <;> decide
  simp [hm, hnf, hnc, hnw]

theorem copiableValues_faceDown_ward (g : Game) (o : GameObject)
    (hfd : o.status.faceDown = true)
    (hnf : o.status.faceDownForest = false)
    (hnc : o.status.faceDownCyberman = false := by rfl)
    (hw : o.status.faceDownWard = true)
    (hz : o.zone = .battlefield ∨ o.zone = .stack) :
    g.copiableValues o =
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2),
        keywords := #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] } := by
  unfold copiableValues isFaceDownMasked
  have hm : (o.status.faceDown && (o.zone == .battlefield || o.zone == .stack)) = true := by
    rcases hz with hz | hz <;> rw [hfd, hz] <;> decide
  simp [hm, hnf, hnc, hw]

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
  · dsimp only
    rw [← Array.foldl_toList, foldl_copyChain_fst, array_back?_eq_toList_getLast?]
    rfl

theorem copiableValues_faceDownExiled (g : Game) (o : GameObject)
    (hfd : o.status.faceDown = true)
    (hz : o.zone = .exile) :
    g.copiableValues o = { name := "" } := by
  unfold copiableValues isFaceDownMasked isFaceDownExiled
  rw [hfd, hz]
  rfl

theorem nonStackManaValue_faceDownExiled (g : Game) (o : GameObject)
    (hfd : o.status.faceDown = true)
    (hz : o.zone = .exile) :
    g.nonStackManaValue o = 0 := by
  unfold nonStackManaValue isFaceDownMasked isFaceDownExiled
  rw [hfd, hz]
  rfl

theorem copiableValuesWithTs_fst (g : Game) (o : GameObject) :
    (g.copiableValuesWithTs o).1 = g.copiableValues o := by
  unfold copiableValuesWithTs copiableValues
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact g.unmaskedCopiableValuesWithTs_fst o

theorem baseCardWithTs_fst (g : Game) (o : GameObject) :
    (g.baseCardWithTs o).1 = g.baseCard o := by
  unfold baseCardWithTs baseCard
  rw [← g.copiableValuesWithTs_fst o]
  cases g.copiableValuesWithTs o
  dsimp only
  split <;> rfl

end Game
end Mtg.Engine
