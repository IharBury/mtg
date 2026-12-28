import Mtg.Engine.Mana

/-!
# `ManaUnit`, `ManaPool` & `ManaOutput` Contract Proofs (`Mtg.Engine.Proofs.ManaPool`)

Non-precompiled Tier-B kernel-checked post-condition suite for `ManaUnit`,
`ManaPool` conservation & coverage (`spendPriorityTier_isSome_iff`,
`total_*`, `spendOneUnit?_sound`, `spendAnyUnit?_sound`, `spendOneOfColors?_sound`,
`payUnits?_conservation`, `pay?_eq_map_fst`, `canPay_iff_pay?_isSome`,
`coveredMana_le_manaValue`), and `ManaOutput` (`allows_of_mem_allChoices*`).
Imports only `Mtg.Engine.Mana` and elaborates in parallel with
`Mtg.Engine.Proofs.ManaCost`.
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

/-! ### Shared List/Array Summation Helpers -/

private def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: rest => f x + listSum f rest

private theorem listSum_append {α : Type} (f : α → Nat) (xs ys : List α) :
    listSum f (xs ++ ys) = listSum f xs + listSum f ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [List.cons_append, listSum, ih]
    omega

private theorem listSum_map {α β : Type} (f : β → Nat) (g : α → β) (xs : List α) :
    listSum f (xs.map g) = listSum (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listSum, ih]

private theorem listSum_congr {α : Type} {f g : α → Nat} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : listSum f xs = listSum g xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSum, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem listSum_set {α : Type} (f : α → Nat) (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    listSum f (xs.set i v) + f xs[i] = listSum f xs + f v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, listSum]
      omega
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      simp only [List.set_cons_succ, List.getElem_cons_succ, listSum]
      have hsub := ih i' hi'
      omega

private theorem listSum_take_drop {α : Type} (f : α → Nat) (xs : List α) (i : Nat)
    (hi : i < xs.length) :
    listSum f xs = listSum f (xs.take i) + f xs[i] + listSum f (xs.drop (i + 1)) := by
  have hdecomp : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hsum := congrArg (listSum f) hdecomp
  simp only [listSum_append, listSum] at hsum
  omega

private theorem list_foldl_congr {α β : Type} {f : β → α → β} (g : β → α → β)
    (xs : List α) (init : β) (h : ∀ acc x, f acc x = g acc x) :
    xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, h]
    exact ih (g init x)

private theorem list_any_congr {α : Type} {f : α → Bool} (g : α → Bool) (xs : List α)
    (h : ∀ x, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.any_cons, h, ih]

private theorem foldl_add_eq_listSum {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + listSum f xs := by
  induction xs generalizing init with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [List.foldl_cons, listSum, ih]
    omega

namespace ManaCost

private def symbolManaValue : ManaSymbol → Nat
  | .generic n => n
  | .colored _ => 1
  | .colorless => 1
  | .hybrid _ _ => 1
  | .colorlessHybrid _ => 1
  | .twobrid _ => 2
  | .phyrexian _ => 1
  | .hybridPhyrexian _ _ => 1
  | .phyrexianColorless => 1
  | .snow => 1
  | .landDrop => 0
  | .legendary => 1
  | .x => 0

private theorem manaValue_eq_listSum (c : ManaCost) :
    c.manaValue = listSum symbolManaValue c.symbols.toList := by
  unfold manaValue
  rw [← Array.foldl_toList,
    list_foldl_congr (fun acc s => acc + symbolManaValue s) c.symbols.toList 0
      (fun acc s => by cases s <;> simp [symbolManaValue]),
    foldl_add_eq_listSum, Nat.zero_add]

end ManaCost

/-! ### `ManaUnit` -/

namespace ManaUnit

theorem spendPriorityTier_isSome_iff (u : ManaUnit) (spend : ManaSpend) :
    (u.spendPriorityTier spend).isSome = true ↔
      spend.allowsManaType u.mana = true ∧
        ∀ r, u.restriction = some r → r.allows spend = true := by
  unfold spendPriorityTier
  cases hallow : spend.allowsManaType u.mana with
  | false =>
    simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hrestr : u.restriction with
    | none =>
      dsimp only
      constructor
      · intro _ _ hr; cases hr
      · intro _
        split
        · rfl
        · split
          · rfl
          · split <;> rfl
    | some r =>
      dsimp only
      cases hallows : r.allows spend with
      | false =>
        simp [hallows]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro _ r' hr'
          cases hr'
          exact hallows
        · intro _
          split <;> rfl

end ManaUnit

/-! ### `ManaPool` -/

namespace ManaPool

theorem total_empty : ManaPool.empty.total = 0 := rfl

theorem isEmpty_iff_total_zero (p : ManaPool) :
    p.isEmpty = true ↔ p.total = 0 := by
  simp [isEmpty, total, Array.isEmpty]

theorem total_addUnit (p : ManaPool) (u : ManaUnit) :
    (p.addUnit u).total = p.total + 1 := by
  simp [addUnit, total]

theorem total_addUnits (p : ManaPool) (units : Array ManaUnit) :
    (p.addUnits units).total = p.total + units.size := by
  unfold addUnits
  rw [← Array.foldl_toList, ← Array.length_toList]
  have h : ∀ (xs : List ManaUnit) (acc : ManaPool),
      (xs.foldl addUnit acc).total = acc.total + xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons u rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, ih, total_addUnit]
      omega
  exact h units.toList p

theorem total_add (p : ManaPool) (t : ManaType) (n : Nat)
    (restriction : Option ManaSpendRestriction) (source : Option ObjectId)
    (fromTreasure : Bool) (riders : Array SpellRiderSpec) :
    (p.add t n restriction source fromTreasure riders).total = p.total + n := by
  unfold add
  rw [total_addUnits, Array.size_replicate]

private theorem eraseFirst?_spec {α : Type} (xs : Array α) (pred : α → Bool)
    (ys : Array α) (x : α) (h : eraseFirst? xs pred = some (ys, x)) :
    pred x = true ∧ ys.size + 1 = xs.size := by
  unfold eraseFirst? at h
  split at h
  · next i hf =>
    cases h
    have hspec := Array.findIdx?_eq_some_iff_getElem.mp hf
    rcases hspec with ⟨hi, hpred, _⟩
    refine ⟨hpred, ?_⟩
    rw [Array.size_eraseIdx]
    omega
  · cases h

private theorem option_orElse_eq_some {α : Type} {a b : Option α} {x : α}
    (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with
  | none => exact Or.inr h
  | some v =>
    change some v = some x at h
    exact Or.inl h

private theorem tierPred_imp_spendPriorityTier (u : ManaUnit) (spend : ManaSpend)
    (hallow : spend.allowsManaType u.mana = true)
    (h : (u.restriction == some .cantPayGeneric && !spend.forGeneric) = true ∨
         (match u.restriction with | some r => r.isNarrow && r.allows spend | none => false) = true ∨
         (match u.restriction with | some r => !r.isNarrow && r.allows spend | none => false) = true ∨
         (u.restriction.isNone && (spend.spell || u.riders.contains .copySpellOrAbility) && !u.riders.isEmpty) = true ∨
         (u.restriction.isNone && u.fromTreasure) = true ∨
         (u.restriction.isNone && u.riders.isEmpty) = true ∨
         u.restriction.isNone = true) :
    (u.spendPriorityTier spend).isSome = true := by
  rw [ManaUnit.spendPriorityTier_isSome_iff]
  refine ⟨hallow, ?_⟩
  intro r hr
  rw [hr] at h
  simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, or_false] at h
  rcases h with h0 | h1 | h2
  · have ⟨heq, hfg⟩ := Bool.and_eq_true_iff.mp h0
    cases r with
    | cantPayGeneric => simpa [ManaSpendRestriction.allows] using hfg
    | _ => cases heq
  · exact (Bool.and_eq_true_iff.mp h1).2
  · exact (Bool.and_eq_true_iff.mp h2).2

private theorem abilityPred_satisfies_forGeneric (p : ManaAbilityPred) (spend : ManaSpend) :
    p.satisfies { spend with forGeneric := true } = p.satisfies spend := by
  induction p with
  | or a b iha ihb => simp only [ManaAbilityPred.satisfies, iha, ihb]
  | _ => rfl

private theorem spendPriorityTier_forGeneric_imp (u : ManaUnit) (spend : ManaSpend)
    (h : (u.spendPriorityTier { spend with forGeneric := true }).isSome = true) :
    (u.spendPriorityTier spend).isSome = true := by
  rw [ManaUnit.spendPriorityTier_isSome_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  intro r hr
  have hfg := h.2 r hr
  cases r with
  | cantPayGeneric => simp [ManaSpendRestriction.allows] at hfg
  | onlyForAbilities ab =>
    simpa [ManaSpendRestriction.allows, abilityPred_satisfies_forGeneric] using hfg
  | onlyForSpellsOrAbilities sp ab rs =>
    simpa [ManaSpendRestriction.allows, abilityPred_satisfies_forGeneric] using hfg
  | _ => exact hfg

private theorem spendOneUnit?_take_sound (p : ManaPool) (t : ManaType) (pred : ManaUnit → Bool)
    (p' : ManaPool) (u : ManaUnit)
    (h : (eraseFirst? p.units (fun u => u.mana == t && pred u)).map
      (fun (us, u) => ({ units := us }, u)) = some (p', u)) :
    u.mana = t ∧ pred u = true ∧ p'.total + 1 = p.total := by
  rw [Option.map_eq_some_iff] at h
  rcases h with ⟨⟨us, u'⟩, herase, hEq⟩
  cases hEq
  have hspec := eraseFirst?_spec p.units _ us u herase
  have hpred := Bool.and_eq_true_iff.mp hspec.1
  exact ⟨eq_of_beq hpred.1, hpred.2, hspec.2⟩

theorem spendOneUnit?_sound (p : ManaPool) (t : ManaType) (spend : ManaSpend)
    (p' : ManaPool) (u : ManaUnit)
    (h : p.spendOneUnit? t spend = some (p', u)) :
    u.mana = t ∧ (u.spendPriorityTier spend).isSome = true ∧ p'.total + 1 = p.total := by
  unfold spendOneUnit? at h
  cases hallow : spend.allowsManaType t with
  | false => simp [hallow] at h
  | true =>
    simp only [hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rcases option_orElse_eq_some h with h0 | hrest
    · rcases spendOneUnit?_take_sound p t _ p' u h0 with ⟨hm, hp, htot⟩
      exact ⟨hm, tierPred_imp_spendPriorityTier u spend (hm ▸ hallow) (Or.inl hp), htot⟩
    · rcases option_orElse_eq_some hrest with h1 | hrest
      · rcases spendOneUnit?_take_sound p t _ p' u h1 with ⟨hm, hp, htot⟩
        exact ⟨hm, tierPred_imp_spendPriorityTier u spend (hm ▸ hallow) (Or.inr (Or.inl hp)), htot⟩
      · rcases option_orElse_eq_some hrest with h2 | hrest
        · rcases spendOneUnit?_take_sound p t _ p' u h2 with ⟨hm, hp, htot⟩
          exact ⟨hm, tierPred_imp_spendPriorityTier u spend (hm ▸ hallow) (Or.inr (Or.inr (Or.inl hp))), htot⟩
        · rcases option_orElse_eq_some hrest with h3 | hrest
          · rcases spendOneUnit?_take_sound p t _ p' u h3 with ⟨hm, hp, htot⟩
            exact ⟨hm, tierPred_imp_spendPriorityTier u spend (hm ▸ hallow) (Or.inr (Or.inr (Or.inr (Or.inl hp)))), htot⟩
          · rcases option_orElse_eq_some hrest with h4 | hrest
            · rcases spendOneUnit?_take_sound p t _ p' u h4 with ⟨hm, hp, htot⟩
              exact ⟨hm, tierPred_imp_spendPriorityTier u spend (hm ▸ hallow) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))), htot⟩
            · rcases option_orElse_eq_some hrest with h5 | h6
              · rcases spendOneUnit?_take_sound p t _ p' u h5 with ⟨hm, hp, htot⟩
                exact ⟨hm, tierPred_imp_spendPriorityTier u spend (hm ▸ hallow) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))), htot⟩
              · rcases spendOneUnit?_take_sound p t _ p' u h6 with ⟨hm, hp, htot⟩
                exact ⟨hm, tierPred_imp_spendPriorityTier u spend (hm ▸ hallow) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))), htot⟩

private theorem spendAnyUnit?_takeFirst_sound (p : ManaPool) (spend : ManaSpend) (order : List ManaType)
    (pred : ManaUnit → Bool) (p' : ManaPool) (u : ManaUnit)
    (h : order.findSome? (fun t =>
      if !spend.allowsManaType t then none
      else (eraseFirst? p.units (fun u => u.mana == t && pred u)).map
        (fun (us, u) => ({ units := us }, u))) = some (p', u)) :
    spend.allowsManaType u.mana = true ∧ pred u = true ∧ p'.total + 1 = p.total := by
  have ⟨t, _, ht⟩ := List.exists_of_findSome?_eq_some h
  cases hallow : spend.allowsManaType t with
  | false => simp [hallow] at ht
  | true =>
    simp only [hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht
    rcases spendOneUnit?_take_sound p t pred p' u ht with ⟨hm, hp, htot⟩
    exact ⟨hm ▸ hallow, hp, htot⟩

theorem spendAnyUnit?_sound (p : ManaPool) (spend : ManaSpend)
    (p' : ManaPool) (u : ManaUnit)
    (h : p.spendAnyUnit? spend = some (p', u)) :
    (u.spendPriorityTier spend).isSome = true ∧ p'.total + 1 = p.total := by
  unfold spendAnyUnit? at h
  dsimp only at h
  rcases option_orElse_eq_some h with h0 | hrest
  · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h0 with ⟨ha, hp, htot⟩
    exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inl hp), htot⟩
  · rcases option_orElse_eq_some hrest with h1 | hrest
    · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h1 with ⟨ha, hp, htot⟩
      exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inl hp)), htot⟩
    · rcases option_orElse_eq_some hrest with h2 | hrest
      · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h2 with ⟨ha, hp, htot⟩
        exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inl hp))), htot⟩
      · rcases option_orElse_eq_some hrest with h3 | hrest
        · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h3 with ⟨ha, hp, htot⟩
          exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inl hp)))), htot⟩
        · rcases option_orElse_eq_some hrest with h4 | hrest
          · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h4 with ⟨ha, hp, htot⟩
            exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))), htot⟩
          · rcases option_orElse_eq_some hrest with h5 | h6
            · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h5 with ⟨ha, hp, htot⟩
              exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))), htot⟩
            · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h6 with ⟨ha, hp, htot⟩
              exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))), htot⟩

theorem spendOneOfColors?_sound (p : ManaPool) (cs : ColorSet) (spend : ManaSpend)
    (p' : ManaPool) (u : ManaUnit)
    (h : p.spendOneOfColors? cs spend = some (p', u)) :
    (u.spendPriorityTier spend).isSome = true ∧ p'.total + 1 = p.total := by
  unfold spendOneOfColors? at h
  dsimp only at h
  rcases option_orElse_eq_some h with h0 | hrest
  · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h0 with ⟨ha, hp, htot⟩
    exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inl hp), htot⟩
  · rcases option_orElse_eq_some hrest with h1 | hrest
    · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h1 with ⟨ha, hp, htot⟩
      exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inl hp)), htot⟩
    · rcases option_orElse_eq_some hrest with h2 | hrest
      · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h2 with ⟨ha, hp, htot⟩
        exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inl hp))), htot⟩
      · rcases option_orElse_eq_some hrest with h3 | hrest
        · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h3 with ⟨ha, hp, htot⟩
          exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inl hp)))), htot⟩
        · rcases option_orElse_eq_some hrest with h4 | hrest
          · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h4 with ⟨ha, hp, htot⟩
            exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))), htot⟩
          · rcases option_orElse_eq_some hrest with h5 | h6
            · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h5 with ⟨ha, hp, htot⟩
              exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))), htot⟩
            · rcases spendAnyUnit?_takeFirst_sound p spend _ _ p' u h6 with ⟨ha, hp, htot⟩
              exact ⟨tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))), htot⟩

private theorem spendOneWhereUnit?_takeFirst_sound (p : ManaPool) (spend : ManaSpend) (order : List ManaType)
    (extra pred : ManaUnit → Bool) (p' : ManaPool) (u : ManaUnit)
    (h : order.findSome? (fun t =>
      if !spend.allowsManaType t then none
      else (eraseFirst? p.units (fun u => u.mana == t && extra u && pred u)).map
        (fun (us, u) => ({ units := us }, u))) = some (p', u)) :
    spend.allowsManaType u.mana = true ∧ extra u = true ∧ pred u = true ∧ p'.total + 1 = p.total := by
  have ⟨t, _, ht⟩ := List.exists_of_findSome?_eq_some h
  cases hallow : spend.allowsManaType t with
  | false => simp [hallow] at ht
  | true =>
    simp only [hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht
    rw [Option.map_eq_some_iff] at ht
    rcases ht with ⟨⟨us, u'⟩, herase, hEq⟩
    cases hEq
    have hspec := eraseFirst?_spec p.units _ us u' herase
    have h1 := Bool.and_eq_true_iff.mp hspec.1
    have h2 := Bool.and_eq_true_iff.mp h1.1
    exact ⟨(eq_of_beq h2.1) ▸ hallow, h2.2, h1.2, hspec.2⟩

theorem spendOneWhereUnit?_sound (p : ManaPool) (extra : ManaUnit → Bool) (spend : ManaSpend)
    (p' : ManaPool) (u : ManaUnit)
    (h : p.spendOneWhereUnit? extra spend = some (p', u)) :
    extra u = true ∧ (u.spendPriorityTier spend).isSome = true ∧ p'.total + 1 = p.total := by
  unfold spendOneWhereUnit? at h
  dsimp only at h
  rcases option_orElse_eq_some h with h0 | hrest
  · rcases spendOneWhereUnit?_takeFirst_sound p spend _ extra _ p' u h0 with ⟨ha, he, hp, htot⟩
    exact ⟨he, tierPred_imp_spendPriorityTier u spend ha (Or.inl hp), htot⟩
  · rcases option_orElse_eq_some hrest with h1 | hrest
    · rcases spendOneWhereUnit?_takeFirst_sound p spend _ extra _ p' u h1 with ⟨ha, he, hp, htot⟩
      exact ⟨he, tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inl hp)), htot⟩
    · rcases option_orElse_eq_some hrest with h2 | hrest
      · rcases spendOneWhereUnit?_takeFirst_sound p spend _ extra _ p' u h2 with ⟨ha, he, hp, htot⟩
        exact ⟨he, tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inl hp))), htot⟩
      · rcases option_orElse_eq_some hrest with h3 | hrest
        · rcases spendOneWhereUnit?_takeFirst_sound p spend _ extra _ p' u h3 with ⟨ha, he, hp, htot⟩
          exact ⟨he, tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inl hp)))), htot⟩
        · rcases option_orElse_eq_some hrest with h4 | hrest
          · rcases spendOneWhereUnit?_takeFirst_sound p spend _ extra _ p' u h4 with ⟨ha, he, hp, htot⟩
            exact ⟨he, tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))), htot⟩
          · rcases option_orElse_eq_some hrest with h5 | h6
            · rcases spendOneWhereUnit?_takeFirst_sound p spend _ extra _ p' u h5 with ⟨ha, he, hp, htot⟩
              exact ⟨he, tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))), htot⟩
            · rcases spendOneWhereUnit?_takeFirst_sound p spend _ extra _ p' u h6 with ⟨ha, he, hp, htot⟩
              exact ⟨he, tierPred_imp_spendPriorityTier u spend ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))), htot⟩

private theorem all_push_usable {units : Array ManaUnit} {u : ManaUnit} {spend : ManaSpend}
    (hprev : ∀ v ∈ units, (v.spendPriorityTier spend).isSome = true)
    (hu : (u.spendPriorityTier spend).isSome = true) :
    ∀ v ∈ units.push u, (v.spendPriorityTier spend).isSome = true := by
  intro v hv
  rcases Array.mem_push.mp hv with hm | rfl
  · exact hprev v hm
  · exact hu

private theorem payFixedPass_conservation (syms : Array ManaSymbol) (idx : Nat)
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payFixedPass syms idx spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  unfold payFixedPass at h
  split at h
  · next hidx =>
    cases hsym : syms[idx]'hidx with
    | colored c | phyrexian c =>
      rw [hsym] at h
      dsimp only at h
      cases hsp : pool.spendOneUnit? (.colored c) spend with
      | none => rw [hsp] at h; cases h
      | some res =>
        rcases res with ⟨p1, u⟩
        rw [hsp] at h
        have hsound := spendOneUnit?_sound pool (.colored c) spend p1 u hsp
        have hrec := payFixedPass_conservation syms (idx + 1) spend p1 (units.push u)
          (all_push_usable hunits hsound.2.1) p' units' h
        simp only [Array.size_push] at hrec
        exact ⟨by omega, hrec.2⟩
    | colorless | phyrexianColorless =>
      rw [hsym] at h
      dsimp only at h
      cases hsp : pool.spendOneUnit? .colorless spend with
      | none => rw [hsp] at h; cases h
      | some res =>
        rcases res with ⟨p1, u⟩
        rw [hsp] at h
        have hsound := spendOneUnit?_sound pool .colorless spend p1 u hsp
        have hrec := payFixedPass_conservation syms (idx + 1) spend p1 (units.push u)
          (all_push_usable hunits hsound.2.1) p' units' h
        simp only [Array.size_push] at hrec
        exact ⟨by omega, hrec.2⟩
    | hybrid a b | hybridPhyrexian a b =>
      rw [hsym] at h
      dsimp only at h
      split at h
      · cases hsp : pool.spendOneUnit? (.colored a) spend with
        | none => rw [hsp] at h; cases h
        | some res =>
          rcases res with ⟨p1, u⟩
          rw [hsp] at h
          have hsound := spendOneUnit?_sound pool (.colored a) spend p1 u hsp
          have hrec := payFixedPass_conservation syms (idx + 1) spend p1 (units.push u)
            (all_push_usable hunits hsound.2.1) p' units' h
          simp only [Array.size_push] at hrec
          exact ⟨by omega, hrec.2⟩
      · exact payFixedPass_conservation syms (idx + 1) spend pool units hunits p' units' h
    | snow | legendary | colorlessHybrid _ | twobrid _ | generic _ | landDrop | x =>
      rw [hsym] at h
      dsimp only at h
      exact payFixedPass_conservation syms (idx + 1) spend pool units hunits p' units' h
  · cases h
    exact ⟨rfl, hunits⟩
termination_by syms.size - idx

private theorem payFlexiblePass_conservation (syms : Array ManaSymbol) (idx : Nat)
    (twobrids : Array (Color × Nat)) (hybrids : Array (ManaType × ManaType × Nat))
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (tbRem hybARem hybBRem : Array Nat)
    (htb : tbRem.size = twobrids.size)
    (hhybA : hybARem.size = hybrids.size)
    (hhybB : hybBRem.size = hybrids.size)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payFlexiblePass syms idx twobrids hybrids spend pool units
      tbRem hybARem hybBRem htb hhybA hhybB = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  unfold payFlexiblePass at h
  split at h
  · next hidx =>
    cases hsym : syms[idx]'hidx with
    | twobrid c =>
      rw [hsym] at h
      dsimp only at h
      split at h
      · split at h
        · cases hsp : pool.spendOneUnit? (.colored c) spend with
          | none => rw [hsp] at h; cases h
          | some res =>
            rcases res with ⟨p1, u⟩
            rw [hsp] at h
            have hsound := spendOneUnit?_sound pool (.colored c) spend p1 u hsp
            have hrec := payFlexiblePass_conservation syms (idx + 1) twobrids hybrids spend
              p1 (units.push u) _ hybARem hybBRem _ hhybA hhybB
              (all_push_usable hunits hsound.2.1) p' units' h
            simp only [Array.size_push] at hrec
            exact ⟨by omega, hrec.2⟩
        · exact payFlexiblePass_conservation syms (idx + 1) twobrids hybrids spend
            pool units tbRem hybARem hybBRem htb hhybA hhybB hunits p' units' h
      · exact payFlexiblePass_conservation syms (idx + 1) twobrids hybrids spend
          pool units tbRem hybARem hybBRem htb hhybA hhybB hunits p' units' h
    | hybrid a b | hybridPhyrexian a b =>
      rw [hsym] at h
      dsimp only at h
      split at h
      · split at h
        · split at h
          · cases hsp : pool.spendOneUnit? (.colored a) spend with
            | none => rw [hsp] at h; cases h
            | some res =>
              rcases res with ⟨p1, u⟩
              rw [hsp] at h
              have hsound := spendOneUnit?_sound pool (.colored a) spend p1 u hsp
              have hrec := payFlexiblePass_conservation syms (idx + 1) twobrids hybrids spend
                p1 (units.push u) tbRem _ hybBRem htb _ hhybB
                (all_push_usable hunits hsound.2.1) p' units' h
              simp only [Array.size_push] at hrec
              exact ⟨by omega, hrec.2⟩
          · split at h
            · cases hsp : pool.spendOneUnit? (.colored b) spend with
              | none => rw [hsp] at h; cases h
              | some res =>
                rcases res with ⟨p1, u⟩
                rw [hsp] at h
                have hsound := spendOneUnit?_sound pool (.colored b) spend p1 u hsp
                have hrec := payFlexiblePass_conservation syms (idx + 1) twobrids hybrids spend
                  p1 (units.push u) tbRem hybARem _ htb hhybA _
                  (all_push_usable hunits hsound.2.1) p' units' h
                simp only [Array.size_push] at hrec
                exact ⟨by omega, hrec.2⟩
            · cases h
        · exact payFlexiblePass_conservation syms (idx + 1) twobrids hybrids spend
            pool units tbRem hybARem hybBRem htb hhybA hhybB hunits p' units' h
      · exact payFlexiblePass_conservation syms (idx + 1) twobrids hybrids spend
          pool units tbRem hybARem hybBRem htb hhybA hhybB hunits p' units' h
    | colorlessHybrid c =>
      rw [hsym] at h
      dsimp only at h
      split at h
      · split at h
        · cases hsp : pool.spendOneUnit? .colorless spend with
          | none => rw [hsp] at h; cases h
          | some res =>
            rcases res with ⟨p1, u⟩
            rw [hsp] at h
            have hsound := spendOneUnit?_sound pool .colorless spend p1 u hsp
            have hrec := payFlexiblePass_conservation syms (idx + 1) twobrids hybrids spend
              p1 (units.push u) tbRem _ hybBRem htb _ hhybB
              (all_push_usable hunits hsound.2.1) p' units' h
            simp only [Array.size_push] at hrec
            exact ⟨by omega, hrec.2⟩
        · split at h
          · cases hsp : pool.spendOneUnit? (.colored c) spend with
            | none => rw [hsp] at h; cases h
            | some res =>
              rcases res with ⟨p1, u⟩
              rw [hsp] at h
              have hsound := spendOneUnit?_sound pool (.colored c) spend p1 u hsp
              have hrec := payFlexiblePass_conservation syms (idx + 1) twobrids hybrids spend
                p1 (units.push u) tbRem hybARem _ htb hhybA _
                (all_push_usable hunits hsound.2.1) p' units' h
              simp only [Array.size_push] at hrec
              exact ⟨by omega, hrec.2⟩
          · cases h
      · exact payFlexiblePass_conservation syms (idx + 1) twobrids hybrids spend
          pool units tbRem hybARem hybBRem htb hhybA hhybB hunits p' units' h
    | generic _ | colored _ | colorless | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      rw [hsym] at h
      dsimp only at h
      exact payFlexiblePass_conservation syms (idx + 1) twobrids hybrids spend
        pool units tbRem hybARem hybBRem htb hhybA hhybB hunits p' units' h
  · cases h
    exact ⟨rfl, hunits⟩
termination_by syms.size - idx

private theorem payGenericPass_conservation (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payGenericPass rem spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  induction rem generalizing pool units with
  | zero =>
    cases h
    exact ⟨rfl, hunits⟩
  | succ rem' ih =>
    unfold payGenericPass at h
    cases hsp : pool.spendAnyUnit? { spend with forGeneric := true } with
    | none => rw [hsp] at h; cases h
    | some res =>
      rcases res with ⟨p1, u⟩
      rw [hsp] at h
      have hsound := spendAnyUnit?_sound pool { spend with forGeneric := true } p1 u hsp
      have hrec := ih p1 (units.push u)
        (all_push_usable hunits (spendPriorityTier_forGeneric_imp u spend hsound.1)) h
      simp only [Array.size_push] at hrec
      exact ⟨by omega, hrec.2⟩

private theorem payAnyNonGenericPass_conservation (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payAnyNonGenericPass rem spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  induction rem generalizing pool units with
  | zero =>
    cases h
    exact ⟨rfl, hunits⟩
  | succ rem' ih =>
    unfold payAnyNonGenericPass at h
    cases hsp : pool.spendAnyUnit? spend with
    | none => rw [hsp] at h; cases h
    | some res =>
      rcases res with ⟨p1, u⟩
      rw [hsp] at h
      have hsound := spendAnyUnit?_sound pool spend p1 u hsp
      have hrec := ih p1 (units.push u) (all_push_usable hunits hsound.1) h
      simp only [Array.size_push] at hrec
      exact ⟨by omega, hrec.2⟩

private theorem payColorlessPass_conservation (syms : Array ManaSymbol) (idx : Nat)
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payColorlessPass syms idx spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  unfold payColorlessPass at h
  split at h
  · next hidx =>
    cases hsym : syms[idx]'hidx with
    | colorless | phyrexianColorless =>
      rw [hsym] at h; dsimp only at h
      cases hsp : pool.spendOneUnit? .colorless spend with
      | none => rw [hsp] at h; cases h
      | some res =>
        rcases res with ⟨p1, u⟩
        rw [hsp] at h
        have hsound := spendOneUnit?_sound pool .colorless spend p1 u hsp
        have hrec := payColorlessPass_conservation syms (idx + 1) spend p1 (units.push u)
          (all_push_usable hunits hsound.2.1) p' units' h
        simp only [Array.size_push] at hrec
        exact ⟨by omega, hrec.2⟩
    | snow | legendary | generic _ | colored _ | hybrid _ _ | hybridPhyrexian _ _ | colorlessHybrid _ | twobrid _ | phyrexian _ | landDrop | x =>
      rw [hsym] at h; dsimp only at h
      exact payColorlessPass_conservation syms (idx + 1) spend pool units hunits p' units' h
  · cases h
    exact ⟨rfl, hunits⟩
termination_by syms.size - idx

private theorem payManaTypeCountPass_conservation (t : ManaType) (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payManaTypeCountPass t rem spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  induction rem generalizing pool units with
  | zero => cases h; exact ⟨rfl, hunits⟩
  | succ rem' ih =>
    unfold payManaTypeCountPass at h
    cases hsp : pool.spendOneUnit? t spend with
    | none => rw [hsp] at h; cases h
    | some res =>
      rcases res with ⟨p1, u⟩
      rw [hsp] at h
      have hsound := spendOneUnit?_sound pool t spend p1 u hsp
      have hrec := ih p1 (units.push u) (all_push_usable hunits hsound.2.1) h
      simp only [Array.size_push] at hrec
      exact ⟨by omega, hrec.2⟩

private theorem payManaTypeCountsPass_conservation (counts : List (ManaType × Nat)) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payManaTypeCountsPass counts spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  induction counts generalizing pool units with
  | nil => cases h; exact ⟨rfl, hunits⟩
  | cons hd rest ih =>
    rcases hd with ⟨t, cnt⟩
    unfold payManaTypeCountsPass at h
    cases hstep : payManaTypeCountPass t cnt spend pool units with
    | none => rw [hstep] at h; cases h
    | some res =>
      rcases res with ⟨p1, u1⟩
      rw [hstep] at h
      have h1 := payManaTypeCountPass_conservation t cnt spend pool units hunits p1 u1 hstep
      have h2 := ih p1 u1 h1.2 h
      exact ⟨by omega, h2.2⟩

private theorem payWildPass_conservation (rem : Nat) (wild : ColorSet) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payWildPass rem wild spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  induction rem generalizing pool units with
  | zero => cases h; exact ⟨rfl, hunits⟩
  | succ rem' ih =>
    unfold payWildPass at h
    cases hsp : pool.spendOneOfColors? wild spend with
    | none => rw [hsp] at h; cases h
    | some res =>
      rcases res with ⟨p1, u⟩
      rw [hsp] at h
      have hsound := spendOneOfColors?_sound pool wild spend p1 u hsp
      have hrec := ih p1 (units.push u) (all_push_usable hunits hsound.1) h
      simp only [Array.size_push] at hrec
      exact ⟨by omega, hrec.2⟩

private theorem payWildFixedPass_conservation (syms : Array ManaSymbol) (idx : Nat)
    (wild : ColorSet) (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (wildNeed : Nat)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit) (wildNeed' : Nat)
    (h : payWildFixedPass syms idx wild spend pool units wildNeed = some (p', units', wildNeed')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  unfold payWildFixedPass at h
  split at h
  · next hidx =>
    cases hsym : syms[idx]'hidx with
    | colorless | phyrexianColorless =>
      rw [hsym] at h; dsimp only at h
      cases hsp : pool.spendOneUnit? .colorless spend with
      | none => rw [hsp] at h; cases h
      | some res =>
        rcases res with ⟨p1, u⟩
        rw [hsp] at h
        have hsound := spendOneUnit?_sound pool .colorless spend p1 u hsp
        have hrec := payWildFixedPass_conservation syms (idx + 1) wild spend p1 (units.push u)
          wildNeed (all_push_usable hunits hsound.2.1) p' units' wildNeed' h
        simp only [Array.size_push] at hrec
        exact ⟨by omega, hrec.2⟩
    | colored d | phyrexian d =>
      rw [hsym] at h; dsimp only at h
      split at h
      · exact payWildFixedPass_conservation syms (idx + 1) wild spend pool units (wildNeed + 1)
          hunits p' units' wildNeed' h
      · cases hsp : pool.spendOneUnit? (.colored d) spend with
        | none =>
          rw [hsp] at h
          exact payWildFixedPass_conservation syms (idx + 1) wild spend pool units (wildNeed + 1)
            hunits p' units' wildNeed' h
        | some res =>
          rcases res with ⟨p1, u⟩
          rw [hsp] at h
          have hsound := spendOneUnit?_sound pool (.colored d) spend p1 u hsp
          have hrec := payWildFixedPass_conservation syms (idx + 1) wild spend p1 (units.push u)
            wildNeed (all_push_usable hunits hsound.2.1) p' units' wildNeed' h
          simp only [Array.size_push] at hrec
          exact ⟨by omega, hrec.2⟩
    | hybrid a b | hybridPhyrexian a b =>
      rw [hsym] at h; dsimp only at h
      split at h
      · split at h
        · exact payWildFixedPass_conservation syms (idx + 1) wild spend pool units (wildNeed + 1)
            hunits p' units' wildNeed' h
        · cases hsp : pool.spendOneUnit? (.colored a) spend with
          | none =>
            rw [hsp] at h
            exact payWildFixedPass_conservation syms (idx + 1) wild spend pool units (wildNeed + 1)
              hunits p' units' wildNeed' h
          | some res =>
            rcases res with ⟨p1, u⟩
            rw [hsp] at h
            have hsound := spendOneUnit?_sound pool (.colored a) spend p1 u hsp
            have hrec := payWildFixedPass_conservation syms (idx + 1) wild spend p1 (units.push u)
              wildNeed (all_push_usable hunits hsound.2.1) p' units' wildNeed' h
            simp only [Array.size_push] at hrec
            exact ⟨by omega, hrec.2⟩
      · exact payWildFixedPass_conservation syms (idx + 1) wild spend pool units wildNeed
          hunits p' units' wildNeed' h
    | snow | legendary | colorlessHybrid _ | twobrid _ | generic _ | landDrop | x =>
      rw [hsym] at h; dsimp only at h
      exact payWildFixedPass_conservation syms (idx + 1) wild spend pool units wildNeed
        hunits p' units' wildNeed' h
  · cases h
    exact ⟨rfl, hunits⟩
termination_by syms.size - idx

private theorem payWhereCountPass_conservation (pred : ManaUnit → Bool) (rem : Nat)
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payWhereCountPass pred rem spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  induction rem generalizing pool units with
  | zero => cases h; exact ⟨rfl, hunits⟩
  | succ rem' ih =>
    unfold payWhereCountPass at h
    cases hsp : pool.spendOneWhereUnit? pred spend with
    | none => rw [hsp] at h; cases h
    | some res =>
      rcases res with ⟨p1, u⟩
      rw [hsp] at h
      have hsound := spendOneWhereUnit?_sound pool pred spend p1 u hsp
      have hrec := ih p1 (units.push u) (all_push_usable hunits hsound.2.1) h
      simp only [Array.size_push] at hrec
      exact ⟨by omega, hrec.2⟩

private theorem payWhereUpTo_conservation (pred : ManaUnit → Bool) (rem : Nat)
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true) :
    let res := payWhereUpTo pred rem spend pool units
    res.1.total + res.2.1.size = pool.total + units.size ∧
    res.2.2 ≤ rem ∧
    ∀ u ∈ res.2.1, (u.spendPriorityTier spend).isSome = true := by
  induction rem generalizing pool units with
  | zero => exact ⟨rfl, Nat.le_refl 0, hunits⟩
  | succ rem' ih =>
    unfold payWhereUpTo
    cases hsp : pool.spendOneWhereUnit? pred spend with
    | none => exact ⟨rfl, Nat.zero_le _, hunits⟩
    | some res =>
      rcases res with ⟨p1, u⟩
      dsimp only
      have hsound := spendOneWhereUnit?_sound pool pred spend p1 u hsp
      have hrec := ih p1 (units.push u) (all_push_usable hunits hsound.2.1)
      rcases hrecEq : payWhereUpTo pred rem' spend p1 (units.push u) with ⟨p2, u2, n2⟩
      rw [hrecEq] at hrec
      dsimp only at hrec ⊢
      simp only [Array.size_push] at hrec
      exact ⟨by omega, by omega, hrec.2.2⟩

private theorem payWhereUpToPrefer_conservation (prefer pred : ManaUnit → Bool) (rem : Nat)
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true) :
    let res := payWhereUpToPrefer prefer pred rem spend pool units
    res.1.total + res.2.1.size = pool.total + units.size ∧
    res.2.2 ≤ rem ∧
    ∀ u ∈ res.2.1, (u.spendPriorityTier spend).isSome = true := by
  unfold payWhereUpToPrefer
  dsimp only
  have h1 := payWhereUpTo_conservation (fun u => pred u && prefer u) rem spend pool units hunits
  rcases h1eq : payWhereUpTo (fun u => pred u && prefer u) rem spend pool units with ⟨p1, u1, n1⟩
  rw [h1eq] at h1
  dsimp only at h1 ⊢
  have h2 := payWhereUpTo_conservation pred (rem - n1) spend p1 u1 h1.2.2
  rcases h2eq : payWhereUpTo pred (rem - n1) spend p1 u1 with ⟨p2, u2, n2⟩
  rw [h2eq] at h2
  dsimp only at h2 ⊢
  exact ⟨by omega, by omega, h2.2.2⟩

private theorem payWhereCountPassPrefer_conservation (prefer pred : ManaUnit → Bool) (rem : Nat)
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payWhereCountPassPrefer prefer pred rem spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  unfold payWhereCountPassPrefer at h
  dsimp only at h
  have h1 := payWhereUpTo_conservation (fun u => pred u && prefer u) rem spend pool units hunits
  rcases h1eq : payWhereUpTo (fun u => pred u && prefer u) rem spend pool units with ⟨p1, u1, n1⟩
  rw [h1eq] at h1 h
  dsimp only at h1 h
  have h2 := payWhereCountPass_conservation pred (rem - n1) spend p1 u1 h1.2.2 p' units' h
  exact ⟨by omega, h2.2⟩

private theorem paySnowAndLegendaryCounts_conservation (snowNeed legNeed : Nat)
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (prefer : ManaUnit → Bool)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : paySnowAndLegendaryCounts snowNeed legNeed spend pool units prefer = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  unfold paySnowAndLegendaryCounts at h
  split at h
  · cases h; exact ⟨rfl, hunits⟩
  · split at h
    · exact payWhereCountPassPrefer_conservation prefer (·.fromSnow) snowNeed spend pool units hunits p' units' h
    · split at h
      · exact payWhereCountPassPrefer_conservation prefer (·.fromLegendary) legNeed spend pool units hunits p' units' h
      · dsimp only at h
        let isSnowOnly (u : ManaUnit) : Bool := u.fromSnow && !u.fromLegendary
        let isLegOnly (u : ManaUnit) : Bool := u.fromLegendary && !u.fromSnow
        let isBoth (u : ManaUnit) : Bool := u.fromSnow && u.fromLegendary
        let isNonGenOnly (u : ManaUnit) : Bool := u.restriction == some .cantPayGeneric && !spend.forGeneric
        have h1 := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isSnowOnly u) snowNeed spend pool units hunits
        rcases h1eq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isSnowOnly u) snowNeed spend pool units with ⟨p1, u1, csPaid⟩
        rw [h1eq] at h1 h
        dsimp only at h1 h
        have h2 := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isLegOnly u) legNeed spend p1 u1 h1.2.2
        rcases h2eq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isLegOnly u) legNeed spend p1 u1 with ⟨p2, u2, clPaid⟩
        rw [h2eq] at h2 h
        dsimp only at h2 h
        let s1 := snowNeed - csPaid
        let l1 := legNeed - clPaid
        let uS := countUsableWhere p2 (fun u => !isNonGenOnly u && isSnowOnly u) spend
        let uL := countUsableWhere p2 (fun u => !isNonGenOnly u && isLegOnly u) spend
        have h3a := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isBoth u) (s1 - uS) spend p2 u2 h2.2.2
        rcases h3aeq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (s1 - uS) spend p2 u2 with ⟨p3a, u3a, cb1⟩
        rw [h3aeq] at h3a h
        dsimp only at h3a h
        have h3b := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isBoth u) (l1 - uL) spend p3a u3a h3a.2.2
        rcases h3beq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (l1 - uL) spend p3a u3a with ⟨p3b, u3b, cb2⟩
        rw [h3beq] at h3b h
        dsimp only at h3b h
        have h3c := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isBoth u) (s1 - cb1) spend p3b u3b h3b.2.2
        rcases h3ceq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (s1 - cb1) spend p3b u3b with ⟨p3c, u3c, cb3⟩
        rw [h3ceq] at h3c h
        dsimp only at h3c h
        have h3d := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isBoth u) (l1 - cb2) spend p3c u3c h3c.2.2
        rcases h3deq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (l1 - cb2) spend p3c u3c with ⟨p3d, u3d, cb4⟩
        rw [h3deq] at h3d h
        dsimp only at h3d h
        have h4 := payWhereUpToPrefer_conservation prefer isSnowOnly (s1 - cb1 - cb3) spend p3d u3d h3d.2.2
        rcases h4eq : payWhereUpToPrefer prefer isSnowOnly (s1 - cb1 - cb3) spend p3d u3d with ⟨p4, u4, usPaid⟩
        rw [h4eq] at h4 h
        dsimp only at h4 h
        have h5 := payWhereUpToPrefer_conservation prefer isLegOnly (l1 - cb2 - cb4) spend p4 u4 h4.2.2
        rcases h5eq : payWhereUpToPrefer prefer isLegOnly (l1 - cb2 - cb4) spend p4 u4 with ⟨p5, u5, ulPaid⟩
        rw [h5eq] at h5 h
        dsimp only at h5 h
        have h6 := payWhereCountPassPrefer_conservation prefer isBoth
          ((s1 - cb1 - cb3 - usPaid) + (l1 - cb2 - cb4 - ulPaid)) spend p5 u5 h5.2.2 p' units' h
        exact ⟨by omega, h6.2⟩

private theorem paySnowAndLegendaryPass_conservation (syms : Array ManaSymbol)
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : paySnowAndLegendaryPass syms spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true :=
  paySnowAndLegendaryCounts_conservation _ _ spend pool units _ hunits p' units' h

private theorem payUnitsWithAnyType?_conservation (p : ManaPool) (cost : ManaCost)
    (spend : ManaSpend) (p' : ManaPool) (units : Array ManaUnit)
    (h : payUnitsWithAnyType? p cost spend = some (p', units)) :
    p'.total + units.size = p.total ∧
    ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true := by
  unfold payUnitsWithAnyType? at h
  simp only [bind, Option.bind] at h
  cases hc : paySnowAndLegendaryPass cost.symbols spend p #[] with
  | none => rw [hc] at h; cases h
  | some r1 =>
    rcases r1 with ⟨pool1, units1⟩
    rw [hc] at h; dsimp only at h
    have h1 := paySnowAndLegendaryPass_conservation cost.symbols spend p #[]
      (fun _ hm => by simp at hm) pool1 units1 hc
    simp only [Array.size_empty, Nat.add_zero] at h1
    cases hng : payAnyNonGenericPass (anyTypeNonGenericCount cost) spend pool1 units1 with
    | none => rw [hng] at h; cases h
    | some r2 =>
      rcases r2 with ⟨pool2, units2⟩
      rw [hng] at h; dsimp only at h
      have h2 := payAnyNonGenericPass_conservation _ spend pool1 units1 h1.2 pool2 units2 hng
      have h3 := payGenericPass_conservation _ spend pool2 units2 h2.2 p' units h
      exact ⟨by omega, h3.2⟩

private theorem stepSnowLegBucketExact_inv {α : Type} {P : α → Prop}
    (pred : ManaUnit → Bool) (isS isL : Bool) (spend : ManaSpend) (total0 : Nat)
    (stop : α → Bool) (cont : ManaPool → Array ManaUnit → Nat → Nat → Nat → α → α)
    (hcont : ∀ p us rt rs rl acc,
      p.total + us.size = total0 →
      (∀ u ∈ us, (u.spendPriorityTier spend).isSome = true) →
      P acc → P (cont p us rt rs rl acc))
    (maxRem : Nat) (curPool : ManaPool) (curUnits : Array ManaUnit)
    (remTot remS remL : Nat) (acc : α)
    (htot : curPool.total + curUnits.size = total0)
    (hunits : ∀ u ∈ curUnits, (u.spendPriorityTier spend).isSome = true)
    (hacc : P acc) :
    P (stepSnowLegBucketExact pred isS isL spend maxRem curPool curUnits remTot remS remL acc stop cont) := by
  induction maxRem generalizing curPool curUnits remTot remS remL acc with
  | zero =>
    unfold stepSnowLegBucketExact
    split
    · exact hacc
    · dsimp only
      have h1 := hcont curPool curUnits remTot remS remL acc htot hunits hacc
      split
      · exact h1
      · exact h1
  | succ maxRem' ih =>
    unfold stepSnowLegBucketExact
    split
    · exact hacc
    · dsimp only
      have h1 := hcont curPool curUnits remTot remS remL acc htot hunits hacc
      split
      · exact h1
      · split
        · exact h1
        · cases hsp : curPool.spendOneWhereUnit? pred spend with
          | none => exact h1
          | some r =>
            rcases r with ⟨p', u⟩
            have hsound := spendOneWhereUnit?_sound curPool pred spend p' u hsp
            exact ih p' (curUnits.push u) _ _ _ _
              (by simp only [Array.size_push]; omega)
              (all_push_usable hunits hsound.2.1) h1

private theorem foldSnowLegExactGo_inv {α : Type} {P : α → Prop}
    (buckets : Array (SnowLegBucketKey × Nat)) (sufTot sufS sufL : Array Nat)
    (remCost : ManaCost) (spend : ManaSpend) (total0 : Nat) (stop : α → Bool)
    (f : ManaPool → Array ManaUnit → α → α)
    (hf : ∀ p us acc,
      p.total + us.size = total0 →
      (∀ u ∈ us, (u.spendPriorityTier spend).isSome = true) →
      P acc → P (f p us acc))
    (idx : Nat) (curPool : ManaPool) (curUnits : Array ManaUnit)
    (remTot remS remL : Nat) (acc : α)
    (htot : curPool.total + curUnits.size = total0)
    (hunits : ∀ u ∈ curUnits, (u.spendPriorityTier spend).isSome = true)
    (hacc : P acc) :
    P (foldSnowLegExactGo buckets sufTot sufS sufL remCost spend stop f
      idx curPool curUnits remTot remS remL acc) := by
  unfold foldSnowLegExactGo
  split
  · exact hacc
  · split
    · exact hacc
    · split
      · split
        · exact hf curPool curUnits acc htot hunits hacc
        · exact hacc
      · split
        · rename_i h
          dsimp only
          apply stepSnowLegBucketExact_inv (P := P) _ _ _ spend total0 stop _ _ _ _ _ _ _ _ _ htot hunits hacc
          intro p1 u1 rt1 rs1 rl1 acc' htot1 hunits1 hacc'
          exact foldSnowLegExactGo_inv buckets sufTot sufS sufL remCost spend total0 stop f hf
            (idx + 1) p1 u1 rt1 rs1 rl1 acc' htot1 hunits1 hacc'
        · exact hacc
termination_by buckets.size - idx

private theorem foldSnowLegExactPayments_inv {α : Type} {P : α → Prop}
    (snowNeed legNeed : Nat) (remCost : ManaCost) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (init : α) (stop : α → Bool) (f : ManaPool → Array ManaUnit → α → α)
    (hinit : P init)
    (hf : ∀ p us acc,
      p.total + us.size = pool.total + units.size →
      (∀ u ∈ us, (u.spendPriorityTier spend).isSome = true) →
      P acc → P (f p us acc)) :
    P (foldSnowLegExactPayments snowNeed legNeed remCost spend pool units init stop f) := by
  unfold foldSnowLegExactPayments
  split
  · exact hf pool units init rfl hunits hinit
  · dsimp only
    exact foldSnowLegExactGo_inv (P := P) _ _ _ _ remCost spend (pool.total + units.size) stop f hf
      0 pool units (snowNeed + legNeed) snowNeed legNeed init rfl hunits hinit

private theorem findSnowLegExactPayment?_spec {α : Type} {P : α → Prop}
    (snowNeed legNeed : Nat) (remCost : ManaCost) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (k : ManaPool → Array ManaUnit → Option α)
    (hk : ∀ pSL uSL res,
      pSL.total + uSL.size = pool.total + units.size →
      (∀ u ∈ uSL, (u.spendPriorityTier spend).isSome = true) →
      k pSL uSL = some res → P res)
    (res : α)
    (h : findSnowLegExactPayment? snowNeed legNeed remCost spend pool units k = some res) :
    P res := by
  have hfold : ∀ h' : foldSnowLegExactPayments snowNeed legNeed remCost spend pool units none Option.isSome
      (fun pSL uSL acc => match acc with | some _ => acc | none => k pSL uSL) = some res, P res := fun h' => by
    have hInv := foldSnowLegExactPayments_inv (P := fun opt => ∀ x, opt = some x → P x)
      snowNeed legNeed remCost spend pool units hunits none Option.isSome
      (fun pSL uSL acc => match acc with | some _ => acc | none => k pSL uSL)
      (fun _ hnone => by cases hnone)
      (fun pSL uSL acc htotSL huSL hacc x hx => by
        cases acc with
        | some _ => exact hacc x hx
        | none => exact hk pSL uSL x htotSL huSL hx)
    exact hInv res h'
  unfold findSnowLegExactPayment? at h
  dsimp only at h
  cases hfast : paySnowAndLegendaryCounts snowNeed legNeed spend pool units
      (prefer := fun u => !remCostDemandsType remCost spend u.mana) with
  | some pair =>
    rcases pair with ⟨pFast, uFast⟩
    rw [hfast] at h
    dsimp only at h
    have hcons := paySnowAndLegendaryCounts_conservation snowNeed legNeed spend pool units _ hunits pFast uFast hfast
    cases hkfast : k pFast uFast with
    | some r =>
      rw [hkfast] at h
      cases h
      exact hk pFast uFast res hcons.1 hcons.2 hkfast
    | none =>
      rw [hkfast] at h
      dsimp only at h
      exact hfold h
  | none =>
    rw [hfast] at h
    dsimp only at h
    exact hfold h

private theorem payUnitsWithAnyColorNoSL?_conservation (p : ManaPool) (cost : ManaCost)
    (spend : ManaSpend) (units0 : Array ManaUnit)
    (hunits0 : ∀ u ∈ units0, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units : Array ManaUnit)
    (h : payUnitsWithAnyColorNoSL? p cost spend units0 = some (p', units)) :
    p'.total + units.size = p.total + units0.size ∧
    ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true := by
  unfold payUnitsWithAnyColorNoSL? at h
  simp only [bind, Option.bind] at h
  cases hc : payColorlessPass cost.symbols 0 spend p units0 with
  | none => rw [hc] at h; cases h
  | some r1 =>
    rcases r1 with ⟨pool1, units1⟩
    rw [hc] at h; dsimp only at h
    have h1 := payColorlessPass_conservation cost.symbols 0 spend p units0 hunits0 pool1 units1 hc
    cases hng : payAnyNonGenericPass (anyColorNonGenericNonColorlessCount cost) spend pool1 units1 with
    | none => rw [hng] at h; cases h
    | some r2 =>
      rcases r2 with ⟨pool2, units2⟩
      rw [hng] at h; dsimp only at h
      have h2 := payAnyNonGenericPass_conservation _ spend pool1 units1 h1.2 pool2 units2 hng
      have h3 := payGenericPass_conservation _ spend pool2 units2 h2.2 p' units h
      exact ⟨by omega, h3.2⟩

private theorem payUnitsWithAnyColor?_conservation (p : ManaPool) (cost : ManaCost)
    (spend : ManaSpend) (p' : ManaPool) (units : Array ManaUnit)
    (h : payUnitsWithAnyColor? p cost spend = some (p', units)) :
    p'.total + units.size = p.total ∧
    ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true := by
  have hempty : ∀ u ∈ (#[] : Array ManaUnit), (u.spendPriorityTier spend).isSome = true :=
    fun _ hm => by simp at hm
  unfold payUnitsWithAnyColor? at h
  dsimp only at h
  split at h
  · have h1 := payUnitsWithAnyColorNoSL?_conservation p cost spend #[] hempty p' units h
    simpa using h1
  · have h1 := findSnowLegExactPayment?_spec
      (P := fun res => res.1.total + res.2.size = p.total ∧ ∀ u ∈ res.2, (u.spendPriorityTier spend).isSome = true)
      _ _ _ spend p #[] hempty _
      (fun pSL uSL res htot hu hk => by
        rcases res with ⟨rp, ru⟩
        dsimp only
        have hno := payUnitsWithAnyColorNoSL?_conservation pSL cost.withoutSnowAndLegendary spend uSL hu rp ru hk
        simp only [Array.size_empty, Nat.add_zero] at htot
        exact ⟨by omega, hno.2⟩)
      (p', units) h
    exact h1

private theorem payUnitsWithWildNoSL?_conservation (p : ManaPool) (cost : ManaCost)
    (spend : ManaSpend) (units0 : Array ManaUnit)
    (hunits0 : ∀ u ∈ units0, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units : Array ManaUnit)
    (h : payUnitsWithWildNoSL? p cost spend units0 = some (p', units)) :
    p'.total + units.size = p.total + units0.size ∧
    ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true := by
  unfold payUnitsWithWildNoSL? at h
  simp only [bind, Option.bind] at h
  cases hf : payWildFixedPass cost.symbols 0 spend.spendColorAsAny spend p units0 0 with
  | none => rw [hf] at h; cases h
  | some r1 =>
    rcases r1 with ⟨pool1, units1, wildNeed⟩
    rw [hf] at h; dsimp only at h
    have h1 := payWildFixedPass_conservation cost.symbols 0 spend.spendColorAsAny spend p units0 0
      hunits0 pool1 units1 wildNeed hf
    cases hw1 : payWildPass wildNeed spend.spendColorAsAny spend pool1 units1 with
    | none => rw [hw1] at h; cases h
    | some r2 =>
      rcases r2 with ⟨pool2, units2⟩
      rw [hw1] at h; dsimp only at h
      have h2 := payWildPass_conservation wildNeed spend.spendColorAsAny spend pool1 units1 h1.2 pool2 units2 hw1
      split at h
      · have h3 := payGenericPass_conservation _ spend pool2 units2 h2.2 p' units h
        exact ⟨by omega, h3.2⟩
      · split at h
        · cases h
        · next natCounts wildFlex genNeed _ =>
          cases hnc : payManaTypeCountsPass natCounts spend pool2 units2 with
          | none => rw [hnc] at h; cases h
          | some r3 =>
            rcases r3 with ⟨pool3, units3⟩
            rw [hnc] at h; dsimp only at h
            have h3 := payManaTypeCountsPass_conservation natCounts spend pool2 units2 h2.2 pool3 units3 hnc
            cases hw2 : payWildPass wildFlex spend.spendColorAsAny spend pool3 units3 with
            | none => rw [hw2] at h; cases h
            | some r4 =>
              rcases r4 with ⟨pool4, units4⟩
              rw [hw2] at h; dsimp only at h
              have h4 := payWildPass_conservation wildFlex spend.spendColorAsAny spend pool3 units3 h3.2 pool4 units4 hw2
              have h5 := payGenericPass_conservation genNeed spend pool4 units4 h4.2 p' units h
              exact ⟨by omega, h5.2⟩

private theorem payUnitsWithWild?_conservation (p : ManaPool) (cost : ManaCost)
    (spend : ManaSpend) (p' : ManaPool) (units : Array ManaUnit)
    (h : payUnitsWithWild? p cost spend = some (p', units)) :
    p'.total + units.size = p.total ∧
    ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true := by
  have hempty : ∀ u ∈ (#[] : Array ManaUnit), (u.spendPriorityTier spend).isSome = true :=
    fun _ hm => by simp at hm
  unfold payUnitsWithWild? at h
  dsimp only at h
  split at h
  · have h1 := payUnitsWithWildNoSL?_conservation p cost spend #[] hempty p' units h
    simpa using h1
  · have h1 := findSnowLegExactPayment?_spec
      (P := fun res => res.1.total + res.2.size = p.total ∧ ∀ u ∈ res.2, (u.spendPriorityTier spend).isSome = true)
      _ _ _ spend p #[] hempty _
      (fun pSL uSL res htot hu hk => by
        rcases res with ⟨rp, ru⟩
        dsimp only
        have hno := payUnitsWithWildNoSL?_conservation pSL cost.withoutSnowAndLegendary spend uSL hu rp ru hk
        simp only [Array.size_empty, Nat.add_zero] at htot
        exact ⟨by omega, hno.2⟩)
      (p', units) h
    exact h1

private theorem payUnitsNormalNoSL?_conservation (p : ManaPool) (cost : ManaCost)
    (spend : ManaSpend) (units0 : Array ManaUnit)
    (hunits0 : ∀ u ∈ units0, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units : Array ManaUnit)
    (h : payUnitsNormalNoSL? p cost spend units0 = some (p', units)) :
    p'.total + units.size = p.total + units0.size ∧
    ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true := by
  unfold payUnitsNormalNoSL? at h
  simp only [bind, Option.bind] at h
  cases hfixed : payFixedPass cost.symbols 0 spend p units0 with
  | none =>
    rw [hfixed] at h
    cases h
  | some r1 =>
    rcases r1 with ⟨pool1, units1⟩
    rw [hfixed] at h
    dsimp only at h
    have h1 := payFixedPass_conservation cost.symbols 0 spend p units0 hunits0 pool1 units1 hfixed
    split at h
    · have h3 := payGenericPass_conservation _ spend pool1 units1 h1.2 p' units h
      exact ⟨by omega, h3.2⟩
    · split at h
      · cases h
      · split at h
        · cases h
        · next pool2 units2 hflex =>
          have h2 := payFlexiblePass_conservation cost.symbols 0 _ _ spend pool1 units1
            _ _ _ _ _ _ h1.2 pool2 units2 hflex
          have h3 := payGenericPass_conservation _ spend pool2 units2 h2.2 p' units h
          exact ⟨by omega, h3.2⟩

theorem payUnits?_conservation (p : ManaPool) (cost : ManaCost) (spend : ManaSpend)
    (p' : ManaPool) (units : Array ManaUnit)
    (h : p.payUnits? cost spend = some (p', units)) :
    p'.total + units.size = p.total ∧
    ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true := by
  have hempty : ∀ u ∈ (#[] : Array ManaUnit), (u.spendPriorityTier spend).isSome = true :=
    fun _ hm => by simp at hm
  unfold payUnits? at h
  split at h
  · exact payUnitsWithAnyType?_conservation p cost spend p' units h
  · split at h
    · exact payUnitsWithAnyColor?_conservation p cost spend p' units h
    · split at h
      · exact payUnitsWithWild?_conservation p cost spend p' units h
      · dsimp only at h
        split at h
        · have h1 := payUnitsNormalNoSL?_conservation p cost spend #[] hempty p' units h
          simpa using h1
        · exact findSnowLegExactPayment?_spec
            (P := fun res => res.1.total + res.2.size = p.total ∧ ∀ u ∈ res.2, (u.spendPriorityTier spend).isSome = true)
            _ _ _ spend p #[] hempty _
            (fun pSL uSL res htot hu hk => by
              rcases res with ⟨rp, ru⟩
              dsimp only
              have hno := payUnitsNormalNoSL?_conservation pSL cost.withoutSnowAndLegendary spend uSL hu rp ru hk
              simp only [Array.size_empty, Nat.add_zero] at htot
              exact ⟨by omega, hno.2⟩)
            (p', units) h

theorem pay?_eq_map_fst (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) :
    p.pay? cost spend = (p.payUnits? cost spend).map Prod.fst := rfl

theorem canPay_iff_pay?_isSome (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) :
    p.canPay cost spend = true ↔ (p.pay? cost spend).isSome = true := Iff.rfl

private def fixedSymbolValue : ManaSymbol → Nat
  | .colored _ | .phyrexian _ | .colorless | .phyrexianColorless | .snow | .legendary => 1
  | .hybrid a b | .hybridPhyrexian a b => if a == b then 1 else 0
  | .colorlessHybrid _ | .twobrid _ | .generic _ | .landDrop | .x => 0

private def flexSymbolValue : ManaSymbol → Nat
  | .twobrid _ => 2
  | .hybrid a b | .hybridPhyrexian a b => if a != b then 1 else 0
  | .colorlessHybrid _ => 1
  | .generic n => n
  | .colored _ | .phyrexian _ | .colorless | .phyrexianColorless | .snow | .legendary | .landDrop | .x => 0

private theorem fixed_add_flex_eq_manaValue (s : ManaSymbol) :
    fixedSymbolValue s + flexSymbolValue s = ManaCost.symbolManaValue s := by
  cases s with
  | hybrid a b | hybridPhyrexian a b =>
    unfold fixedSymbolValue flexSymbolValue ManaCost.symbolManaValue
    by_cases hab : a = b
    · subst hab; simp
    · have hb : (a == b) = false := beq_false_of_ne hab
      have hne : (a != b) = true := bne_iff_ne.mpr hab
      simp [hb, hne]
  | colorlessHybrid _ | generic _ | colored _ | colorless | twobrid _ | phyrexian _
  | phyrexianColorless | snow | landDrop | legendary | x =>
    simp [fixedSymbolValue, flexSymbolValue, ManaCost.symbolManaValue]

private theorem listSum_fixed_add_flex (syms : List ManaSymbol) :
    listSum fixedSymbolValue syms + listSum flexSymbolValue syms =
    listSum ManaCost.symbolManaValue syms := by
  induction syms with
  | nil => rfl
  | cons s rest ih =>
    simp only [listSum]
    have hs := fixed_add_flex_eq_manaValue s
    omega

private def fixedNonSlValue : ManaSymbol → Nat
  | .colored _ | .phyrexian _ | .colorless | .phyrexianColorless => 1
  | .hybrid a b | .hybridPhyrexian a b => if a == b then 1 else 0
  | .snow | .legendary | .colorlessHybrid _ | .twobrid _ | .generic _ | .landDrop | .x => 0

private def slSymbolValue : ManaSymbol → Nat
  | .snow | .legendary => 1
  | _ => 0

private theorem fixedNonSl_add_sl_eq_fixed (s : ManaSymbol) :
    fixedNonSlValue s + slSymbolValue s = fixedSymbolValue s := by
  cases s <;> rfl

private theorem listSum_fixedNonSl_add_sl (syms : List ManaSymbol) :
    listSum fixedNonSlValue syms + listSum slSymbolValue syms =
    listSum fixedSymbolValue syms := by
  induction syms with
  | nil => rfl
  | cons s rest ih =>
    simp only [listSum]
    have hs := fixedNonSl_add_sl_eq_fixed s
    omega

private def slStep (acc : Nat × Nat) (sym : ManaSymbol) : Nat × Nat :=
  match sym with
  | .snow => (acc.1 + 1, acc.2)
  | .legendary => (acc.1, acc.2 + 1)
  | _ => acc

private theorem snowAndLegendaryCounts_fold_sum (syms : List ManaSymbol) (s l : Nat) :
    let res := syms.foldl slStep (s, l)
    res.1 + res.2 = s + l + listSum slSymbolValue syms := by
  induction syms generalizing s l with
  | nil => simp [listSum]
  | cons sym rest ih =>
    cases sym with
    | snow => simp only [List.foldl, slStep, listSum, slSymbolValue]; have h := ih (s + 1) l; omega
    | legendary => simp only [List.foldl, slStep, listSum, slSymbolValue]; have h := ih s (l + 1); omega
    | _ => simp only [List.foldl, slStep, listSum, slSymbolValue]; have h := ih s l; omega

private theorem snowAndLegendaryCounts_eq_fold (syms : Array ManaSymbol) :
    snowAndLegendaryCounts syms = syms.toList.foldl slStep (0, 0) := by
  unfold snowAndLegendaryCounts
  rw [← Array.foldl_toList]
  apply list_foldl_congr
  intro acc sym
  rcases acc with ⟨s, l⟩
  cases sym <;> rfl

private theorem snowAndLegendaryCounts_sum (syms : Array ManaSymbol) :
    let res := snowAndLegendaryCounts syms
    res.1 + res.2 = listSum slSymbolValue syms.toList := by
  rw [snowAndLegendaryCounts_eq_fold]
  simpa using snowAndLegendaryCounts_fold_sum syms.toList 0 0

private theorem coverSnowAndLegendaryCounts_le (snowNeed legNeed : Nat) (spend : ManaSpend)
    (pool : ManaPool) (prefer : ManaUnit → Bool) :
    (coverSnowAndLegendaryCounts snowNeed legNeed spend pool prefer).2 ≤ snowNeed + legNeed := by
  have hempty : ∀ u ∈ (#[] : Array ManaUnit), (u.spendPriorityTier spend).isSome = true :=
    fun _ hm => by simp at hm
  unfold coverSnowAndLegendaryCounts
  split
  · exact Nat.zero_le _
  · split
    · dsimp only
      have h := payWhereUpToPrefer_conservation prefer (·.fromSnow) snowNeed spend pool #[] hempty
      rcases heq : payWhereUpToPrefer prefer (·.fromSnow) snowNeed spend pool #[] with ⟨p', u', n⟩
      rw [heq] at h; dsimp only at h ⊢; omega
    · split
      · dsimp only
        have h := payWhereUpToPrefer_conservation prefer (·.fromLegendary) legNeed spend pool #[] hempty
        rcases heq : payWhereUpToPrefer prefer (·.fromLegendary) legNeed spend pool #[] with ⟨p', u', n⟩
        rw [heq] at h; dsimp only at h ⊢; omega
      · dsimp only
        let isSnowOnly (u : ManaUnit) : Bool := u.fromSnow && !u.fromLegendary
        let isLegOnly (u : ManaUnit) : Bool := u.fromLegendary && !u.fromSnow
        let isBoth (u : ManaUnit) : Bool := u.fromSnow && u.fromLegendary
        let isNonGenOnly (u : ManaUnit) : Bool := u.restriction == some .cantPayGeneric && !spend.forGeneric
        have h1 := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isSnowOnly u) snowNeed spend pool #[] hempty
        rcases h1eq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isSnowOnly u) snowNeed spend pool #[] with ⟨p1, _, csPaid⟩
        rw [h1eq] at h1
        dsimp only at h1 ⊢
        have h2 := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isLegOnly u) legNeed spend p1 #[] hempty
        rcases h2eq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isLegOnly u) legNeed spend p1 #[] with ⟨p2, _, clPaid⟩
        rw [h2eq] at h2
        dsimp only at h2 ⊢
        let s1 := snowNeed - csPaid
        let l1 := legNeed - clPaid
        let uS := countUsableWhere p2 (fun u => !isNonGenOnly u && isSnowOnly u) spend
        let uL := countUsableWhere p2 (fun u => !isNonGenOnly u && isLegOnly u) spend
        have h3a := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isBoth u) (s1 - uS) spend p2 #[] hempty
        rcases h3aeq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (s1 - uS) spend p2 #[] with ⟨p3a, _, cb1⟩
        rw [h3aeq] at h3a
        dsimp only at h3a ⊢
        have h3b := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isBoth u) (l1 - uL) spend p3a #[] hempty
        rcases h3beq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (l1 - uL) spend p3a #[] with ⟨p3b, _, cb2⟩
        rw [h3beq] at h3b
        dsimp only at h3b ⊢
        have h3c := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isBoth u) (s1 - cb1) spend p3b #[] hempty
        rcases h3ceq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (s1 - cb1) spend p3b #[] with ⟨p3c, _, cb3⟩
        rw [h3ceq] at h3c
        dsimp only at h3c ⊢
        have h3d := payWhereUpToPrefer_conservation prefer (fun u => isNonGenOnly u && isBoth u) (l1 - cb2) spend p3c #[] hempty
        rcases h3deq : payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (l1 - cb2) spend p3c #[] with ⟨p3d, _, cb4⟩
        rw [h3deq] at h3d
        dsimp only at h3d ⊢
        have h4 := payWhereUpToPrefer_conservation prefer isSnowOnly (s1 - cb1 - cb3) spend p3d #[] hempty
        rcases h4eq : payWhereUpToPrefer prefer isSnowOnly (s1 - cb1 - cb3) spend p3d #[] with ⟨p4, _, usPaid⟩
        rw [h4eq] at h4
        dsimp only at h4 ⊢
        have h5 := payWhereUpToPrefer_conservation prefer isLegOnly (l1 - cb2 - cb4) spend p4 #[] hempty
        rcases h5eq : payWhereUpToPrefer prefer isLegOnly (l1 - cb2 - cb4) spend p4 #[] with ⟨p5, _, ulPaid⟩
        rw [h5eq] at h5
        dsimp only at h5 ⊢
        have h6 := payWhereUpToPrefer_conservation prefer isBoth
          ((s1 - cb1 - cb3 - usPaid) + (l1 - cb2 - cb4 - ulPaid)) spend p5 #[] hempty
        rcases h6eq : payWhereUpToPrefer prefer isBoth
          ((s1 - cb1 - cb3 - usPaid) + (l1 - cb2 - cb4 - ulPaid)) spend p5 #[] with ⟨p6, _, ubPaid⟩
        rw [h6eq] at h6
        dsimp only at h6 ⊢
        omega

private theorem stepSnowLegBucketCover_le (pred : ManaUnit → Bool) (isS isL : Bool)
    (spend : ManaSpend) (fullMV totalCap bound : Nat)
    (cont : ManaPool → Nat → Nat → Nat → Nat → Nat → Nat)
    (hcont : ∀ p pk cs cl ct b, pk + ct = totalCap → b ≤ bound → cont p pk cs cl ct b ≤ bound)
    (maxRem : Nat) (curPool : ManaPool) (picked capS capL capTot best : Nat)
    (hcap : picked + capTot = totalCap) (hbest : best ≤ bound) :
    stepSnowLegBucketCover pred isS isL spend fullMV maxRem curPool picked capS capL capTot best cont ≤ bound := by
  induction maxRem generalizing curPool picked capS capL capTot best with
  | zero =>
    unfold stepSnowLegBucketCover
    split
    · exact hbest
    · dsimp only
      have h1 := hcont curPool picked capS capL capTot best hcap hbest
      split
      · exact h1
      · exact h1
  | succ maxRem' ih =>
    unfold stepSnowLegBucketCover
    split
    · exact hbest
    · dsimp only
      have h1 := hcont curPool picked capS capL capTot best hcap hbest
      split
      · exact h1
      · split
        · exact h1
        · rename_i hne0
          have hctPos : 0 < capTot := by
            cases capTot with
            | zero => simp at hne0
            | succ _ => exact Nat.succ_pos _
          split
          · split
            · exact h1
            · cases curPool.spendOneWhereUnit? pred spend with
              | none => exact h1
              | some r => exact ih r.1 (picked + 1) (capS - 1) capL (capTot - 1) _ (by omega) h1
          · split
            · split
              · exact h1
              · cases curPool.spendOneWhereUnit? pred spend with
                | none => exact h1
                | some r => exact ih r.1 (picked + 1) capS (capL - 1) (capTot - 1) _ (by omega) h1
            · split
              · cases curPool.spendOneWhereUnit? pred spend with
                | none => exact h1
                | some r => exact ih r.1 (picked + 1) capS capL (capTot - 1) _ (by omega) h1
              · exact h1

private theorem coverSnowLegMaxGo_le (buckets : Array (SnowLegBucketKey × Nat))
    (remCost : ManaCost) (spend : ManaSpend) (fullMV : Nat)
    (coverRem : ManaPool → Nat) (totalCap remBound : Nat)
    (hrem : ∀ p', coverRem p' ≤ remBound)
    (idx : Nat) (curPool : ManaPool) (picked capS capL capTot best : Nat)
    (hcap : picked + capTot = totalCap) (hbest : best ≤ totalCap + remBound) :
    coverSnowLegMaxGo buckets remCost spend fullMV coverRem idx curPool picked capS capL capTot best ≤
      totalCap + remBound := by
  unfold coverSnowLegMaxGo
  split
  · exact hbest
  · split
    · have hcur := hrem curPool
      exact Nat.max_le.mpr ⟨hbest, by omega⟩
    · split
      · rename_i h
        dsimp only
        apply stepSnowLegBucketCover_le _ _ _ spend fullMV totalCap (totalCap + remBound) _ _ _ _ _ _ _ _ _ hcap hbest
        intro p1 pk1 cs1 cl1 ct1 b1 hcap1 hb1
        exact coverSnowLegMaxGo_le buckets remCost spend fullMV coverRem totalCap remBound hrem
          (idx + 1) p1 pk1 cs1 cl1 ct1 b1 hcap1 hb1
      · have hcur := hrem curPool
        exact Nat.max_le.mpr ⟨hbest, by omega⟩
termination_by buckets.size - idx

private theorem coverSnowLegMax_le (snowNeed legNeed : Nat) (remCost : ManaCost) (fullMV : Nat)
    (spend : ManaSpend) (pool : ManaPool) (coverRem : ManaPool → Nat) (remBound : Nat)
    (hrem : ∀ p', coverRem p' ≤ remBound) :
    coverSnowLegMax snowNeed legNeed remCost fullMV spend pool coverRem ≤
      snowNeed + legNeed + remBound := by
  unfold coverSnowLegMax
  dsimp only
  have hfastSL := coverSnowAndLegendaryCounts_le snowNeed legNeed spend pool
    (fun u => !remCostDemandsType remCost spend u.mana)
  rcases hfast : coverSnowAndLegendaryCounts snowNeed legNeed spend pool
      (fun u => !remCostDemandsType remCost spend u.mana) with ⟨pFast, slFast⟩
  rw [hfast] at hfastSL
  dsimp only at hfastSL ⊢
  have hfastRem := hrem pFast
  have hfastBound : slFast + coverRem pFast ≤ snowNeed + legNeed + remBound := by omega
  split
  · exact hfastBound
  · exact coverSnowLegMaxGo_le _ remCost spend fullMV coverRem (snowNeed + legNeed) remBound hrem
      0 pool 0 snowNeed legNeed (snowNeed + legNeed) (slFast + coverRem pFast) (by omega) hfastBound

private theorem listSum_filter_nonSl_add_sl (syms : List ManaSymbol) :
    listSum ManaCost.symbolManaValue (syms.filter fun | .snow | .legendary => false | _ => true) +
    listSum slSymbolValue syms = listSum ManaCost.symbolManaValue syms := by
  induction syms with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp only [List.filter, listSum, slSymbolValue, ManaCost.symbolManaValue] at ih ⊢ <;> omega

private theorem manaValue_withoutSnowAndLegendary_add (cost : ManaCost) :
    cost.withoutSnowAndLegendary.manaValue +
      (snowAndLegendaryCounts cost.symbols).1 + (snowAndLegendaryCounts cost.symbols).2 =
    cost.manaValue := by
  have hmv := ManaCost.manaValue_eq_listSum cost
  have hmvRem := ManaCost.manaValue_eq_listSum cost.withoutSnowAndLegendary
  have hsl := snowAndLegendaryCounts_sum cost.symbols
  have hfilt : cost.withoutSnowAndLegendary.symbols.toList =
      cost.symbols.toList.filter fun | .snow | .legendary => false | _ => true := by
    unfold ManaCost.withoutSnowAndLegendary
    rw [Array.toList_filter]
    apply List.filter_congr
    intro s _
    cases s <;> rfl
  have hsum := listSum_filter_nonSl_add_sl cost.symbols.toList
  rw [hfilt] at hmvRem
  omega

private theorem coverFixedPass_le (syms : Array ManaSymbol) (idx : Nat) (spend : ManaSpend)
    (pool : ManaPool) (fixedPaid : Nat) :
    (coverFixedPass syms idx spend pool fixedPaid).2 ≤
      fixedPaid + listSum fixedNonSlValue (syms.toList.drop idx) := by
  unfold coverFixedPass
  split
  · next hidx =>
    have hiList : idx < syms.toList.length := by simpa using hidx
    have hdrop : syms.toList.drop idx = syms[idx]'hidx :: syms.toList.drop (idx + 1) := by
      simpa [Array.getElem_toList] using List.drop_eq_getElem_cons hiList
    rw [hdrop]
    simp only [listSum]
    cases hsym : syms[idx]'hidx with
    | colored c | phyrexian c =>
      dsimp only
      simp only [fixedNonSlValue]
      cases pool.spendOne? (.colored c) spend with
      | none =>
        dsimp only
        have hrec := coverFixedPass_le syms (idx + 1) spend pool fixedPaid
        omega
      | some p' =>
        dsimp only
        have hrec := coverFixedPass_le syms (idx + 1) spend p' (fixedPaid + 1)
        omega
    | colorless | phyrexianColorless =>
      dsimp only
      simp only [fixedNonSlValue]
      cases pool.spendOne? .colorless spend with
      | none =>
        dsimp only
        have hrec := coverFixedPass_le syms (idx + 1) spend pool fixedPaid
        omega
      | some p' =>
        dsimp only
        have hrec := coverFixedPass_le syms (idx + 1) spend p' (fixedPaid + 1)
        omega
    | hybrid a b | hybridPhyrexian a b =>
      dsimp only
      simp only [fixedNonSlValue]
      split
      · cases pool.spendOne? (.colored a) spend with
        | none =>
          dsimp only
          have hrec := coverFixedPass_le syms (idx + 1) spend pool fixedPaid
          omega
        | some p' =>
          dsimp only
          have hrec := coverFixedPass_le syms (idx + 1) spend p' (fixedPaid + 1)
          omega
      · have hrec := coverFixedPass_le syms (idx + 1) spend pool fixedPaid
        omega
    | snow | legendary | colorlessHybrid _ | twobrid _ | generic _ | landDrop | x =>
      dsimp only
      simp only [fixedNonSlValue]
      have hrec := coverFixedPass_le syms (idx + 1) spend pool fixedPaid
      omega
  · next hge =>
    have hdrop : syms.toList.drop idx = [] :=
      List.drop_eq_nil_of_le (by simp only [Array.length_toList]; omega)
    rw [hdrop]
    simp [listSum]
termination_by syms.size - idx

private def groupFlexibleStep
    (acc : Array (Color × Nat) × Array (ManaType × ManaType × Nat) × Nat) (s : ManaSymbol) :
    Array (Color × Nat) × Array (ManaType × ManaType × Nat) × Nat :=
  let (twobrids, hybrids, genericNeed) := acc
  match s with
  | .twobrid c =>
    match h : twobrids.findIdx? (fun (c', _) => c' == c) with
    | some i =>
      have hi : i < twobrids.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
      let (_, k) := twobrids[i]'hi
      (twobrids.set i (c, k + 1) hi, hybrids, genericNeed)
    | none => (twobrids.push (c, 1), hybrids, genericNeed)
  | .hybrid a b | .hybridPhyrexian a b =>
    if a != b then
      match h : hybrids.findIdx? (fun (a', b', _) => a' == .colored a && b' == .colored b) with
      | some i =>
        have hi : i < hybrids.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
        let (_, _, k) := hybrids[i]'hi
        (twobrids, hybrids.set i (.colored a, .colored b, k + 1) hi, genericNeed)
      | none => (twobrids, hybrids.push (.colored a, .colored b, 1), genericNeed)
    else (twobrids, hybrids, genericNeed)
  | .colorlessHybrid c =>
    match h : hybrids.findIdx? (fun (a', b', _) => a' == .colorless && b' == .colored c) with
    | some i =>
      have hi : i < hybrids.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
      let (_, _, k) := hybrids[i]'hi
      (twobrids, hybrids.set i (.colorless, .colored c, k + 1) hi, genericNeed)
    | none => (twobrids, hybrids.push (.colorless, .colored c, 1), genericNeed)
  | .generic n => (twobrids, hybrids, genericNeed + n)
  | _ => (twobrids, hybrids, genericNeed)

private theorem groupFlexibleSymbols_fold_sum (syms : List ManaSymbol)
    (twobrids : Array (Color × Nat)) (hybrids : Array (ManaType × ManaType × Nat))
    (genericNeed : Nat) :
    let res := syms.foldl groupFlexibleStep (twobrids, hybrids, genericNeed)
    2 * listSum Prod.snd res.1.toList +
      listSum (fun x => x.2.2) res.2.1.toList + res.2.2 =
    2 * listSum Prod.snd twobrids.toList +
      listSum (fun x => x.2.2) hybrids.toList + genericNeed +
      listSum flexSymbolValue syms := by
  induction syms generalizing twobrids hybrids genericNeed with
  | nil => simp [listSum]
  | cons s rest ih =>
    simp only [List.foldl_cons, listSum]
    cases s with
    | twobrid c =>
      simp only [groupFlexibleStep]
      split
      · next i hf =>
        have hi : i < twobrids.size := (Array.findIdx?_eq_some_iff_getElem.mp hf).1
        have hiList : i < twobrids.toList.length := by simpa using hi
        have hrec := ih (twobrids.set i (c, (twobrids[i]'hi).2 + 1) hi) hybrids genericNeed
        have hset := listSum_set Prod.snd twobrids.toList i (c, (twobrids[i]'hi).2 + 1) hiList
        have hget : (twobrids.toList[i]'hiList).2 = (twobrids[i]'hi).2 := by
          simp [Array.getElem_toList]
        rw [hget] at hset
        rw [Array.toList_set] at hrec
        dsimp only at hrec hset ⊢
        simp only [flexSymbolValue] at *
        omega
      · have hrec := ih (twobrids.push (c, 1)) hybrids genericNeed
        dsimp only at hrec ⊢
        simp only [Array.toList_push, listSum_append, listSum, flexSymbolValue] at hrec ⊢
        omega
    | hybrid a b | hybridPhyrexian a b =>
      simp only [groupFlexibleStep]
      by_cases hne : (a != b) = true
      · simp only [hne, ↓reduceIte, flexSymbolValue]
        split
        · next i hf =>
          have hi : i < hybrids.size := (Array.findIdx?_eq_some_iff_getElem.mp hf).1
          have hiList : i < hybrids.toList.length := by simpa using hi
          rcases hval : hybrids[i]'hi with ⟨a', b', k⟩
          have hget : hybrids.toList[i]'hiList = (a', b', k) := by
            simpa [Array.getElem_toList] using hval
          have hset := listSum_set (fun x : ManaType × ManaType × Nat => x.2.2) hybrids.toList i
            (.colored a, .colored b, k + 1) hiList
          rw [hget] at hset
          rw [ih]
          rw [Array.toList_set]
          dsimp only at hset ⊢
          omega
        · have hrec := ih twobrids (hybrids.push (.colored a, .colored b, 1)) genericNeed
          dsimp only at hrec ⊢
          simp only [Array.toList_push, listSum_append, listSum] at hrec ⊢
          omega
      · have hf : (a != b) = false := Bool.eq_false_iff.mpr hne
        simp only [hf, Bool.false_eq_true, ↓reduceIte, flexSymbolValue]
        have hrec := ih twobrids hybrids genericNeed
        dsimp only at hrec ⊢
        omega
    | colorlessHybrid c =>
      simp only [groupFlexibleStep, flexSymbolValue]
      split
      · next i hf =>
        have hi : i < hybrids.size := (Array.findIdx?_eq_some_iff_getElem.mp hf).1
        have hiList : i < hybrids.toList.length := by simpa using hi
        rcases hval : hybrids[i]'hi with ⟨a', b', k⟩
        have hget : hybrids.toList[i]'hiList = (a', b', k) := by
          simpa [Array.getElem_toList] using hval
        have hset := listSum_set (fun x : ManaType × ManaType × Nat => x.2.2) hybrids.toList i
          (.colorless, .colored c, k + 1) hiList
        rw [hget] at hset
        rw [ih]
        rw [Array.toList_set]
        dsimp only at hset ⊢
        omega
      · have hrec := ih twobrids (hybrids.push (.colorless, .colored c, 1)) genericNeed
        dsimp only at hrec ⊢
        simp only [Array.toList_push, listSum_append, listSum] at hrec ⊢
        omega
    | generic n =>
      simp only [groupFlexibleStep]
      have hrec := ih twobrids hybrids (genericNeed + n)
      dsimp only at hrec ⊢
      simp only [flexSymbolValue] at *
      omega
    | colored _ | colorless | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      simp only [groupFlexibleStep]
      have hrec := ih twobrids hybrids genericNeed
      dsimp only at hrec ⊢
      simp only [flexSymbolValue] at *
      omega

private theorem groupFlexibleSymbols_eq_fold (cost : ManaCost) :
    groupFlexibleSymbols cost =
      cost.symbols.toList.foldl groupFlexibleStep (#[], #[], 0) := by
  unfold groupFlexibleSymbols
  rw [← Array.foldl_toList]
  apply list_foldl_congr
  intro acc s
  rcases acc with ⟨twobrids, hybrids, genericNeed⟩
  cases s with
  | twobrid c =>
    simp only [groupFlexibleStep]
    split
    · next i1 h1 =>
      split
      · next i2 h2 =>
        have hEq : i1 = i2 := Option.some.inj (h1.symm.trans h2)
        subst hEq
        rfl
      · next h2 =>
        have hcontra := h1.symm.trans h2
        cases hcontra
    · next h1 =>
      split
      · next i2 h2 =>
        have hcontra := h1.symm.trans h2
        cases hcontra
      · rfl
  | hybrid a b | hybridPhyrexian a b =>
    simp only [groupFlexibleStep]
    by_cases hne : (a != b) = true
    · simp only [hne, ↓reduceIte]
      split
      · next i1 h1 =>
        split
        · next i2 h2 =>
          have hEq : i1 = i2 := Option.some.inj (h1.symm.trans h2)
          subst hEq
          rfl
        · next h2 =>
          have hcontra := h1.symm.trans h2
          cases hcontra
      · next h1 =>
        split
        · next i2 h2 =>
          have hcontra := h1.symm.trans h2
          cases hcontra
        · rfl
    · simp [hne]
  | colorlessHybrid c =>
    simp only [groupFlexibleStep]
    split
    · next i1 h1 =>
      split
      · next i2 h2 =>
        have hEq : i1 = i2 := Option.some.inj (h1.symm.trans h2)
        subst hEq
        rfl
      · next h2 =>
        have hcontra := h1.symm.trans h2
        cases hcontra
    · next h1 =>
      split
      · next i2 h2 =>
        have hcontra := h1.symm.trans h2
        cases hcontra
      · rfl
  | generic _ | colored _ | colorless | phyrexian _
  | phyrexianColorless | snow | landDrop | legendary | x => rfl

private theorem groupFlexibleSymbols_sum (cost : ManaCost) :
    2 * listSum Prod.snd (groupFlexibleSymbols cost).1.toList +
      listSum (fun x => x.2.2) (groupFlexibleSymbols cost).2.1.toList +
      (groupFlexibleSymbols cost).2.2 =
    listSum flexSymbolValue cost.symbols.toList := by
  rw [groupFlexibleSymbols_eq_fold]
  have h := groupFlexibleSymbols_fold_sum cost.symbols.toList #[] #[] 0
  simpa [listSum] using h

private theorem solveHybridsCoverLoop_le (limit paidSoFar remCap maxA m : Nat)
    (a b : ManaType) (cc : ColorCounts) (step : ColorCounts → Nat → Nat)
    (bound : Nat)
    (hstep : ∀ cc' cur, cur ≤ bound → step cc' cur ≤ bound)
    (off curBest : Nat) (hcur : curBest ≤ bound) :
    solveHybridsCoverLoop limit paidSoFar remCap maxA m a b cc step off curBest ≤ bound := by
  unfold solveHybridsCoverLoop
  split
  · split
    · exact hcur
    · exact solveHybridsCoverLoop_le limit paidSoFar remCap maxA m a b cc step bound hstep
        (off + 1) (step _ curBest) (hstep _ curBest hcur)
  · exact hcur
termination_by limit - off

private theorem solveHybridsCover_le (hybrids : List (ManaType × ManaType × Nat))
    (cc : ColorCounts) (paidSoFar remCap best bound : Nat)
    (hbest : best ≤ bound)
    (hcap : paidSoFar + remCap ≤ bound)
    (hsum : listSum (fun x => x.2.2) hybrids ≤ remCap) :
    solveHybridsCover hybrids cc paidSoFar remCap best ≤ bound := by
  induction hybrids generalizing cc paidSoFar remCap best with
  | nil =>
    unfold solveHybridsCover
    split
    · exact hbest
    · exact Nat.max_le.mpr ⟨hbest, by omega⟩
  | cons hd rest ih =>
    rcases hd with ⟨a, b, k⟩
    simp only [listSum] at hsum
    unfold solveHybridsCover
    split
    · exact hbest
    · dsimp only
      split
      · exact ih cc paidSoFar (remCap - k) best hbest (by omega) (by omega)
      · apply solveHybridsCoverLoop_le _ _ _ _ _ _ _ _ _ bound _ 0 best hbest
        intro cc' cur hcur
        have hm : Nat.min k (cc.getType a + cc.getType b) ≤ k := Nat.min_le_left _ _
        exact ih cc' (paidSoFar + Nat.min k (cc.getType a + cc.getType b)) (remCap - k) cur
          hcur (by omega) (by omega)

private theorem solveTwobridsCoverLoop_le (limit maxPossible maxJ : Nat)
    (step : Nat → Nat → Nat) (bound : Nat)
    (hstep : ∀ j cur, j ≤ maxJ → cur ≤ bound → step j cur ≤ bound)
    (off curBest : Nat) (hcur : curBest ≤ bound) :
    solveTwobridsCoverLoop limit maxPossible maxJ step off curBest ≤ bound := by
  unfold solveTwobridsCoverLoop
  split
  · split
    · exact hcur
    · exact solveTwobridsCoverLoop_le limit maxPossible maxJ step bound hstep
        (off + 1) (step (maxJ - off) curBest) (hstep (maxJ - off) curBest (Nat.sub_le _ _) hcur)
  · exact hcur
termination_by limit - off

private theorem solveTwobridsCover_le (twobrids : List (Color × Nat))
    (hybrids : List (ManaType × ManaType × Nat)) (totalHybrids : Nat)
    (cc : ColorCounts) (totalRem paidSoFar genericNeed maxPossible best bound : Nat)
    (htot : listSum (fun x => x.2.2) hybrids ≤ totalHybrids)
    (hbest : best ≤ bound)
    (hbudget : paidSoFar + 2 * listSum Prod.snd twobrids + totalHybrids + genericNeed ≤ bound) :
    solveTwobridsCover twobrids hybrids totalHybrids cc totalRem paidSoFar genericNeed
      maxPossible best ≤ bound := by
  induction twobrids generalizing cc totalRem paidSoFar genericNeed best with
  | nil =>
    simp only [listSum, Nat.mul_zero, Nat.add_zero] at hbudget
    unfold solveTwobridsCover
    split
    · exact hbest
    · dsimp only
      have hmaxH : solveHybridsCover hybrids cc 0 totalHybrids 0 ≤ totalHybrids :=
        solveHybridsCover_le hybrids cc 0 totalHybrids 0 totalHybrids
          (Nat.zero_le _) (by omega) htot
      have hextra : Nat.min totalRem (solveHybridsCover hybrids cc 0 totalHybrids 0 + genericNeed) ≤
          totalHybrids + genericNeed := by
        have h1 : Nat.min totalRem (solveHybridsCover hybrids cc 0 totalHybrids 0 + genericNeed) ≤
            solveHybridsCover hybrids cc 0 totalHybrids 0 + genericNeed := Nat.min_le_right _ _
        omega
      exact Nat.max_le.mpr ⟨hbest, by omega⟩
  | cons hd rest ih =>
    rcases hd with ⟨c, k⟩
    simp only [listSum] at hbudget
    unfold solveTwobridsCover
    split
    · exact hbest
    · dsimp only
      apply solveTwobridsCoverLoop_le _ _ _ _ bound _ 0 best hbest
      intro j cur hj hcur
      have hjk : j ≤ k := Nat.le_trans hj (Nat.min_le_left _ _)
      exact ih (cc.sub c j) (totalRem - j) (paidSoFar + 2 * j)
        (genericNeed + 2 * (k - j)) cur hcur (by omega)

private theorem coveredManaNormalNoSL_le (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) :
    coveredManaNormalNoSL p cost spend ≤ cost.manaValue := by
  unfold coveredManaNormalNoSL
  dsimp only
  have hfixed0 := coverFixedPass_le cost.symbols 0 spend p 0
  simp only [List.drop_zero, Nat.zero_add] at hfixed0
  have hfixedSplit := listSum_fixedNonSl_add_sl cost.symbols.toList
  have hfixed : (coverFixedPass cost.symbols 0 spend p 0).2 ≤
      listSum fixedSymbolValue cost.symbols.toList := by omega
  have hflex := groupFlexibleSymbols_sum cost
  have hsplit := listSum_fixed_add_flex cost.symbols.toList
  have hmv := ManaCost.manaValue_eq_listSum cost
  rcases hgrp : groupFlexibleSymbols cost with ⟨twobrids, hybrids, baseGeneric⟩
  rw [hgrp] at hflex
  dsimp only at hflex ⊢
  split
  · refine Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) ?_
    omega
  · split
    · apply solveTwobridsCover_le
      · rw [← Array.foldl_toList,
          list_foldl_congr (fun acc (x : ManaType × ManaType × Nat) => acc + x.2.2) hybrids.toList 0
            (fun acc x => by rcases x with ⟨_, _, k⟩; rfl),
          foldl_add_eq_listSum, Nat.zero_add]
        exact Nat.le_refl _
      · omega
      · rw [← Array.foldl_toList,
          list_foldl_congr (fun acc (x : ManaType × ManaType × Nat) => acc + x.2.2) hybrids.toList 0
            (fun acc x => by rcases x with ⟨_, _, k⟩; rfl),
          foldl_add_eq_listSum, Nat.zero_add]
        omega
    · refine Nat.le_trans (Nat.min_le_left _ _) ?_
      apply solveTwobridsCover_le
      · rw [← Array.foldl_toList,
          list_foldl_congr (fun acc (x : ManaType × ManaType × Nat) => acc + x.2.2) hybrids.toList 0
            (fun acc x => by rcases x with ⟨_, _, k⟩; rfl),
          foldl_add_eq_listSum, Nat.zero_add]
        exact Nat.le_refl _
      · omega
      · rw [← Array.foldl_toList,
          list_foldl_congr (fun acc (x : ManaType × ManaType × Nat) => acc + x.2.2) hybrids.toList 0
            (fun acc x => by rcases x with ⟨_, _, k⟩; rfl),
          foldl_add_eq_listSum, Nat.zero_add]
        omega

theorem coveredMana_le_manaValue (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) :
    p.coveredMana cost spend ≤ cost.manaValue := by
  unfold coveredMana
  split
  · exact Nat.min_le_right _ _
  · split
    · exact Nat.min_le_right _ _
    · split
      · exact Nat.min_le_right _ _
      · dsimp only
        split
        · exact coveredManaNormalNoSL_le p cost spend
        · have hcov := coverSnowLegMax_le (snowAndLegendaryCounts cost.symbols).1
            (snowAndLegendaryCounts cost.symbols).2 cost.withoutSnowAndLegendary cost.manaValue
            spend p (fun pRem => coveredManaNormalNoSL pRem cost.withoutSnowAndLegendary spend)
            cost.withoutSnowAndLegendary.manaValue
            (fun pRem => coveredManaNormalNoSL_le pRem cost.withoutSnowAndLegendary spend)
          have hmv := manaValue_withoutSnowAndLegendary_add cost
          omega

end ManaPool

/-! ### `ManaOutput` -/

namespace ManaOutput

private theorem multisetChoicesLoop_mem (ts : Array ManaType) (acc : Array ManaType)
    (go : Nat → Array ManaType → Array (Array ManaType))
    (rem' : Nat)
    (hgo : ∀ idx acc', acc'.size = acc.size + 1 → (∀ t ∈ acc', t ∈ ts) →
      ∀ m ∈ go idx acc', m.size = acc'.size + rem' ∧ ∀ t ∈ m, t ∈ ts)
    (hacc : ∀ t ∈ acc, t ∈ ts)
    (idx : Nat) (out : Array (Array ManaType))
    (hout : ∀ m ∈ out, m.size = acc.size + (rem' + 1) ∧ ∀ t ∈ m, t ∈ ts) :
    ∀ m ∈ multisetChoicesLoop ts acc go idx out,
      m.size = acc.size + (rem' + 1) ∧ ∀ t ∈ m, t ∈ ts := by
  unfold multisetChoicesLoop
  split
  · next hidx =>
    apply multisetChoicesLoop_mem ts acc go rem' hgo hacc (idx + 1)
    intro m hm
    rcases Array.mem_append.mp hm with hprev | hsub
    · exact hout m hprev
    · have hpush_mem : ∀ t ∈ acc.push (ts[idx]'hidx), t ∈ ts := by
        intro t ht
        rcases Array.mem_push.mp ht with ha | rfl
        · exact hacc t ha
        · exact Array.getElem_mem hidx
      have hres := hgo idx (acc.push (ts[idx]'hidx)) (by simp) hpush_mem m hsub
      exact ⟨by simp [Array.size_push] at hres; omega, hres.2⟩
  · exact hout
termination_by ts.size - idx

private theorem multisetChoicesGo_mem (ts : Array ManaType) (startIdx rem : Nat)
    (acc : Array ManaType) (hacc : ∀ t ∈ acc, t ∈ ts) :
    ∀ m ∈ multisetChoicesGo ts startIdx rem acc,
      m.size = acc.size + rem ∧ ∀ t ∈ m, t ∈ ts := by
  induction rem generalizing startIdx acc with
  | zero =>
    unfold multisetChoicesGo
    intro m hm
    have hEq : m = acc := by simpa using hm
    subst hEq
    exact ⟨by omega, hacc⟩
  | succ rem' ih =>
    unfold multisetChoicesGo
    exact multisetChoicesLoop_mem ts acc
      (fun idx acc' => multisetChoicesGo ts idx rem' acc') rem'
      (fun idx acc' _ hacc' => ih idx acc' hacc')
      hacc startIdx #[] (fun _ hm => by simp at hm)

private theorem multisetChoices_mem (ts : Array ManaType) (n : Nat)
    (m : Array ManaType) (hm : m ∈ multisetChoices ts n) :
    m.size = n ∧ ∀ t ∈ m, t ∈ ts := by
  unfold multisetChoices at hm
  split at hm
  · next h0 =>
    have hn : n = 0 := eq_of_beq h0
    subst hn
    have hEq : m = #[] := by simpa using hm
    subst hEq
    exact ⟨rfl, fun _ ht => by simp at ht⟩
  · split at hm
    · simp at hm
    · have hres := multisetChoicesGo_mem ts 0 n #[] (fun _ ht => by simp at ht) m hm
      simpa using hres

private theorem filter_beq_length_of_pairwise :
    ∀ (l : List ManaType) (t : ManaType), l.Pairwise (· ≠ ·) → t ∈ l →
      (l.filter (· == t)).length = 1
  | [], _, _, hmem => by cases hmem
  | x :: xs, t, hpw, hmem => by
    have ⟨hxnot, hxs⟩ := List.pairwise_cons.mp hpw
    cases List.mem_cons.mp hmem with
    | inl hEq =>
      subst hEq
      have hzero : (xs.filter (· == t)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro y hy hbeq
        exact hxnot y hy (eq_of_beq hbeq).symm
      simp [hzero]
    | inr htail =>
      have hne : (x == t) = false := by
        cases h : (x == t)
        · rfl
        · exact absurd (eq_of_beq h) (hxnot t htail)
      simp [hne, filter_beq_length_of_pairwise xs t hxs htail]

private theorem distinctChoicesLoop_mem (ts : Array ManaType) (acc : Array ManaType)
    (go : Nat → Array ManaType → Array (Array ManaType))
    (rem' : Nat)
    (hgo : ∀ idx acc', acc'.size = acc.size + 1 → (∀ t ∈ acc', t ∈ ts) → acc'.toList.Pairwise (· ≠ ·) →
      ∀ m ∈ go idx acc', m.size = acc'.size + rem' ∧ (∀ t ∈ m, t ∈ ts) ∧ m.toList.Pairwise (· ≠ ·))
    (hacc : ∀ t ∈ acc, t ∈ ts) (hpw : acc.toList.Pairwise (· ≠ ·))
    (idx : Nat) (out : Array (Array ManaType))
    (hout : ∀ m ∈ out, m.size = acc.size + (rem' + 1) ∧ (∀ t ∈ m, t ∈ ts) ∧ m.toList.Pairwise (· ≠ ·)) :
    ∀ m ∈ distinctChoicesLoop ts acc go idx out,
      m.size = acc.size + (rem' + 1) ∧ (∀ t ∈ m, t ∈ ts) ∧ m.toList.Pairwise (· ≠ ·) := by
  unfold distinctChoicesLoop
  split
  · next hidx =>
    apply distinctChoicesLoop_mem ts acc go rem' hgo hacc hpw (idx + 1)
    intro m hm
    split at hm
    · exact hout m hm
    · next hnotc =>
      rcases Array.mem_append.mp hm with hprev | hsub
      · exact hout m hprev
      · have hpush_mem : ∀ t ∈ acc.push (ts[idx]'hidx), t ∈ ts := by
          intro t ht
          rcases Array.mem_push.mp ht with ha | rfl
          · exact hacc t ha
          · exact Array.getElem_mem hidx
        have hnotmem : ts[idx]'hidx ∉ acc.toList := by
          intro hmemL
          exact hnotc (Array.contains_iff_mem.mpr (Array.mem_def.mpr hmemL))
        have hpush_pw : (acc.push (ts[idx]'hidx)).toList.Pairwise (· ≠ ·) := by
          rw [Array.toList_push]
          exact List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; intro hEq; subst hEq; exact hnotmem hx⟩
        have hres := hgo (idx + 1) (acc.push (ts[idx]'hidx)) (by simp) hpush_mem hpush_pw m hsub
        exact ⟨by simp [Array.size_push] at hres; omega, hres.2⟩
  · exact hout
termination_by ts.size - idx

private theorem distinctChoicesGo_mem (ts : Array ManaType) (startIdx rem : Nat)
    (acc : Array ManaType) (hacc : ∀ t ∈ acc, t ∈ ts) (hpw : acc.toList.Pairwise (· ≠ ·)) :
    ∀ m ∈ distinctChoicesGo ts startIdx rem acc,
      m.size = acc.size + rem ∧ (∀ t ∈ m, t ∈ ts) ∧ m.toList.Pairwise (· ≠ ·) := by
  induction rem generalizing startIdx acc with
  | zero =>
    unfold distinctChoicesGo
    intro m hm
    have hEq : m = acc := by simpa using hm
    subst hEq
    exact ⟨by omega, hacc, hpw⟩
  | succ rem' ih =>
    unfold distinctChoicesGo
    exact distinctChoicesLoop_mem ts acc
      (fun idx acc' => distinctChoicesGo ts idx rem' acc') rem'
      (fun idx acc' _ hacc' hpw' => ih idx acc' hacc' hpw')
      hacc hpw startIdx #[] (fun _ hm => by simp at hm)

private theorem distinctChoices_mem (ts : Array ManaType) (n : Nat)
    (m : Array ManaType) (hm : m ∈ distinctChoices ts n) :
    m.size = n ∧ (∀ t ∈ m, t ∈ ts) ∧ m.toList.Pairwise (· ≠ ·) := by
  unfold distinctChoices at hm
  split at hm
  · next h0 =>
    have hn : n = 0 := eq_of_beq h0
    subst hn
    have hEq : m = #[] := by simpa using hm
    subst hEq
    exact ⟨rfl, fun _ ht => by simp at ht, List.Pairwise.nil⟩
  · split at hm
    · simp at hm
    · have hres := distinctChoicesGo_mem ts 0 n #[] (fun _ ht => by simp at ht) List.Pairwise.nil m hm
      simpa using hres

theorem allows_of_mem_allChoices (out : ManaOutput)
    (dedupTypes : Array ManaType → Array ManaType)
    (hsub : ∀ xs t, t ∈ dedupTypes xs → t ∈ xs)
    (mana : Array ManaType) (hmem : mana ∈ out.allChoices dedupTypes) :
    out.allows mana = true := by
  cases out with
  | fixed m =>
    simp only [allChoices] at hmem
    split at hmem
    · simp at hmem
    · have hEq : mana = m := by simpa using hmem
      subst hEq
      simp [allows]
  | oneOf ts n =>
    simp only [allChoices] at hmem
    split at hmem
    · simp at hmem
    · next hne =>
      have hn : n ≠ 0 := fun h0 => hne (by simp [h0])
      rw [Array.mem_map] at hmem
      rcases hmem with ⟨t, htDedup, rfl⟩
      have ht : t ∈ ts := hsub ts t htDedup
      have hsz : (Array.replicate n t).size = n := Array.size_replicate
      have hpos : 0 < (Array.replicate n t).size := by omega
      have hget0 : (Array.replicate n t)[0]? = some t := by
        rw [Array.getElem?_eq_getElem hpos, Array.getElem_replicate]
      have hall : (Array.replicate n t).all (· == t) = true := by
        rw [Array.all_eq_true]
        intro i hi
        simp [Array.getElem_replicate]
      unfold allows
      dsimp only
      rw [hget0]
      dsimp only
      rw [hall, hsz]
      simp [ht]
  | combination ts n =>
    simp only [allChoices] at hmem
    split at hmem
    · simp at hmem
    · have ⟨hsz, hmemTs⟩ := multisetChoices_mem (dedupTypes ts) n mana hmem
      unfold allows
      dsimp only
      rw [Bool.and_eq_true]
      refine ⟨by simp [hsz], ?_⟩
      rw [Array.all_eq_true]
      intro i hi
      exact Array.contains_iff_mem.mpr (hsub ts (mana[i]'hi) (hmemTs _ (Array.getElem_mem hi)))
  | distinctColors ts n =>
    simp only [allChoices] at hmem
    split at hmem
    · simp at hmem
    · have ⟨hsz, hmemTs, hpw⟩ := distinctChoices_mem (dedupTypes ts) n mana hmem
      unfold allows
      dsimp only
      rw [Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨by simp [hsz], ?_⟩, ?_⟩
      · rw [Array.all_eq_true]
        intro i hi
        exact Array.contains_iff_mem.mpr (hsub ts (mana[i]'hi) (hmemTs _ (Array.getElem_mem hi)))
      · rw [Array.all_eq_true]
        intro i hi
        have hlen := filter_beq_length_of_pairwise mana.toList (mana[i]'hi) hpw
          (Array.mem_def.mp (Array.getElem_mem hi))
        have hszf : (mana.filter (· == mana[i]'hi)).size = 1 := by
          rw [← Array.length_toList, Array.toList_filter]
          exact hlen
        simp [hszf]
  | colorAmong allowed includeColorless =>
    simp only [allChoices] at hmem
    rw [Array.mem_map] at hmem
    rcases hmem with ⟨t, htDedup, rfl⟩
    have ht := hsub _ t htDedup
    unfold allows
    dsimp only
    rw [Bool.or_eq_true]
    apply Or.inr
    rw [Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    rw [Array.all_eq_true]
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact Array.contains_iff_mem.mpr ht

theorem allows_of_mem_allChoices_default (out : ManaOutput)
    (mana : Array ManaType) (hmem : mana ∈ out.allChoices) :
    out.allows mana = true :=
  allows_of_mem_allChoices out id (fun _ _ ht => ht) mana hmem

end ManaOutput

end Mtg.Engine
