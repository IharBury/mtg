import Mtg.Engine.Mana

/-!
# `ManaCost` Contract Proofs (`Mtg.Engine.Proofs.ManaCost`)

Non-precompiled Tier-B kernel-checked post-condition suite for `ManaCost`
(`manaValue_empty`, `manaValue_zero`, `manaValue_addCost`, `manaValue_addGeneric`,
`manaValue_reduceGeneric_le`, `manaValue_reduceByCost_le`,
`substituteX_not_containsX`, `convokePayOne_manaValue_lt`, `colors_addCost`,
`phyrexianAsColored_*`, `resolveFirstPhyrexian_phyrexianCount_lt`,
`phyrexianVariants_not_hasPhyrexian`). Imports only `Mtg.Engine.Mana` (decoupled
from `Mtg.Engine.Proofs.Primitives`) and elaborates in parallel with
`Mtg.Engine.Proofs.ManaPool`.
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

/-! ### `ManaCost` -/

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

theorem manaValue_empty : ManaCost.empty.manaValue = 0 := rfl

theorem manaValue_zero : ManaCost.zero.manaValue = 0 := rfl

theorem manaValue_addCost (a b : ManaCost) :
    (a.addCost b).manaValue = a.manaValue + b.manaValue := by
  simp only [manaValue_eq_listSum, addCost, Array.toList_append, listSum_append]

theorem manaValue_addGeneric (c : ManaCost) (n : Nat) :
    (c.addGeneric n).manaValue = c.manaValue + n := by
  unfold addGeneric
  by_cases hn : n = 0
  · subst hn
    simp
  · have hbeq : (n == 0) = false := beq_false_of_ne hn
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    split
    · next i hf =>
      have hspec := Array.findIdx?_eq_some_iff_getElem.mp hf
      rcases hspec with ⟨hi, hpred, _⟩
      cases hsym : c.symbols[i]'hi with
      | generic g =>
        simp only [manaValue_eq_listSum, Array.toList_set]
        have hiList : i < c.symbols.toList.length := by simpa using hi
        have hset := listSum_set symbolManaValue c.symbols.toList i (.generic (g + n)) hiList
        have hget : c.symbols.toList[i]'hiList = .generic g := by
          simpa [Array.getElem_toList] using hsym
        rw [hget] at hset
        simp only [symbolManaValue] at hset
        omega
      | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
      | hybridPhyrexian _ _ | phyrexianColorless | snow | landDrop | legendary | x =>
        rw [hsym] at hpred
        cases hpred
    · simp only [manaValue_eq_listSum, Array.toList_append, listSum_append, listSum,
        symbolManaValue]
      omega

private theorem reduceGeneric_go_manaValue_le (syms : List ManaSymbol) (left : Nat) :
    listSum symbolManaValue (reduceGeneric.go syms left) ≤ listSum symbolManaValue syms := by
  induction syms generalizing left with
  | nil => simp [reduceGeneric.go, listSum]
  | cons s rest ih =>
    cases s with
    | generic g =>
      unfold reduceGeneric.go
      split
      · simp only [listSum, symbolManaValue]
        have h := ih 0
        omega
      · split
        · simp only [listSum, symbolManaValue]
          have h := ih (left - g)
          omega
        · dsimp only
          split
          · simp only [List.nil_append, listSum, symbolManaValue]
            have h := ih 0
            omega
          · simp only [List.singleton_append, listSum, symbolManaValue]
            have h := ih 0
            omega
    | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | hybridPhyrexian _ _ | phyrexianColorless | snow | landDrop | legendary | x =>
      simp only [reduceGeneric.go, listSum, symbolManaValue]
      have h := ih left
      omega

theorem manaValue_reduceGeneric_le (c : ManaCost) (n : Nat) :
    (c.reduceGeneric n).manaValue ≤ c.manaValue := by
  rw [manaValue_eq_listSum, manaValue_eq_listSum]
  unfold reduceGeneric
  exact reduceGeneric_go_manaValue_le c.symbols.toList n

private theorem afterReduction_manaValue_le (original result : ManaCost)
    (hle : result.manaValue ≤ original.manaValue) :
    (afterReduction original result).manaValue ≤ original.manaValue := by
  unfold afterReduction
  split
  · simp [manaValue_zero]
  · exact hle

private def stripColoredStep (c : Color) (acc : Array ManaSymbol × Nat) (s : ManaSymbol) :
    Array ManaSymbol × Nat :=
  match s with
  | .colored d =>
    if d == c && acc.2 > 0 then (acc.1, acc.2 - 1)
    else (acc.1.push s, acc.2)
  | _ => (acc.1.push s, acc.2)

private theorem stripColored_fold_manaValue_le (c : Color) (syms : List ManaSymbol)
    (acc : Array ManaSymbol) (left : Nat) :
    listSum symbolManaValue (syms.foldl (stripColoredStep c) (acc, left)).1.toList ≤
    listSum symbolManaValue acc.toList + listSum symbolManaValue syms := by
  induction syms generalizing acc left with
  | nil => simp [listSum]
  | cons s rest ih =>
    simp only [List.foldl_cons, listSum]
    cases s with
    | colored d =>
      simp only [stripColoredStep]
      split
      · have h := ih acc (left - 1)
        simp only [symbolManaValue] at *
        omega
      · have h := ih (acc.push (.colored d)) left
        simp only [Array.toList_push, listSum_append, listSum, symbolManaValue] at h ⊢
        omega
    | generic n =>
      have h := ih (acc.push (.generic n)) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | colorless =>
      have h := ih (acc.push .colorless) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | hybrid a b =>
      have h := ih (acc.push (.hybrid a b)) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | colorlessHybrid col =>
      have h := ih (acc.push (.colorlessHybrid col)) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | twobrid col =>
      have h := ih (acc.push (.twobrid col)) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | phyrexian col =>
      have h := ih (acc.push (.phyrexian col)) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | hybridPhyrexian a b =>
      have h := ih (acc.push (.hybridPhyrexian a b)) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | phyrexianColorless =>
      have h := ih (acc.push .phyrexianColorless) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | snow =>
      have h := ih (acc.push .snow) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | landDrop =>
      have h := ih (acc.push .landDrop) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | legendary =>
      have h := ih (acc.push .legendary) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | x =>
      have h := ih (acc.push .x) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega

private theorem stripColored_manaValue_le (cost : ManaCost) (c : Color) (n : Nat) :
    (cost.stripColored c n).1.manaValue ≤ cost.manaValue := by
  rw [manaValue_eq_listSum, manaValue_eq_listSum]
  unfold stripColored
  dsimp only
  rw [← Array.foldl_toList,
    list_foldl_congr (stripColoredStep c) cost.symbols.toList (#[], n) (fun acc s => by cases s <;> rfl)]
  have h := stripColored_fold_manaValue_le c cost.symbols.toList #[] n
  simpa [listSum] using h

private def stripColorlessStep (acc : Array ManaSymbol × Nat) (s : ManaSymbol) :
    Array ManaSymbol × Nat :=
  match s with
  | .colorless =>
    if acc.2 > 0 then (acc.1, acc.2 - 1)
    else (acc.1.push s, acc.2)
  | _ => (acc.1.push s, acc.2)

private theorem stripColorless_fold_manaValue_le (syms : List ManaSymbol)
    (acc : Array ManaSymbol) (left : Nat) :
    listSum symbolManaValue (syms.foldl stripColorlessStep (acc, left)).1.toList ≤
    listSum symbolManaValue acc.toList + listSum symbolManaValue syms := by
  induction syms generalizing acc left with
  | nil => simp [listSum]
  | cons s rest ih =>
    simp only [List.foldl_cons, listSum]
    cases s with
    | colorless =>
      simp only [stripColorlessStep]
      split
      · have h := ih acc (left - 1)
        simp only [symbolManaValue] at *
        omega
      · have h := ih (acc.push .colorless) left
        simp only [Array.toList_push, listSum_append, listSum, symbolManaValue] at h ⊢
        omega
    | generic n =>
      have h := ih (acc.push (.generic n)) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | colored col =>
      have h := ih (acc.push (.colored col)) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | hybrid a b =>
      have h := ih (acc.push (.hybrid a b)) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | colorlessHybrid col =>
      have h := ih (acc.push (.colorlessHybrid col)) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | twobrid col =>
      have h := ih (acc.push (.twobrid col)) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | phyrexian col =>
      have h := ih (acc.push (.phyrexian col)) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | hybridPhyrexian a b =>
      have h := ih (acc.push (.hybridPhyrexian a b)) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | phyrexianColorless =>
      have h := ih (acc.push .phyrexianColorless) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | snow =>
      have h := ih (acc.push .snow) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | landDrop =>
      have h := ih (acc.push .landDrop) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | legendary =>
      have h := ih (acc.push .legendary) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | x =>
      have h := ih (acc.push .x) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega

private theorem stripColorless_manaValue_le (cost : ManaCost) (n : Nat) :
    (cost.stripColorless n).1.manaValue ≤ cost.manaValue := by
  rw [manaValue_eq_listSum, manaValue_eq_listSum]
  unfold stripColorless
  dsimp only
  rw [← Array.foldl_toList,
    list_foldl_congr stripColorlessStep cost.symbols.toList (#[], n) (fun acc s => by cases s <;> rfl)]
  have h := stripColorless_fold_manaValue_le cost.symbols.toList #[] n
  simpa [listSum] using h

private theorem stripColors_manaValue_le (byCost cost : ManaCost) (cs : List Color) (extra : Nat) :
    (reduceByCost.stripColors byCost cost cs extra).1.manaValue ≤ cost.manaValue := by
  induction cs generalizing cost extra with
  | nil => simp [reduceByCost.stripColors]
  | cons c rest ih =>
    unfold reduceByCost.stripColors
    dsimp only
    have h1 := stripColored_manaValue_le cost c (byCost.coloredCount c)
    have h2 := ih (cost.stripColored c (byCost.coloredCount c)).1
      (extra + (cost.stripColored c (byCost.coloredCount c)).2)
    omega

theorem manaValue_reduceByCost_le (c r : ManaCost) :
    (c.reduceByCost r).manaValue ≤ c.manaValue := by
  unfold reduceByCost
  dsimp only
  apply afterReduction_manaValue_le
  exact Nat.le_trans (manaValue_reduceGeneric_le _ _)
    (Nat.le_trans (stripColorless_manaValue_le _ _) (stripColors_manaValue_le r c Color.all 0))

private def isXSymbol : ManaSymbol → Bool
  | .x => true
  | _ => false

private def substituteXStep (x : Nat) (acc : Array ManaSymbol) (s : ManaSymbol) : Array ManaSymbol :=
  match s with
  | .x => if x == 0 then acc else acc.push (.generic x)
  | _ => acc.push s

private theorem substituteX_fold_no_x (x : Nat) (syms : List ManaSymbol) (acc : Array ManaSymbol)
    (hacc : acc.toList.any isXSymbol = false) :
    (syms.foldl (substituteXStep x) acc).toList.any isXSymbol = false := by
  induction syms generalizing acc with
  | nil => exact hacc
  | cons s rest ih =>
    simp only [List.foldl_cons]
    cases s with
    | x =>
      simp only [substituteXStep]
      split
      · exact ih acc hacc
      · exact ih (acc.push (.generic x)) (by simp [Array.toList_push, hacc, isXSymbol])
    | generic n =>
      exact ih (acc.push (.generic n)) (by simp [Array.toList_push, hacc, isXSymbol])
    | colored col =>
      exact ih (acc.push (.colored col)) (by simp [Array.toList_push, hacc, isXSymbol])
    | colorless =>
      exact ih (acc.push .colorless) (by simp [Array.toList_push, hacc, isXSymbol])
    | hybrid a b =>
      exact ih (acc.push (.hybrid a b)) (by simp [Array.toList_push, hacc, isXSymbol])
    | colorlessHybrid col =>
      exact ih (acc.push (.colorlessHybrid col)) (by simp [Array.toList_push, hacc, isXSymbol])
    | twobrid col =>
      exact ih (acc.push (.twobrid col)) (by simp [Array.toList_push, hacc, isXSymbol])
    | phyrexian col =>
      exact ih (acc.push (.phyrexian col)) (by simp [Array.toList_push, hacc, isXSymbol])
    | hybridPhyrexian a b =>
      exact ih (acc.push (.hybridPhyrexian a b)) (by simp [Array.toList_push, hacc, isXSymbol])
    | phyrexianColorless =>
      exact ih (acc.push .phyrexianColorless) (by simp [Array.toList_push, hacc, isXSymbol])
    | snow =>
      exact ih (acc.push .snow) (by simp [Array.toList_push, hacc, isXSymbol])
    | landDrop =>
      exact ih (acc.push .landDrop) (by simp [Array.toList_push, hacc, isXSymbol])
    | legendary =>
      exact ih (acc.push .legendary) (by simp [Array.toList_push, hacc, isXSymbol])

theorem substituteX_not_containsX (c : ManaCost) (x : Nat) :
    (c.substituteX x).containsX = false := by
  unfold containsX substituteX
  rw [← Array.any_toList, ← Array.foldl_toList,
    list_any_congr isXSymbol _ (fun s => by cases s <;> rfl),
    list_foldl_congr (substituteXStep x) c.symbols.toList #[] (fun acc s => by cases s <;> rfl)]
  exact substituteX_fold_no_x x c.symbols.toList #[] rfl

private theorem extract_without_toList {α : Type} (xs : Array α) (i : Nat) (hi : i < xs.size) :
    (xs.extract 0 i ++ xs.extract (i + 1) xs.size).toList =
    xs.toList.take i ++ xs.toList.drop (i + 1) := by
  rw [Array.toList_append, Array.toList_extract, Array.toList_extract]
  simp only [List.drop_zero, List.take_drop]
  have hle : xs.toList.length ≤ (i + 1) + (xs.size - (i + 1)) := by
    simp only [Array.length_toList]
    omega
  rw [List.take_of_length_le hle]
  simp only [Nat.zero_add, Nat.sub_zero]

theorem convokePayOne_manaValue_lt (c : ManaCost) (cols : ColorSet) (c' : ManaCost)
    (h : c.convokePayOne cols = some c') :
    c'.manaValue < c.manaValue := by
  unfold convokePayOne at h
  dsimp only at h
  split at h
  · next i hcol =>
    cases h
    have hspec := Array.findIdx?_eq_some_iff_getElem.mp hcol
    rcases hspec with ⟨hi, hpred, _⟩
    have hpos : 0 < symbolManaValue (c.symbols[i]'hi) := by
      cases hsym : c.symbols[i]'hi with
      | colored _ | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _ | hybridPhyrexian _ _ => simp [symbolManaValue]
      | generic _ | colorless | phyrexianColorless | snow | landDrop | legendary | x =>
        rw [hsym] at hpred; cases hpred
    rw [manaValue_eq_listSum, manaValue_eq_listSum, extract_without_toList c.symbols i hi,
      listSum_append]
    have hiList : i < c.symbols.toList.length := by simpa using hi
    have hdecomp := listSum_take_drop symbolManaValue c.symbols.toList i hiList
    have hget : c.symbols.toList[i]'hiList = c.symbols[i]'hi := Array.getElem_toList hiList
    rw [hget] at hdecomp
    omega
  · split at h
    · next i hgen =>
      have hspec := Array.findIdx?_eq_some_iff_getElem.mp hgen
      rcases hspec with ⟨hi, hpred, _⟩
      cases hsym : c.symbols[i]'hi with
      | generic n =>
        rw [hsym] at h hpred
        dsimp only at h hpred
        have hn : 0 < n := of_decide_eq_true hpred
        by_cases h1 : n = 1
        · subst h1
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [manaValue_eq_listSum, manaValue_eq_listSum, extract_without_toList c.symbols i hi,
            listSum_append]
          have hiList : i < c.symbols.toList.length := by simpa using hi
          have hdecomp := listSum_take_drop symbolManaValue c.symbols.toList i hiList
          have hget : c.symbols.toList[i]'hiList = .generic 1 := by
            simpa [Array.getElem_toList] using hsym
          rw [hget] at hdecomp
          simp only [symbolManaValue] at hdecomp
          omega
        · have hbeq : (n == 1) = false := beq_false_of_ne h1
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [manaValue_eq_listSum, manaValue_eq_listSum, Array.toList_set]
          have hiList : i < c.symbols.toList.length := by simpa using hi
          have hset := listSum_set symbolManaValue c.symbols.toList i (.generic (n - 1)) hiList
          have hget : c.symbols.toList[i]'hiList = .generic n := by
            simpa [Array.getElem_toList] using hsym
          rw [hget] at hset
          simp only [symbolManaValue] at hset
          omega
      | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
      | hybridPhyrexian _ _ | phyrexianColorless | snow | landDrop | legendary | x =>
        rw [hsym] at hpred
        cases hpred
    · cases h

private theorem colorSet_empty_union (s : ColorSet) : ColorSet.empty.union s = s := by
  cases s; rfl

private theorem colorSet_union_assoc (a b c : ColorSet) :
    (a.union b).union c = a.union (b.union c) := by
  cases a; cases b; cases c; simp [ColorSet.union, Bool.or_assoc]

private theorem foldl_colorContribution_init (xs : List ManaSymbol) (init : ColorSet) :
    xs.foldl (fun acc s => acc.union s.colorContribution) init =
    init.union (xs.foldl (fun acc s => acc.union s.colorContribution) ColorSet.empty) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.foldl_nil]
    cases init; simp [ColorSet.union, ColorSet.empty]
  | cons s rest ih =>
    simp only [List.foldl_cons, colorSet_empty_union]
    rw [ih (init.union s.colorContribution), ih s.colorContribution, colorSet_union_assoc]

theorem colors_addCost (a b : ManaCost) :
    (a.addCost b).colors = a.colors.union b.colors := by
  unfold colors addCost
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append,
    ← Array.foldl_toList, ← Array.foldl_toList, foldl_colorContribution_init]

private def isPhyrexianSymbol : ManaSymbol → Bool
  | .phyrexian _ | .hybridPhyrexian _ _ | .phyrexianColorless => true
  | _ => false

theorem phyrexianAsColored_not_hasPhyrexian (c : ManaCost) :
    c.phyrexianAsColored.hasPhyrexian = false := by
  unfold hasPhyrexian phyrexianAsColored
  rw [← Array.any_toList, Array.toList_map, List.any_map,
    list_any_congr (fun _ => false) c.symbols.toList (fun s => by cases s <;> rfl)]
  have h : ∀ xs : List ManaSymbol, xs.any (fun _ => false) = false := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  exact h c.symbols.toList

theorem phyrexianAsColored_manaValue (c : ManaCost) :
    c.phyrexianAsColored.manaValue = c.manaValue := by
  rw [manaValue_eq_listSum, manaValue_eq_listSum]
  unfold phyrexianAsColored
  rw [Array.toList_map, listSum_map]
  apply listSum_congr
  intro s _
  cases s <;> rfl

theorem phyrexianAsColored_colors (c : ManaCost) :
    c.phyrexianAsColored.colors = c.colors := by
  unfold colors phyrexianAsColored
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  apply list_foldl_congr
  intro acc s
  cases s <;> rfl

private def phyrexianWeight : ManaSymbol → Nat
  | .phyrexian _ | .hybridPhyrexian _ _ | .phyrexianColorless => 1
  | _ => 0

private theorem phyrexianCount_eq_listSum (c : ManaCost) :
    c.phyrexianCount = listSum phyrexianWeight c.symbols.toList := by
  unfold phyrexianCount
  rw [← Array.foldl_toList,
    list_foldl_congr (fun n s => n + phyrexianWeight s) c.symbols.toList 0
      (fun n s => by cases s <;> simp [phyrexianWeight]),
    foldl_add_eq_listSum, Nat.zero_add]

private def resolveFirstPhyrexianStep (payLife : Bool) (acc : Array ManaSymbol × Bool)
    (s : ManaSymbol) : Array ManaSymbol × Bool :=
  if !acc.2 then
    match s with
    | .phyrexian c =>
      (if !payLife then acc.1.push (.colored c) else acc.1, true)
    | .hybridPhyrexian a b =>
      (if !payLife then acc.1.push (.hybrid a b) else acc.1, true)
    | .phyrexianColorless =>
      (if !payLife then acc.1.push .colorless else acc.1, true)
    | _ => (acc.1.push s, false)
  else
    (acc.1.push s, true)

private theorem resolveFirstPhyrexian_fold_count (payLife : Bool) (syms : List ManaSymbol)
    (acc : Array ManaSymbol) (resolved : Bool) :
    listSum phyrexianWeight (syms.foldl (resolveFirstPhyrexianStep payLife) (acc, resolved)).1.toList +
      (if !resolved && syms.any isPhyrexianSymbol then 1 else 0) =
    listSum phyrexianWeight acc.toList + listSum phyrexianWeight syms := by
  induction syms generalizing acc resolved with
  | nil => simp [listSum]
  | cons s rest ih =>
    simp only [List.foldl_cons, List.any_cons, listSum]
    cases resolved with
    | true =>
      simp only [resolveFirstPhyrexianStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and]
      have h := ih (acc.push s) true
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Array.toList_push, listSum_append, listSum] at h
      omega
    | false =>
      simp only [resolveFirstPhyrexianStep, Bool.not_false, ↓reduceIte, Bool.true_and]
      cases s with
      | phyrexian col =>
        simp only [isPhyrexianSymbol, Bool.true_or, ↓reduceIte, phyrexianWeight]
        have h := ih (if !payLife then acc.push (.colored col) else acc) true
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        cases payLife <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
          Array.toList_push, listSum_append, listSum, phyrexianWeight] at h ⊢ <;> omega
      | hybridPhyrexian a b =>
        simp only [isPhyrexianSymbol, Bool.true_or, ↓reduceIte, phyrexianWeight]
        have h := ih (if !payLife then acc.push (.hybrid a b) else acc) true
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        cases payLife <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
          Array.toList_push, listSum_append, listSum, phyrexianWeight] at h ⊢ <;> omega
      | phyrexianColorless =>
        simp only [isPhyrexianSymbol, Bool.true_or, ↓reduceIte, phyrexianWeight]
        have h := ih (if !payLife then acc.push .colorless else acc) true
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        cases payLife <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
          Array.toList_push, listSum_append, listSum, phyrexianWeight] at h ⊢ <;> omega
      | snow =>
        simp only [isPhyrexianSymbol, Bool.false_or, phyrexianWeight]
        have h := ih (acc.push .snow) false
        simp only [Bool.not_false, Bool.true_and, Array.toList_push, listSum_append,
          listSum, phyrexianWeight] at h ⊢
        omega
      | landDrop =>
        simp only [isPhyrexianSymbol, Bool.false_or, phyrexianWeight]
        have h := ih (acc.push .landDrop) false
        simp only [Bool.not_false, Bool.true_and, Array.toList_push, listSum_append,
          listSum, phyrexianWeight] at h ⊢
        omega
      | legendary =>
        simp only [isPhyrexianSymbol, Bool.false_or, phyrexianWeight]
        have h := ih (acc.push .legendary) false
        simp only [Bool.not_false, Bool.true_and, Array.toList_push, listSum_append,
          listSum, phyrexianWeight] at h ⊢
        omega
      | generic n =>
        simp only [isPhyrexianSymbol, Bool.false_or, phyrexianWeight]
        have h := ih (acc.push (.generic n)) false
        simp only [Bool.not_false, Bool.true_and, Array.toList_push, listSum_append,
          listSum, phyrexianWeight] at h ⊢
        omega
      | colored col =>
        simp only [isPhyrexianSymbol, Bool.false_or, phyrexianWeight]
        have h := ih (acc.push (.colored col)) false
        simp only [Bool.not_false, Bool.true_and, Array.toList_push, listSum_append,
          listSum, phyrexianWeight] at h ⊢
        omega
      | colorless =>
        simp only [isPhyrexianSymbol, Bool.false_or, phyrexianWeight]
        have h := ih (acc.push .colorless) false
        simp only [Bool.not_false, Bool.true_and, Array.toList_push, listSum_append,
          listSum, phyrexianWeight] at h ⊢
        omega
      | hybrid a b =>
        simp only [isPhyrexianSymbol, Bool.false_or, phyrexianWeight]
        have h := ih (acc.push (.hybrid a b)) false
        simp only [Bool.not_false, Bool.true_and, Array.toList_push, listSum_append,
          listSum, phyrexianWeight] at h ⊢
        omega
      | colorlessHybrid col =>
        simp only [isPhyrexianSymbol, Bool.false_or, phyrexianWeight]
        have h := ih (acc.push (.colorlessHybrid col)) false
        simp only [Bool.not_false, Bool.true_and, Array.toList_push, listSum_append,
          listSum, phyrexianWeight] at h ⊢
        omega
      | twobrid col =>
        simp only [isPhyrexianSymbol, Bool.false_or, phyrexianWeight]
        have h := ih (acc.push (.twobrid col)) false
        simp only [Bool.not_false, Bool.true_and, Array.toList_push, listSum_append,
          listSum, phyrexianWeight] at h ⊢
        omega
      | x =>
        simp only [isPhyrexianSymbol, Bool.false_or, phyrexianWeight]
        have h := ih (acc.push .x) false
        simp only [Bool.not_false, Bool.true_and, Array.toList_push, listSum_append,
          listSum, phyrexianWeight] at h ⊢
        omega

private theorem afterReduction_phyrexianCount_le (original result : ManaCost) :
    (afterReduction original result).phyrexianCount ≤ result.phyrexianCount := by
  unfold afterReduction
  split
  · simp [zero, phyrexianCount_eq_listSum, listSum, phyrexianWeight]
  · exact Nat.le_refl _

theorem resolveFirstPhyrexian_phyrexianCount_lt (c : ManaCost) (payLife : Bool)
    (h : c.hasPhyrexian = true) :
    (c.resolveFirstPhyrexian payLife).phyrexianCount < c.phyrexianCount := by
  unfold hasPhyrexian at h
  rw [← Array.any_toList, list_any_congr isPhyrexianSymbol _ (fun s => by cases s <;> rfl)] at h
  have hcount := resolveFirstPhyrexian_fold_count payLife c.symbols.toList #[] false
  simp only [Bool.not_false, h, Bool.and_self, ↓reduceIte, listSum, Nat.zero_add] at hcount
  have hfold : c.resolveFirstPhyrexian payLife =
      afterReduction c
        { symbols := (c.symbols.toList.foldl (resolveFirstPhyrexianStep payLife) (#[], false)).1 } := by
    unfold resolveFirstPhyrexian
    rw [← Array.foldl_toList,
      list_foldl_congr (resolveFirstPhyrexianStep payLife) c.symbols.toList (#[], false)
        (fun acc s => by rcases acc with ⟨a, r⟩; cases r <;> cases s <;> simp [resolveFirstPhyrexianStep])]
  have hle := afterReduction_phyrexianCount_le c
    { symbols := (c.symbols.toList.foldl (resolveFirstPhyrexianStep payLife) (#[], false)).1 }
  rw [← hfold, phyrexianCount_eq_listSum
    { symbols := (c.symbols.toList.foldl (resolveFirstPhyrexianStep payLife) (#[], false)).1 }] at hle
  dsimp only at hle
  rw [phyrexianCount_eq_listSum c]
  omega

private theorem phyrexianVariants_go_no_phyrexian (cost : ManaCost) (syms : List ManaSymbol)
    (lifeRem : Nat) (acc : Array ManaSymbol) (out : Array ManaCost)
    (hacc : acc.toList.any isPhyrexianSymbol = false)
    (hout : ∀ mc ∈ out, mc.hasPhyrexian = false) :
    ∀ mc ∈ phyrexianVariants.go cost syms lifeRem acc out, mc.hasPhyrexian = false := by
  induction syms generalizing lifeRem acc out with
  | nil =>
    unfold phyrexianVariants.go
    dsimp only
    have hmc : (afterReduction cost { symbols := acc }).hasPhyrexian = false := by
      unfold afterReduction
      split
      · simp [zero, hasPhyrexian]
      · unfold hasPhyrexian
        rw [← Array.any_toList, list_any_congr isPhyrexianSymbol _ (fun s => by cases s <;> rfl)]
        exact hacc
    split
    · exact hout
    · intro mc hmem
      rcases Array.mem_push.mp hmem with hprev | rfl
      · exact hout mc hprev
      · exact hmc
  | cons s rest ih =>
    cases s with
    | phyrexian col =>
      unfold phyrexianVariants.go
      dsimp only
      have hout' : ∀ mc ∈ (if lifeRem > 0 then phyrexianVariants.go cost rest (lifeRem - 1) acc out else out),
          mc.hasPhyrexian = false := by
        split
        · exact ih (lifeRem - 1) acc out hacc hout
        · exact hout
      exact ih lifeRem (acc.push (.colored col)) _
        (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout'
    | hybridPhyrexian a b =>
      unfold phyrexianVariants.go
      dsimp only
      have hout' : ∀ mc ∈ (if lifeRem > 0 then phyrexianVariants.go cost rest (lifeRem - 1) acc out else out),
          mc.hasPhyrexian = false := by
        split
        · exact ih (lifeRem - 1) acc out hacc hout
        · exact hout
      exact ih lifeRem (acc.push (.hybrid a b)) _
        (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout'
    | phyrexianColorless =>
      unfold phyrexianVariants.go
      dsimp only
      have hout' : ∀ mc ∈ (if lifeRem > 0 then phyrexianVariants.go cost rest (lifeRem - 1) acc out else out),
          mc.hasPhyrexian = false := by
        split
        · exact ih (lifeRem - 1) acc out hacc hout
        · exact hout
      exact ih lifeRem (acc.push .colorless) _
        (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout'
    | snow =>
      unfold phyrexianVariants.go
      exact ih lifeRem (acc.push .snow) out (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout
    | landDrop =>
      unfold phyrexianVariants.go
      exact ih lifeRem (acc.push .landDrop) out (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout
    | legendary =>
      unfold phyrexianVariants.go
      exact ih lifeRem (acc.push .legendary) out (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout
    | generic n =>
      unfold phyrexianVariants.go
      exact ih lifeRem (acc.push (.generic n)) out (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout
    | colored col =>
      unfold phyrexianVariants.go
      exact ih lifeRem (acc.push (.colored col)) out (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout
    | colorless =>
      unfold phyrexianVariants.go
      exact ih lifeRem (acc.push .colorless) out (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout
    | hybrid a b =>
      unfold phyrexianVariants.go
      exact ih lifeRem (acc.push (.hybrid a b)) out (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout
    | colorlessHybrid col =>
      unfold phyrexianVariants.go
      exact ih lifeRem (acc.push (.colorlessHybrid col)) out (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout
    | twobrid col =>
      unfold phyrexianVariants.go
      exact ih lifeRem (acc.push (.twobrid col)) out (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout
    | x =>
      unfold phyrexianVariants.go
      exact ih lifeRem (acc.push .x) out (by simp [Array.toList_push, hacc, isPhyrexianSymbol]) hout

theorem phyrexianVariants_not_hasPhyrexian (c : ManaCost) (maxLifeSymbols : Nat) :
    ∀ mc ∈ c.phyrexianVariants maxLifeSymbols, mc.hasPhyrexian = false := by
  unfold phyrexianVariants
  split
  · next hno =>
    intro mc hmem
    have hEq : mc = c := by simpa using hmem
    subst hEq
    simpa using hno
  · exact phyrexianVariants_go_no_phyrexian c c.symbols.toList maxLifeSymbols #[] #[]
      rfl (fun _ hm => by simp at hm)

end ManaCost

end Mtg.Engine
