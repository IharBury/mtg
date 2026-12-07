import Mtg.Engine.Mana
import Mtg.Engine.Proofs.Primitives

/-!
# Mana Cost, Mana Pool & ManaOutput Contract Proofs (`Mtg.Engine.Proofs.ColorMana`)

Non-precompiled Tier-B kernel-checked post-condition theorem suites for
`Mtg.Engine.Mana` (`ManaCost`, `ManaUnit`, `ManaPool`) and
`Mtg.Engine.Card.ManaTypes` (`ManaOutput`).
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
  | .twobrid _ => 2
  | .phyrexian _ => 1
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
      | colored _ | colorless | hybrid _ _ | twobrid _ | phyrexian _ | x =>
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
    | colored _ | colorless | hybrid _ _ | twobrid _ | phyrexian _ | x =>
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
    | twobrid col =>
      have h := ih (acc.push (.twobrid col)) left
      simp only [stripColoredStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | phyrexian col =>
      have h := ih (acc.push (.phyrexian col)) left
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
    | twobrid col =>
      have h := ih (acc.push (.twobrid col)) left
      simp only [stripColorlessStep, Array.toList_push, listSum_append, listSum] at h ⊢
      omega
    | phyrexian col =>
      have h := ih (acc.push (.phyrexian col)) left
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
    | twobrid col =>
      exact ih (acc.push (.twobrid col)) (by simp [Array.toList_push, hacc, isXSymbol])
    | phyrexian col =>
      exact ih (acc.push (.phyrexian col)) (by simp [Array.toList_push, hacc, isXSymbol])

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
      | colored _ | hybrid _ _ | twobrid _ | phyrexian _ => simp [symbolManaValue]
      | generic _ | colorless | x => rw [hsym] at hpred; cases hpred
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
      | colored _ | colorless | hybrid _ _ | twobrid _ | phyrexian _ | x =>
        rw [hsym] at hpred
        cases hpred
    · cases h

private theorem colorSet_empty_union (s : ColorSet) : ColorSet.empty.union s = s := by
  cases s; rfl

private theorem foldl_colorContribution_init (xs : List ManaSymbol) (init : ColorSet) :
    xs.foldl (fun acc s => acc.union s.colorContribution) init =
    init.union (xs.foldl (fun acc s => acc.union s.colorContribution) ColorSet.empty) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.foldl_nil]
    cases init; simp [ColorSet.union, ColorSet.empty]
  | cons s rest ih =>
    simp only [List.foldl_cons, colorSet_empty_union]
    rw [ih (init.union s.colorContribution), ih s.colorContribution, ColorSet.union_assoc]

theorem colors_addCost (a b : ManaCost) :
    (a.addCost b).colors = a.colors.union b.colors := by
  unfold colors addCost
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append,
    ← Array.foldl_toList, ← Array.foldl_toList, foldl_colorContribution_init]

private def isPhyrexianSymbol : ManaSymbol → Bool
  | .phyrexian _ => true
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
  | .phyrexian _ => 1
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

/-! ### `ManaUnit` -/

namespace ManaUnit

theorem spendPriorityTier_isSome_iff (u : ManaUnit) (spend : ManaSpend) :
    (u.spendPriorityTier spend).isSome = true ↔
      ∀ r, u.restriction = some r → r.allows spend = true := by
  unfold spendPriorityTier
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
    (h : (match u.restriction with | some r => r.isNarrow && r.allows spend | none => false) = true ∨
         (match u.restriction with | some r => !r.isNarrow && r.allows spend | none => false) = true ∨
         (u.restriction.isNone && spend.spell && !u.riders.isEmpty) = true ∨
         (u.restriction.isNone && u.fromTreasure) = true ∨
         (u.restriction.isNone && u.riders.isEmpty) = true ∨
         u.restriction.isNone = true) :
    (u.spendPriorityTier spend).isSome = true := by
  rw [ManaUnit.spendPriorityTier_isSome_iff]
  intro r hr
  rw [hr] at h
  simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, or_false] at h
  rcases h with h1 | h2
  · exact (Bool.and_eq_true_iff.mp h1).2
  · exact (Bool.and_eq_true_iff.mp h2).2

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
  dsimp only at h
  rcases option_orElse_eq_some h with h1 | hrest
  · rcases spendOneUnit?_take_sound p t _ p' u h1 with ⟨hm, hp, htot⟩
    exact ⟨hm, tierPred_imp_spendPriorityTier u spend (Or.inl hp), htot⟩
  · rcases option_orElse_eq_some hrest with h2 | hrest
    · rcases spendOneUnit?_take_sound p t _ p' u h2 with ⟨hm, hp, htot⟩
      exact ⟨hm, tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inl hp)), htot⟩
    · rcases option_orElse_eq_some hrest with h3 | hrest
      · rcases spendOneUnit?_take_sound p t _ p' u h3 with ⟨hm, hp, htot⟩
        exact ⟨hm, tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inl hp))), htot⟩
      · rcases option_orElse_eq_some hrest with h4 | hrest
        · rcases spendOneUnit?_take_sound p t _ p' u h4 with ⟨hm, hp, htot⟩
          exact ⟨hm, tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inr (Or.inl hp)))), htot⟩
        · rcases option_orElse_eq_some hrest with h5 | h6
          · rcases spendOneUnit?_take_sound p t _ p' u h5 with ⟨hm, hp, htot⟩
            exact ⟨hm, tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))), htot⟩
          · rcases spendOneUnit?_take_sound p t _ p' u h6 with ⟨hm, hp, htot⟩
            exact ⟨hm, tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))), htot⟩

private theorem spendAnyUnit?_takeFirst_sound (p : ManaPool) (order : List ManaType)
    (pred : ManaUnit → Bool) (p' : ManaPool) (u : ManaUnit)
    (h : order.findSome? (fun t =>
      (eraseFirst? p.units (fun u => u.mana == t && pred u)).map
        (fun (us, u) => ({ units := us }, u))) = some (p', u)) :
    pred u = true ∧ p'.total + 1 = p.total := by
  have ⟨t, _, ht⟩ := List.exists_of_findSome?_eq_some h
  rcases spendOneUnit?_take_sound p t pred p' u ht with ⟨_, hp, htot⟩
  exact ⟨hp, htot⟩

theorem spendAnyUnit?_sound (p : ManaPool) (spend : ManaSpend)
    (p' : ManaPool) (u : ManaUnit)
    (h : p.spendAnyUnit? spend = some (p', u)) :
    (u.spendPriorityTier spend).isSome = true ∧ p'.total + 1 = p.total := by
  unfold spendAnyUnit? at h
  dsimp only at h
  rcases option_orElse_eq_some h with h1 | hrest
  · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h1 with ⟨hp, htot⟩
    exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inl hp), htot⟩
  · rcases option_orElse_eq_some hrest with h2 | hrest
    · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h2 with ⟨hp, htot⟩
      exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inl hp)), htot⟩
    · rcases option_orElse_eq_some hrest with h3 | hrest
      · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h3 with ⟨hp, htot⟩
        exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inl hp))), htot⟩
      · rcases option_orElse_eq_some hrest with h4 | hrest
        · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h4 with ⟨hp, htot⟩
          exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inr (Or.inl hp)))), htot⟩
        · rcases option_orElse_eq_some hrest with h5 | h6
          · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h5 with ⟨hp, htot⟩
            exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))), htot⟩
          · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h6 with ⟨hp, htot⟩
            exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))), htot⟩

theorem spendOneOfColors?_sound (p : ManaPool) (cs : ColorSet) (spend : ManaSpend)
    (p' : ManaPool) (u : ManaUnit)
    (h : p.spendOneOfColors? cs spend = some (p', u)) :
    (u.spendPriorityTier spend).isSome = true ∧ p'.total + 1 = p.total := by
  unfold spendOneOfColors? at h
  dsimp only at h
  rcases option_orElse_eq_some h with h1 | hrest
  · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h1 with ⟨hp, htot⟩
    exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inl hp), htot⟩
  · rcases option_orElse_eq_some hrest with h2 | hrest
    · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h2 with ⟨hp, htot⟩
      exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inl hp)), htot⟩
    · rcases option_orElse_eq_some hrest with h3 | hrest
      · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h3 with ⟨hp, htot⟩
        exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inl hp))), htot⟩
      · rcases option_orElse_eq_some hrest with h4 | hrest
        · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h4 with ⟨hp, htot⟩
          exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inr (Or.inl hp)))), htot⟩
        · rcases option_orElse_eq_some hrest with h5 | h6
          · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h5 with ⟨hp, htot⟩
            exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))), htot⟩
          · rcases spendAnyUnit?_takeFirst_sound p _ _ p' u h6 with ⟨hp, htot⟩
            exact ⟨tierPred_imp_spendPriorityTier u spend (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))), htot⟩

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
    | colorless =>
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
    | hybrid a b =>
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
    | twobrid _ | generic _ | x =>
      rw [hsym] at h
      dsimp only at h
      exact payFixedPass_conservation syms (idx + 1) spend pool units hunits p' units' h
  · cases h
    exact ⟨rfl, hunits⟩
termination_by syms.size - idx

private theorem payFlexiblePass_conservation (syms : Array ManaSymbol) (idx : Nat)
    (twobrids : Array (Color × Nat)) (hybrids : Array (Color × Color × Nat))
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
    | hybrid a b =>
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
    | generic _ | colored _ | colorless | phyrexian _ | x =>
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
    | colorless =>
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
    | generic _ | colored _ | hybrid _ _ | twobrid _ | phyrexian _ | x =>
      rw [hsym] at h; dsimp only at h
      exact payColorlessPass_conservation syms (idx + 1) spend pool units hunits p' units' h
  · cases h
    exact ⟨rfl, hunits⟩
termination_by syms.size - idx

private theorem payColorCountPass_conservation (c : Color) (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payColorCountPass c rem spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  induction rem generalizing pool units with
  | zero => cases h; exact ⟨rfl, hunits⟩
  | succ rem' ih =>
    unfold payColorCountPass at h
    cases hsp : pool.spendOneUnit? (.colored c) spend with
    | none => rw [hsp] at h; cases h
    | some res =>
      rcases res with ⟨p1, u⟩
      rw [hsp] at h
      have hsound := spendOneUnit?_sound pool (.colored c) spend p1 u hsp
      have hrec := ih p1 (units.push u) (all_push_usable hunits hsound.2.1) h
      simp only [Array.size_push] at hrec
      exact ⟨by omega, hrec.2⟩

private theorem payColorCountsPass_conservation (counts : List (Color × Nat)) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit)
    (hunits : ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true)
    (p' : ManaPool) (units' : Array ManaUnit)
    (h : payColorCountsPass counts spend pool units = some (p', units')) :
    p'.total + units'.size = pool.total + units.size ∧
    ∀ u ∈ units', (u.spendPriorityTier spend).isSome = true := by
  induction counts generalizing pool units with
  | nil => cases h; exact ⟨rfl, hunits⟩
  | cons hd rest ih =>
    rcases hd with ⟨c, cnt⟩
    unfold payColorCountsPass at h
    cases hstep : payColorCountPass c cnt spend pool units with
    | none => rw [hstep] at h; cases h
    | some res =>
      rcases res with ⟨p1, u1⟩
      rw [hstep] at h
      have h1 := payColorCountPass_conservation c cnt spend pool units hunits p1 u1 hstep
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
    | colorless =>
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
    | hybrid a b =>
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
    | twobrid _ | generic _ | x =>
      rw [hsym] at h; dsimp only at h
      exact payWildFixedPass_conservation syms (idx + 1) wild spend pool units wildNeed
        hunits p' units' wildNeed' h
  · cases h
    exact ⟨rfl, hunits⟩
termination_by syms.size - idx

private theorem payUnitsWithAnyColor?_conservation (p : ManaPool) (cost : ManaCost)
    (spend : ManaSpend) (p' : ManaPool) (units : Array ManaUnit)
    (h : payUnitsWithAnyColor? p cost spend = some (p', units)) :
    p'.total + units.size = p.total ∧
    ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true := by
  unfold payUnitsWithAnyColor? at h
  simp only [bind, Option.bind] at h
  cases hc : payColorlessPass cost.symbols 0 spend p #[] with
  | none => rw [hc] at h; cases h
  | some r1 =>
    rcases r1 with ⟨pool1, units1⟩
    rw [hc] at h; dsimp only at h
    have h1 := payColorlessPass_conservation cost.symbols 0 spend p #[]
      (fun _ hm => by simp at hm) pool1 units1 hc
    simp only [Array.size_empty, Nat.add_zero] at h1
    have h2 := payGenericPass_conservation _ spend pool1 units1 h1.2 p' units h
    exact ⟨by omega, h2.2⟩

private theorem payUnitsWithWild?_conservation (p : ManaPool) (cost : ManaCost)
    (spend : ManaSpend) (p' : ManaPool) (units : Array ManaUnit)
    (h : payUnitsWithWild? p cost spend = some (p', units)) :
    p'.total + units.size = p.total ∧
    ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true := by
  unfold payUnitsWithWild? at h
  simp only [bind, Option.bind] at h
  cases hf : payWildFixedPass cost.symbols 0 spend.spendColorAsAny spend p #[] 0 with
  | none => rw [hf] at h; cases h
  | some r1 =>
    rcases r1 with ⟨pool1, units1, wildNeed⟩
    rw [hf] at h; dsimp only at h
    have h1 := payWildFixedPass_conservation cost.symbols 0 spend.spendColorAsAny spend p #[] 0
      (fun _ hm => by simp at hm) pool1 units1 wildNeed hf
    simp only [Array.size_empty, Nat.add_zero] at h1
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
          cases hnc : payColorCountsPass natCounts spend pool2 units2 with
          | none => rw [hnc] at h; cases h
          | some r3 =>
            rcases r3 with ⟨pool3, units3⟩
            rw [hnc] at h; dsimp only at h
            have h3 := payColorCountsPass_conservation natCounts spend pool2 units2 h2.2 pool3 units3 hnc
            cases hw2 : payWildPass wildFlex spend.spendColorAsAny spend pool3 units3 with
            | none => rw [hw2] at h; cases h
            | some r4 =>
              rcases r4 with ⟨pool4, units4⟩
              rw [hw2] at h; dsimp only at h
              have h4 := payWildPass_conservation wildFlex spend.spendColorAsAny spend pool3 units3 h3.2 pool4 units4 hw2
              have h5 := payGenericPass_conservation genNeed spend pool4 units4 h4.2 p' units h
              exact ⟨by omega, h5.2⟩

theorem payUnits?_conservation (p : ManaPool) (cost : ManaCost) (spend : ManaSpend)
    (p' : ManaPool) (units : Array ManaUnit)
    (h : p.payUnits? cost spend = some (p', units)) :
    p'.total + units.size = p.total ∧
    ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true := by
  unfold payUnits? at h
  split at h
  · exact payUnitsWithAnyColor?_conservation p cost spend p' units h
  · split at h
    · exact payUnitsWithWild?_conservation p cost spend p' units h
    · simp only [bind, Option.bind] at h
      cases hfixed : payFixedPass cost.symbols 0 spend p #[] with
      | none =>
        rw [hfixed] at h
        cases h
      | some r1 =>
        rcases r1 with ⟨pool1, units1⟩
        rw [hfixed] at h
        dsimp only at h
        have h1 := payFixedPass_conservation cost.symbols 0 spend p #[]
          (fun _ hm => by simp at hm) pool1 units1 hfixed
        simp only [Array.size_empty, Nat.add_zero] at h1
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

theorem pay?_eq_map_fst (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) :
    p.pay? cost spend = (p.payUnits? cost spend).map Prod.fst := rfl

theorem canPay_iff_pay?_isSome (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) :
    p.canPay cost spend = true ↔ (p.pay? cost spend).isSome = true := Iff.rfl

private def fixedSymbolValue : ManaSymbol → Nat
  | .colored _ | .phyrexian _ | .colorless => 1
  | .hybrid a b => if a == b then 1 else 0
  | .twobrid _ | .generic _ | .x => 0

private def flexSymbolValue : ManaSymbol → Nat
  | .twobrid _ => 2
  | .hybrid a b => if a != b then 1 else 0
  | .generic n => n
  | .colored _ | .phyrexian _ | .colorless | .x => 0

private theorem fixed_add_flex_eq_manaValue (s : ManaSymbol) :
    fixedSymbolValue s + flexSymbolValue s = ManaCost.symbolManaValue s := by
  cases s with
  | hybrid a b =>
    unfold fixedSymbolValue flexSymbolValue ManaCost.symbolManaValue
    by_cases hab : a = b
    · subst hab; simp
    · have hb : (a == b) = false := beq_false_of_ne hab
      have hne : (a != b) = true := bne_iff_ne.mpr hab
      simp [hb, hne]
  | generic _ | colored _ | colorless | twobrid _ | phyrexian _ | x =>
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

private theorem coverFixedPass_le (syms : Array ManaSymbol) (idx : Nat) (spend : ManaSpend)
    (pool : ManaPool) (fixedPaid : Nat) :
    (coverFixedPass syms idx spend pool fixedPaid).2 ≤
      fixedPaid + listSum fixedSymbolValue (syms.toList.drop idx) := by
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
      simp only [fixedSymbolValue]
      cases pool.spendOne? (.colored c) spend with
      | none =>
        dsimp only
        have hrec := coverFixedPass_le syms (idx + 1) spend pool fixedPaid
        omega
      | some p' =>
        dsimp only
        have hrec := coverFixedPass_le syms (idx + 1) spend p' (fixedPaid + 1)
        omega
    | colorless =>
      dsimp only
      simp only [fixedSymbolValue]
      cases pool.spendOne? .colorless spend with
      | none =>
        dsimp only
        have hrec := coverFixedPass_le syms (idx + 1) spend pool fixedPaid
        omega
      | some p' =>
        dsimp only
        have hrec := coverFixedPass_le syms (idx + 1) spend p' (fixedPaid + 1)
        omega
    | hybrid a b =>
      dsimp only
      simp only [fixedSymbolValue]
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
    | twobrid _ | generic _ | x =>
      dsimp only
      simp only [fixedSymbolValue]
      have hrec := coverFixedPass_le syms (idx + 1) spend pool fixedPaid
      omega
  · next hge =>
    have hdrop : syms.toList.drop idx = [] :=
      List.drop_eq_nil_of_le (by simp only [Array.length_toList]; omega)
    rw [hdrop]
    simp [listSum]
termination_by syms.size - idx

private def groupFlexibleStep
    (acc : Array (Color × Nat) × Array (Color × Color × Nat) × Nat) (s : ManaSymbol) :
    Array (Color × Nat) × Array (Color × Color × Nat) × Nat :=
  let (twobrids, hybrids, genericNeed) := acc
  match s with
  | .twobrid c =>
    match h : twobrids.findIdx? (fun (c', _) => c' == c) with
    | some i =>
      have hi : i < twobrids.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
      let (_, k) := twobrids[i]'hi
      (twobrids.set i (c, k + 1) hi, hybrids, genericNeed)
    | none => (twobrids.push (c, 1), hybrids, genericNeed)
  | .hybrid a b =>
    if a != b then
      match h : hybrids.findIdx? (fun (a', b', _) => a' == a && b' == b) with
      | some i =>
        have hi : i < hybrids.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
        let (_, _, k) := hybrids[i]'hi
        (twobrids, hybrids.set i (a, b, k + 1) hi, genericNeed)
      | none => (twobrids, hybrids.push (a, b, 1), genericNeed)
    else (twobrids, hybrids, genericNeed)
  | .generic n => (twobrids, hybrids, genericNeed + n)
  | _ => (twobrids, hybrids, genericNeed)

private theorem groupFlexibleSymbols_fold_sum (syms : List ManaSymbol)
    (twobrids : Array (Color × Nat)) (hybrids : Array (Color × Color × Nat))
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
    | hybrid a b =>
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
          have hset := listSum_set (fun x : Color × Color × Nat => x.2.2) hybrids.toList i
            (a, b, k + 1) hiList
          rw [hget] at hset
          rw [ih]
          rw [Array.toList_set]
          dsimp only at hset ⊢
          omega
        · have hrec := ih twobrids (hybrids.push (a, b, 1)) genericNeed
          dsimp only at hrec ⊢
          simp only [Array.toList_push, listSum_append, listSum] at hrec ⊢
          omega
      · have hf : (a != b) = false := Bool.eq_false_iff.mpr hne
        simp only [hf, Bool.false_eq_true, ↓reduceIte, flexSymbolValue]
        have hrec := ih twobrids hybrids genericNeed
        dsimp only at hrec ⊢
        omega
    | generic n =>
      simp only [groupFlexibleStep]
      have hrec := ih twobrids hybrids (genericNeed + n)
      dsimp only at hrec ⊢
      simp only [flexSymbolValue] at *
      omega
    | colored _ | colorless | phyrexian _ | x =>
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
  | hybrid a b =>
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
  | generic _ | colored _ | colorless | phyrexian _ | x => rfl

private theorem groupFlexibleSymbols_sum (cost : ManaCost) :
    2 * listSum Prod.snd (groupFlexibleSymbols cost).1.toList +
      listSum (fun x => x.2.2) (groupFlexibleSymbols cost).2.1.toList +
      (groupFlexibleSymbols cost).2.2 =
    listSum flexSymbolValue cost.symbols.toList := by
  rw [groupFlexibleSymbols_eq_fold]
  have h := groupFlexibleSymbols_fold_sum cost.symbols.toList #[] #[] 0
  simpa [listSum] using h

private theorem solveHybridsCoverLoop_le (limit paidSoFar remCap maxA m : Nat)
    (a b : Color) (cc : ColorCounts) (step : ColorCounts → Nat → Nat)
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

private theorem solveHybridsCover_le (hybrids : List (Color × Color × Nat))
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
        have hm : Nat.min k (cc.get a + cc.get b) ≤ k := Nat.min_le_left _ _
        exact ih cc' (paidSoFar + Nat.min k (cc.get a + cc.get b)) (remCap - k) cur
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
    (hybrids : List (Color × Color × Nat)) (totalHybrids : Nat)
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

theorem coveredMana_le_manaValue (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) :
    p.coveredMana cost spend ≤ cost.manaValue := by
  unfold coveredMana
  split
  · exact Nat.min_le_right _ _
  · split
    · exact Nat.min_le_right _ _
    · dsimp only
      have hfixed := coverFixedPass_le cost.symbols 0 spend p 0
      simp only [List.drop_zero, Nat.zero_add] at hfixed
      have hflex := groupFlexibleSymbols_sum cost
      have hsplit := listSum_fixed_add_flex cost.symbols.toList
      have hmv := ManaCost.manaValue_eq_listSum cost
      rcases hgrp : groupFlexibleSymbols cost with ⟨twobrids, hybrids, baseGeneric⟩
      rw [hgrp] at hflex
      dsimp only at hflex ⊢
      split
      · refine Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) ?_
        omega
      · apply solveTwobridsCover_le
        · rw [← Array.foldl_toList,
            list_foldl_congr (fun acc (x : Color × Color × Nat) => acc + x.2.2) hybrids.toList 0
              (fun acc x => by rcases x with ⟨_, _, k⟩; rfl),
            foldl_add_eq_listSum, Nat.zero_add]
          exact Nat.le_refl _
        · omega
        · rw [← Array.foldl_toList,
            list_foldl_congr (fun acc (x : Color × Color × Nat) => acc + x.2.2) hybrids.toList 0
              (fun acc x => by rcases x with ⟨_, _, k⟩; rfl),
            foldl_add_eq_listSum, Nat.zero_add]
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
