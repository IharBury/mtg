import Mtg.Engine.Color
import Mtg.Engine.Zone
import Mtg.Engine.Turn
import Mtg.Engine.Rng
import Mtg.Engine.Card.Counter

/-!
# Leaf Primitive Contract Proofs (`Mtg.Engine.Proofs.Primitives`)

Non-precompiled Tier-B kernel-checked post-condition theorem suites for
`Mtg.Engine.Color`, `Mtg.Engine.Zone`, `Mtg.Engine.Turn`, `Mtg.Engine.Rng`,
and `Mtg.Engine.Card.Counter`.
-/

namespace Mtg.Engine

/-! ### `Color` and `ColorSet` -/

namespace Color

theorem all_complete (c : Color) : c ∈ Color.all := by
  cases c <;> simp [Color.all]

theorem all_nodup : Color.all.Nodup := by
  decide

end Color

namespace ColorSet

theorem count_le_five (s : ColorSet) : s.count ≤ 5 := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> decide

theorem isColorless_iff_count_zero (s : ColorSet) :
    s.isColorless = true ↔ s.count = 0 := by
  simp [isColorless]

theorem isMonocolored_iff (s : ColorSet) :
    s.isMonocolored = true ↔ s.count = 1 := by
  simp [isMonocolored]

theorem isMulticolored_iff (s : ColorSet) :
    s.isMulticolored = true ↔ s.count ≥ 2 := by
  simp [isMulticolored]

theorem isColorPair_iff (s : ColorSet) :
    s.isColorPair = true ↔ s.count = 2 := by
  simp [isColorPair]

theorem union_contains (a b : ColorSet) (c : Color) :
    (a.union b).contains c = (a.contains c || b.contains c) := by
  cases c <;> rfl

theorem union_comm (a b : ColorSet) : a.union b = b.union a := by
  cases a; cases b
  simp only [union, Bool.or_comm]

theorem union_assoc (a b c : ColorSet) : (a.union b).union c = a.union (b.union c) := by
  cases a; cases b; cases c
  simp only [union, Bool.or_assoc]

theorem diff_contains (a b : ColorSet) (c : Color) :
    (a.diff b).contains c = (a.contains c && !b.contains c) := by
  cases c <;> rfl

theorem sharesColor_eq_any (a b : ColorSet) :
    a.sharesColor b = Color.all.any (fun c => a.contains c && b.contains c) := by
  cases a; cases b
  simp [sharesColor, Color.all, contains, Bool.or_assoc]

theorem sharesColor_iff (a b : ColorSet) :
    a.sharesColor b = true ↔ ∃ c : Color, a.contains c = true ∧ b.contains c = true := by
  rw [sharesColor_eq_any]
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨c, _, ha, hb⟩
    exact ⟨c, ha, hb⟩
  · rintro ⟨c, ha, hb⟩
    exact ⟨c, Color.all_complete c, ha, hb⟩

theorem sharesColor_comm (a b : ColorSet) : a.sharesColor b = b.sharesColor a := by
  cases a; cases b
  simp only [sharesColor, Bool.and_comm]

theorem sharesColor_empty_left (b : ColorSet) : ColorSet.empty.sharesColor b = false := by
  cases b; rfl

theorem sharesColor_empty_right (a : ColorSet) : a.sharesColor ColorSet.empty = false := by
  rw [sharesColor_comm]
  exact sharesColor_empty_left a

theorem sharesColor_of_isColorless_left {a : ColorSet} (h : a.isColorless = true) (b : ColorSet) :
    a.sharesColor b = false := by
  cases a with
  | mk w u bl r g =>
    cases w <;> cases u <;> cases bl <;> cases r <;> cases g <;> simp [isColorless, count] at h
    exact sharesColor_empty_left b

theorem sharesColor_of_isColorless_right (a : ColorSet) {b : ColorSet} (h : b.isColorless = true) :
    a.sharesColor b = false := by
  rw [sharesColor_comm]
  exact sharesColor_of_isColorless_left h a

theorem ofList_toList (s : ColorSet) : ColorSet.ofList s.toList = s := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl

theorem toList_length (s : ColorSet) : s.toList.length = s.count := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl

theorem colorPairs_length : ColorSet.colorPairs.length = 10 := rfl

theorem colorPairs_all_isColorPair :
    ∀ s ∈ ColorSet.colorPairs, s.isColorPair = true := by
  decide

end ColorSet

/-! ### `Zone` -/

namespace Zone

theorem isHidden_eq_not_isPublic (z : Zone) : z.isHidden = !z.isPublic := rfl

theorem isOwned_imp_owner?_isSome (z : Zone) (h : z.isOwned = true) :
    z.owner?.isSome = true := by
  cases z <;> simp [isOwned, owner?] at h ⊢

theorem owner?_isSome_iff (z : Zone) :
    z.owner?.isSome = true ↔ z.isOwned = true ∨ ∃ p, z = .outside p := by
  cases z <;> simp [isOwned, owner?]

theorem isOwned_owner? (z : Zone) (h : z.isOwned = true) :
    ∃ p, z.owner? = some p := by
  cases z <;> simp [isOwned, owner?] at h ⊢

end Zone

/-! ### `Turn` (`Step` / `Phase`) -/

namespace Step

theorem all_complete (s : Step) : s ∈ Step.all := by
  cases s <;> simp [Step.all]

theorem all_nodup : Step.all.Nodup := by
  simp [Step.all]

theorem next?_none_iff (s : Step) : s.next? = none ↔ s = .cleanup := by
  cases s <;> simp [next?]

theorem isCombatPhase_iff (s : Step) : s.isCombatPhase = true ↔ s.phase = .combat := by
  cases s <;> simp [isCombatPhase, phase]

theorem isMainPhase_iff (s : Step) :
    s.isMainPhase = true ↔ s.phase = .precombatMain ∨ s.phase = .postcombatMain := by
  cases s <;> simp [isMainPhase, phase]

theorem phase_beginning_iff (s : Step) :
    s.phase = .beginning ↔ s = .untap ∨ s = .upkeep ∨ s = .draw := by
  cases s <;> simp [phase]

theorem phase_ending_iff (s : Step) :
    s.phase = .ending ↔ s = .end ∨ s = .cleanup := by
  cases s <;> simp [phase]

theorem playersReceivePriority_iff (s : Step) :
    s.playersReceivePriority = false ↔ s = .untap ∨ s = .cleanup := by
  cases s <;> simp [playersReceivePriority]

end Step

/-! ### `Rng` -/

namespace Rng

private theorem list_set_swap_perm {α : Type _} (l : List α) (i j : Nat)
    (hi : i < l.length) (hj : j < l.length) :
    ((l.set i l[j]).set j l[i]).Perm l := by
  by_cases hij : i = j
  · subst hij
    simp [List.set_getElem_self]
  · have hstep : ∀ (xs : List α) (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
        a < b → ((xs.set a xs[b]).set b xs[a]).Perm xs := by
      intro xs
      induction xs with
      | nil =>
        intro a _ ha
        simp at ha
      | cons x rest ih =>
        intro a b ha hb hab
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b' =>
            have hb' : b' < rest.length := by simp at hb; omega
            have hdecomp : rest = rest.take b' ++ rest[b'] :: rest.drop (b' + 1) := by
              rw [← List.drop_eq_getElem_cons hb', List.take_append_drop]
            have hset : rest.set b' x = rest.take b' ++ x :: rest.drop (b' + 1) := by
              rw [List.set_eq_take_append_cons_drop]
              simp only [hb', ↓reduceIte]
            simp only [List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
              List.getElem_cons_succ, hset]
            have h1 : (rest[b'] :: (rest.take b' ++ x :: rest.drop (b' + 1))).Perm
                (rest.take b' ++ rest[b'] :: x :: rest.drop (b' + 1)) :=
              List.perm_middle.symm
            have h2 : (rest.take b' ++ rest[b'] :: x :: rest.drop (b' + 1)).Perm
                (rest.take b' ++ x :: rest[b'] :: rest.drop (b' + 1)) :=
              List.Perm.append_left _ (List.Perm.swap x rest[b'] _)
            have h3 : (rest.take b' ++ x :: rest[b'] :: rest.drop (b' + 1)).Perm
                (x :: (rest.take b' ++ rest[b'] :: rest.drop (b' + 1))) :=
              List.perm_middle
            have h4 := h1.trans (h2.trans h3)
            rw [← hdecomp] at h4
            exact h4
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            have ha' : a' < rest.length := by simp at ha; omega
            have hb' : b' < rest.length := by simp at hb; omega
            simp only [List.set_cons_succ, List.getElem_cons_succ]
            exact List.Perm.cons x (ih a' b' ha' hb' (by omega))
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact hstep l i j hi hj hlt
    · have hcomm : (l.set i l[j]).set j l[i] = (l.set j l[i]).set i l[j] :=
        List.set_comm l[j] l[i] hij
      rw [hcomm]
      exact hstep l j i hj hi hgt

private theorem array_swap_perm {α : Type _} (a : Array α) (i j : Nat)
    (hi : i < a.size) (hj : j < a.size) :
    (a.swap i j hi hj).toList.Perm a.toList := by
  have hswap : (a.swap i j hi hj).toList =
      ((a.toList.set i a.toList[j]).set j a.toList[i]) := by
    simp [Array.swap, Array.toList_set]
  rw [hswap]
  exact list_set_swap_perm a.toList i j hi hj

theorem shuffleLoop_perm {α : Type _} (rng : Rng) (hrng : rng.state ≠ 0)
    (a : Array α) (i : Nat) :
    (shuffleLoop rng hrng a i).2.toList.Perm a.toList := by
  unfold shuffleLoop
  split
  · next hi =>
    let nextRes := rng.next hrng
    let remaining := a.size - i
    let j := i + (nextRes.2.toNat % remaining)
    have hj : j < a.size := by
      have hrem : 0 < remaining := by omega
      have hmod : nextRes.2.toNat % remaining < remaining := Nat.mod_lt _ hrem
      omega
    let a' := a.swap i j (by omega) hj
    have hrec : (shuffleLoop nextRes.1 (next_ne_zero rng hrng) a' (i + 1)).2.toList.Perm a'.toList :=
      shuffleLoop_perm nextRes.1 (next_ne_zero rng hrng) a' (i + 1)
    exact hrec.trans (array_swap_perm a i j (by omega) hj)
  · exact List.Perm.refl _
termination_by a.size - i
decreasing_by
  simp only [Array.size_swap]
  omega

theorem shuffle_perm {α : Type _} (self : Rng) (h : self.state ≠ 0) (arr : Array α) :
    List.Perm (self.shuffle h arr).2.toList arr.toList := by
  unfold shuffle
  split
  · exact List.Perm.refl _
  · exact shuffleLoop_perm self h arr 0

theorem shuffle_small {α : Type _} (self : Rng) (h : self.state ≠ 0) (arr : Array α)
    (hsz : arr.size ≤ 1) : (self.shuffle h arr).2 = arr := by
  simp [shuffle, hsz]

end Rng

/-! ### `CounterKind` and `CounterBag` -/

private def counterKindOfIdx : Nat → CounterKind
  | 0 => .plusOnePlusOne | 1 => .minusOneMinusOne | 2 => .loyalty | 3 => .hope
  | 4 => .charge | 5 => .stun | 6 => .shield | 7 => .finality
  | 8 => .plan | 9 => .burden | 10 => .quest | 11 => .invasion
  | 12 => .influence | 13 => .trample | 14 => .indestructible | 15 => .lifelink
  | 16 => .hone | 17 => .shadow | 18 => .lore | 19 => .story
  | 20 => .time | 21 => .haste | 22 => .vigilance | 23 => .flying
  | 24 => .menace | 25 => .reach | 26 => .deathtouch | 27 => .firstStrike
  | 28 => .doubleStrike | 29 => .decayed | 30 => .exalted | 31 => .hexproof
  | 32 => .poison | 33 => .peace | 34 => .promotion | 35 => .vow
  | 36 => .contract | 37 => .odor | 38 => .tide | 39 => .acorn | 40 => .tower
  | 41 => .page | 42 => .saurian | 43 => .void | 44 => .incarnation
  | 45 => .growth | 46 => .study | 47 => .pressure | 48 => .defense | 49 => .dream
  | 50 => .hoofprint | 51 => .fire | 52 => .conqueror | 53 => .experience
  | 54 => .ice | 55 => .age | 56 => .film | 57 => .ingenuity | 58 => .fuse | 59 => .fade
  | 60 => .hatchling | 61 => .luck | 62 => .blight | 63 => .soul | 64 => .cell
  | 65 => .point | 66 => .minusZeroMinusOne | 67 => .rally | 68 => .gold
  | 69 => .energy | 70 => .corpse | 71 => .hour | 72 => .omen | 73 => .invitation
  | 74 => .feeding | 75 => .bait | 76 => .divinity | 77 => .fellowship
  | 78 => .incubation | 79 => .revival | 80 => .stash | 81 => .wish
  | 82 => .minusTwoMinusOne | 83 => .level | 84 => .soot | 85 => .primeval
  | 86 => .basePowerFour | 87 => .baseToughnessFour | 88 => .milk | 89 => .release
  | 90 => .possession | 91 => .rev | 92 => .nest | 93 => .slumber
  | 94 => .coin | 95 => .flood | 96 => .supply | 97 => .ingredient | 98 => .memory
  | 99 => .bounty | 100 => .fate | 101 => .everything | 102 => .oil | 103 => .collection
  | 104 => .loot | 105 => .hit | 106 => .rad | 107 => .brain | 108 => .muster
  | 109 => .impostor | 110 => .bloodstain | 111 => .unlock | 112 => .duty
  | 113 => .net | 114 => .bore | 115 => .dread | 116 => .chorus | 117 => .landmark | 118 => .verse | 119 => .unity | 120 => .ribbon | 121 => .exposure | 122 => .eruption | 123 => .takeover | 124 => .skewer | 125 => .blessing | 126 => .storage | 127 => .suspect | 128 => .rejection | 129 => .night | 130 => .slime | 131 => .mining | 132 => .javelin | 133 => .petal | 134 => .brick | 135 => .reprieve | _ => .intel

private theorem counterKindOfIdx_ctorIdx (k : CounterKind) :
    counterKindOfIdx k.ctorIdx = k := by
  cases k <;> rfl

private theorem counterKind_of_ctorIdx_eq {a b : CounterKind} (h : a.ctorIdx = b.ctorIdx) :
    a = b := by
  rw [← counterKindOfIdx_ctorIdx a, ← counterKindOfIdx_ctorIdx b, h]

private local instance instLawfulBEqCounterKind : LawfulBEq CounterKind where
  eq_of_beq {a b} h := by
    change (a.ctorIdx == b.ctorIdx) = true at h
    exact counterKind_of_ctorIdx_eq (eq_of_beq h)
  rfl {a} := by
    change (a.ctorIdx == a.ctorIdx) = true
    exact beq_self_eq_true _

namespace CounterKind

private def isConsecutiveIdx (i : Nat) : List CounterKind → Bool
  | [] => true
  | k :: ks => (k.ctorIdx == i) && isConsecutiveIdx (i + 1) ks

private theorem ge_of_mem_isConsecutiveIdx :
    ∀ (l : List CounterKind) (i : Nat), isConsecutiveIdx i l = true →
      ∀ k ∈ l, i ≤ k.ctorIdx
  | [], _, _, _, hm => by cases hm
  | x :: xs, i, h, k, hm => by
    simp only [isConsecutiveIdx, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hm with rfl | htail
    · omega
    · have := ge_of_mem_isConsecutiveIdx xs (i + 1) h.2 k htail; omega

private theorem mem_of_isConsecutiveIdx :
    ∀ (l : List CounterKind) (i : Nat), isConsecutiveIdx i l = true →
      ∀ (k : CounterKind), i ≤ k.ctorIdx → k.ctorIdx < i + l.length → k ∈ l
  | [], _, _, _, _, h2 => by simp at h2; omega
  | x :: xs, i, h, k, h1, h2 => by
    simp only [isConsecutiveIdx, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : k.ctorIdx = i
    · exact counterKind_of_ctorIdx_eq (h.1.trans heq.symm) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem x (mem_of_isConsecutiveIdx xs (i + 1) h.2 k (by omega)
        (by simp only [List.length_cons] at h2; omega))

private theorem nodup_of_isConsecutiveIdx :
    ∀ (l : List CounterKind) (i : Nat), isConsecutiveIdx i l = true → l.Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, i, h => by
    simp only [isConsecutiveIdx, Bool.and_eq_true, beq_iff_eq] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_isConsecutiveIdx xs (i + 1) h.2⟩
    intro hm
    have := ge_of_mem_isConsecutiveIdx xs (i + 1) h.2 x hm
    omega

set_option maxRecDepth 2048 in
private theorem all_isConsecutiveIdx : isConsecutiveIdx 0 CounterKind.all = true := by
  decide

set_option maxRecDepth 2048 in
theorem all_complete (k : CounterKind) : k ∈ CounterKind.all :=
  mem_of_isConsecutiveIdx CounterKind.all 0 all_isConsecutiveIdx k (Nat.zero_le _)
    (by
      have hlen : CounterKind.all.length = 137 := by decide
      rw [hlen]
      have hlt : k.ctorIdx < 137 := by cases k <;> decide
      omega)

theorem all_nodup : CounterKind.all.Nodup :=
  nodup_of_isConsecutiveIdx CounterKind.all 0 all_isConsecutiveIdx

theorem matchPhrase_consumed_le (toks : List String) (n : Nat) (k : CounterKind)
    (consumed : Nat) (h : CounterKind.matchPhrase toks = some (n, k, consumed)) :
    consumed ≤ toks.length := by
  unfold matchPhrase at h
  cases toks with
  | nil => cases h
  | cons article rest =>
    dsimp only at h
    cases hcounted :
        (if (article == "a" || article == "an") = true then some (1, rest)
         else if (!article.isEmpty && article.all Char.isDigit) = true then
           article.toNat?.map (·, rest)
         else none) with
    | none =>
      rw [hcounted] at h
      cases h
    | some pair =>
      rcases pair with ⟨cnt, afterCount⟩
      have hafter : afterCount = rest := by
        by_cases h1 : (article == "a" || article == "an") = true
        · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcounted
          exact hcounted.2.symm
        · simp only [h1] at hcounted
          by_cases h2 : (!article.isEmpty && article.all Char.isDigit) = true
          · simp only [h2, ↓reduceIte] at hcounted
            cases hnat : article.toNat? with
            | none => rw [hnat] at hcounted; cases hcounted
            | some v => rw [hnat] at hcounted; cases hcounted; rfl
          · simp only [h2] at hcounted
            cases hcounted
      rw [hcounted] at h
      dsimp only at h
      cases hpref : ofPrefix afterCount with
      | none =>
        rw [hpref] at h
        cases h
      | some pk =>
        rcases pk with ⟨k', nameLen⟩
        rw [hpref] at h
        dsimp only at h
        cases hdrop : afterCount.drop nameLen with
        | nil =>
          rw [hdrop] at h
          cases h
        | cons word tail =>
          rw [hdrop] at h
          dsimp only at h
          split at h
          · cases h
            have hlen : 0 < (afterCount.drop nameLen).length := by
              rw [hdrop]
              simp
            rw [List.length_drop] at hlen
            simp only [List.length_cons, hafter] at hlen ⊢
            omega
          · cases h

end CounterKind

namespace CounterBag

theorem Canonical.nodup {bag : CounterBag} (h : bag.Canonical) :
    (bag.toList.map Prod.fst).Nodup :=
  CounterKind.all_nodup.sublist h.1

private def listCount (l : List (CounterKind × Nat)) (k : CounterKind) : Nat :=
  (l.filter (·.1 == k)).foldl (fun acc (_, n) => acc + n) 0

private theorem count_eq_listCount (bag : CounterBag) (k : CounterKind) :
    bag.count k = listCount bag.toList k := by
  simp only [count, listCount, ← Array.foldl_toList, Array.toList_filter]

private theorem foldl_add_init (l : List (CounterKind × Nat)) (init : Nat) :
    l.foldl (fun acc (_, n) => acc + n) init =
    init + l.foldl (fun acc (_, n) => acc + n) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨_, n⟩
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + n), ih n]
    omega

private theorem listCount_nil (k : CounterKind) : listCount [] k = 0 := rfl

private theorem listCount_cons (p : CounterKind × Nat) (rest : List (CounterKind × Nat))
    (k : CounterKind) :
    listCount (p :: rest) k = (if p.1 = k then p.2 else 0) + listCount rest k := by
  rcases p with ⟨k0, n⟩
  unfold listCount
  by_cases heq : k0 = k
  · subst heq
    have hbeq : (k0 == k0) = true := beq_self_eq_true k0
    simp only [List.filter_cons, hbeq, ↓reduceIte, List.foldl_cons, Nat.zero_add]
    exact foldl_add_init _ n
  · have hbeq : (k0 == k) = false := beq_false_of_ne heq
    simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte, heq, Nat.zero_add]

private theorem listCount_append (l1 l2 : List (CounterKind × Nat)) (k : CounterKind) :
    listCount (l1 ++ l2) k = listCount l1 k + listCount l2 k := by
  induction l1 with
  | nil => simp [listCount_nil]
  | cons p rest ih =>
    simp only [List.cons_append, listCount_cons, ih]
    omega

private theorem listCount_eq_zero_of_not_mem {l : List (CounterKind × Nat)} {k : CounterKind}
    (h : k ∉ l.map Prod.fst) : listCount l k = 0 := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : p.1 ≠ k := Ne.symm h.1
    simp only [listCount_cons, hne, ↓reduceIte, Nat.zero_add]
    exact ih h.2

private theorem listCount_filterMap_nodup (bag : CounterBag) (ks : List CounterKind)
    (hnodup : ks.Nodup) (k : CounterKind) :
    listCount (ks.filterMap (fun k' =>
      if bag.count k' > 0 then some (k', bag.count k') else none)) k =
    if k ∈ ks then bag.count k else 0 := by
  induction ks with
  | nil => simp [listCount_nil]
  | cons k0 rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_rest⟩
    simp only [List.filterMap_cons]
    by_cases hpos : bag.count k0 > 0
    · simp only [hpos, ↓reduceIte, listCount_cons, ih hnodup_rest]
      by_cases heq : k0 = k
      · subst heq
        simp only [↓reduceIte, List.mem_cons_self, hnotmem, Nat.add_zero]
      · have hne : k ≠ k0 := Ne.symm heq
        simp only [heq, ↓reduceIte, Nat.zero_add, List.mem_cons, hne, false_or]
    · simp only [hpos, ↓reduceIte, ih hnodup_rest]
      by_cases heq : k = k0
      · subst heq
        have hz : bag.count k = 0 := by omega
        simp only [hnotmem, ↓reduceIte, List.mem_cons_self, hz]
      · simp only [List.mem_cons, heq, false_or]

theorem canonical_count (bag : CounterBag) (k : CounterKind) :
    bag.canonical.count k = bag.count k := by
  rw [count_eq_listCount, canonical_toList,
    listCount_filterMap_nodup bag CounterKind.all CounterKind.all_nodup k]
  simp only [CounterKind.all_complete k, ↓reduceIte]

private theorem listCount_of_nodup_mem {l : List (CounterKind × Nat)} {k : CounterKind} {n : Nat}
    (hnodup : (l.map Prod.fst).Nodup) (hmem : (k, n) ∈ l) : listCount l k = n := by
  induction l with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k0, n0⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      simp only [listCount_cons, ↓reduceIte, listCount_eq_zero_of_not_mem hnodup.1, Nat.add_zero]
    · have hne : k0 ≠ k := by
        intro heq
        subst heq
        exact hnodup.1 (List.mem_map.mpr ⟨(k0, n), htail, rfl⟩)
      simp only [listCount_cons, hne, ↓reduceIte, Nat.zero_add]
      exact ih hnodup.2 htail

private theorem list_filterMap_congr {α β : Type _} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filterMap_cons, h x List.mem_cons_self]
    cases g x with
    | none => exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    | some b =>
      dsimp only
      congr 1
      exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem filterMap_sublist_eq (l : List (CounterKind × Nat))
    (ks : List CounterKind)
    (hsub : (l.map Prod.fst).Sublist ks)
    (hnodup : ks.Nodup)
    (hpos : ∀ p ∈ l, 0 < p.2) :
    ks.filterMap (fun k => if listCount l k > 0 then some (k, listCount l k) else none) = l := by
  induction ks generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons _ _ =>
      simp only [List.map_cons] at hsub
      cases hsub
  | cons k0 rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_rest⟩
    cases l with
    | nil =>
      simp only [List.filterMap_cons, listCount_nil, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
      exact ih [] (List.nil_sublist rest) hnodup_rest (by simp)
    | cons p lrest =>
      rcases p with ⟨k1, n1⟩
      simp only [List.map_cons] at hsub
      cases hsub with
      | cons _ hsub' =>
        have hk0not : k0 ∉ ((k1, n1) :: lrest).map Prod.fst := fun hm =>
          hnotmem (hsub'.subset hm)
        have hz : listCount ((k1, n1) :: lrest) k0 = 0 :=
          listCount_eq_zero_of_not_mem hk0not
        simp only [List.filterMap_cons, hz, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
        exact ih ((k1, n1) :: lrest) hsub' hnodup_rest hpos
      | cons_cons _ hsub' =>
        have hn1 : 0 < n1 := hpos (k0, n1) List.mem_cons_self
        have hnodup_l : ((k0, n1) :: lrest).map Prod.fst |>.Nodup := by
          rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => hnotmem (hsub'.subset hm), hnodup_rest.sublist hsub'⟩
        have hcntk0 : listCount ((k0, n1) :: lrest) k0 = n1 :=
          listCount_of_nodup_mem hnodup_l List.mem_cons_self
        simp only [List.filterMap_cons, hcntk0, hn1, ↓reduceIte]
        congr 1
        have hrest_eq : rest.filterMap (fun k =>
            if listCount ((k0, n1) :: lrest) k > 0 then some (k, listCount ((k0, n1) :: lrest) k) else none) =
          rest.filterMap (fun k =>
            if listCount lrest k > 0 then some (k, listCount lrest k) else none) := by
          apply list_filterMap_congr
          intro k hk
          have hne : k0 ≠ k := fun heq => hnotmem (heq ▸ hk)
          have hkcnt : listCount ((k0, n1) :: lrest) k = listCount lrest k := by
            simp only [listCount_cons, hne, ↓reduceIte, Nat.zero_add]
          rw [hkcnt]
        rw [hrest_eq]
        exact ih lrest hsub' hnodup_rest
          (fun q hq => hpos q (List.mem_cons_of_mem _ hq))

theorem canonical_eq_self (bag : CounterBag) (h : bag.Canonical) :
    bag.canonical = bag := by
  apply Array.ext'
  rw [canonical_toList]
  have hcongr : CounterKind.all.filterMap (fun k =>
      if bag.count k > 0 then some (k, bag.count k) else none) =
    CounterKind.all.filterMap (fun k =>
      if listCount bag.toList k > 0 then some (k, listCount bag.toList k) else none) :=
    list_filterMap_congr fun k _ => by rw [count_eq_listCount]
  rw [hcongr]
  exact filterMap_sublist_eq bag.toList CounterKind.all h.1 CounterKind.all_nodup h.2

theorem canonical_idem (bag : CounterBag) :
    bag.canonical.canonical = bag.canonical :=
  canonical_eq_self bag.canonical (canonical_isCanonical bag)

private theorem listCount_modify_at (l : List (CounterKind × Nat)) (idx : Nat)
    (k : CounterKind) (n : Nat) (hidx : idx < l.length) (hk : l[idx].1 = k)
    (k' : CounterKind) :
    listCount (l.set idx (k, l[idx].2 + n)) k' =
    if k' = k then listCount l k + n else listCount l k' := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons p rest ih =>
    rcases p with ⟨k0, m0⟩
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at hk
      subst hk
      simp only [List.set_cons_zero, List.getElem_cons_zero, listCount_cons]
      by_cases heq : k' = k0
      · subst heq
        simp only [↓reduceIte]
        omega
      · have hne : k0 ≠ k' := Ne.symm heq
        simp [heq, hne]
    | succ idx' =>
      have hidx' : idx' < rest.length := by simp at hidx; omega
      simp only [List.getElem_cons_succ] at hk
      simp only [List.set_cons_succ, List.getElem_cons_succ, listCount_cons]
      rw [ih idx' hidx' hk]
      by_cases heq : k' = k
      · subst heq
        simp only [↓reduceIte]
        omega
      · simp [heq]

theorem add_count (bag : CounterBag) (k : CounterKind) (n : Nat) (k' : CounterKind) :
    (bag.add k n).count k' = if k' = k then bag.count k + n else bag.count k' := by
  unfold add
  by_cases hn : n = 0
  · subst hn
    simp only [beq_self_eq_true, ↓reduceIte, canonical_count, Nat.add_zero]
    split <;> simp_all
  · have hbeq : (n == 0) = false := beq_false_of_ne hn
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases hfind : bag.findIdx? (·.1 == k) with
    | none =>
      dsimp only
      rw [canonical_count, count_eq_listCount, Array.toList_push, listCount_append,
        listCount_cons, listCount_nil, Nat.add_zero, ← count_eq_listCount]
      by_cases heq : k' = k
      · subst heq
        simp
      · have hne : k ≠ k' := Ne.symm heq
        simp [heq, hne]
    | some idx =>
      dsimp only
      rw [canonical_count]
      have hspec := Array.findIdx?_eq_some_iff_getElem.mp hfind
      rcases hspec with ⟨hidx, hk_eq, _⟩
      have hk : bag[idx].1 = k := eq_of_beq hk_eq
      have hmod : (bag.modify idx (fun (_, m) => (k, m + n))).toList =
          bag.toList.set idx (k, bag.toList[idx].2 + n) := by
        simp [Array.modify, Array.modifyM, hidx, Array.toList_set]
      rw [count_eq_listCount, hmod, listCount_modify_at bag.toList idx k n hidx hk k',
        ← count_eq_listCount, ← count_eq_listCount]

private theorem listCount_filter_ne (l : List (CounterKind × Nat)) (k k' : CounterKind) :
    listCount (l.filter (·.1 != k)) k' = if k' = k then 0 else listCount l k' := by
  induction l with
  | nil => simp [listCount_nil]
  | cons p rest ih =>
    rcases p with ⟨k0, m0⟩
    by_cases h0 : k0 = k
    · subst h0
      have hbne : (k0 != k0) = false := bne_self_eq_false k0
      simp only [List.filter_cons, hbne, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases heq : k' = k0
      · subst heq
        simp
      · have hne : k0 ≠ k' := Ne.symm heq
        simp [heq, hne, listCount_cons]
    · have hbne : (k0 != k) = true := bne_iff_ne.mpr h0
      simp only [List.filter_cons, hbne, ↓reduceIte, listCount_cons, ih]
      by_cases heq : k' = k
      · subst heq
        simp [h0]
      · simp [heq]

theorem sub_count (bag : CounterBag) (k : CounterKind) (n : Nat) (k' : CounterKind) :
    (bag.sub k n).count k' = if k' = k then bag.count k - n else bag.count k' := by
  unfold sub
  by_cases hn : n = 0
  · subst hn
    simp only [beq_self_eq_true, ↓reduceIte, canonical_count, Nat.sub_zero]
    split <;> simp_all
  · have hbeq : (n == 0) = false := beq_false_of_ne hn
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, canonical_count]
    by_cases hgt : bag.count k > n
    · simp only [hgt, ↓reduceIte]
      rw [count_eq_listCount, Array.toList_push, Array.toList_filter,
        listCount_append, listCount_filter_ne, listCount_cons, listCount_nil, Nat.add_zero,
        ← count_eq_listCount]
      by_cases heq : k' = k
      · subst heq
        simp
      · have hne : k ≠ k' := Ne.symm heq
        simp [heq, hne]
    · simp only [hgt, ↓reduceIte]
      rw [count_eq_listCount, Array.toList_filter, listCount_filter_ne, ← count_eq_listCount]
      by_cases heq : k' = k
      · subst heq
        have hsub : bag.count k' - n = 0 := by omega
        simp [hsub]
      · simp [heq]

theorem set_count (bag : CounterBag) (k : CounterKind) (n : Nat) (k' : CounterKind) :
    (bag.set k n).count k' = if k' = k then n else bag.count k' := by
  unfold set
  simp only [canonical_count]
  by_cases hn : n = 0
  · subst hn
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [count_eq_listCount, Array.toList_filter, listCount_filter_ne, ← count_eq_listCount]
  · have hbeq : (n == 0) = false := beq_false_of_ne hn
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [count_eq_listCount, Array.toList_push, Array.toList_filter, listCount_append,
      listCount_filter_ne, listCount_cons, listCount_nil, Nat.add_zero, ← count_eq_listCount]
    by_cases heq : k' = k
    · subst heq
      simp
    · have hne : k ≠ k' := Ne.symm heq
      simp [heq, hne]

private theorem foldl_add_count (a : CounterBag) (l : List (CounterKind × Nat))
    (k : CounterKind) :
    (l.foldl (fun acc (k0, n) => acc.add k0 n) a).count k =
    a.count k + listCount l k := by
  induction l generalizing a with
  | nil => simp [listCount_nil]
  | cons p rest ih =>
    rcases p with ⟨k0, n⟩
    simp only [List.foldl_cons, listCount_cons]
    rw [ih (a.add k0 n), add_count]
    by_cases heq : k = k0
    · subst heq
      simp only [↓reduceIte]
      omega
    · have hne : k0 ≠ k := Ne.symm heq
      simp [heq, hne]

theorem merge_count (a b : CounterBag) (k : CounterKind) :
    (a.merge b).count k = a.count k + b.count k := by
  unfold merge
  rw [canonical_count, ← Array.foldl_toList, foldl_add_count, ← count_eq_listCount]

end CounterBag

end Mtg.Engine
