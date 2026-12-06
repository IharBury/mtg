import Mtg.Engine.Deck

/-!
# Deck Contract Proofs (`Mtg.Engine.Proofs.Deck`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for
`Mtg.Engine.Deck` (`countNames`, `validateDeck`, `isLegalDeck`).
-/

namespace Mtg.Engine

private def lookupNameCount (acc : List (String × Nat)) (name : String) : Nat :=
  match acc with
  | [] => 0
  | (k, n) :: rest => if k = name then n else lookupNameCount rest name

private theorem incName_map_fst_mem (acc : List (String × Nat)) (name x : String) :
    x ∈ (incName acc name).map Prod.fst ↔ x ∈ acc.map Prod.fst ∨ x = name := by
  induction acc with
  | nil => simp [incName]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.mem_cons]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | rfl)
        · exact h
        · exact Or.inl rfl
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      exact or_assoc.symm

private theorem incName_nodup (acc : List (String × Nat)) (name : String)
    (h : (acc.map Prod.fst).Nodup) : ((incName acc name).map Prod.fst).Nodup := by
  induction acc with
  | nil => simp [incName]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    rw [List.map_cons, List.nodup_cons] at h
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      exact h
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      rw [incName_map_fst_mem]
      rintro (hm | rfl)
      · exact h.1 hm
      · exact heq rfl

private theorem incName_sum (acc : List (String × Nat)) (name : String) :
    ((incName acc name).map Prod.snd).sum = (acc.map Prod.snd).sum + 1 := by
  induction acc with
  | nil => simp [incName]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      omega

private theorem incName_pos (acc : List (String × Nat)) (name : String)
    (hpos : ∀ p ∈ acc, 0 < p.2) : ∀ p ∈ incName acc name, 0 < p.2 := by
  induction acc with
  | nil =>
    intro p hp
    simp only [incName, List.mem_singleton] at hp
    subst hp
    omega
  | cons q rest ih =>
    rcases q with ⟨k, n⟩
    intro p hp
    unfold incName at hp
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hrest
      · omega
      · exact hpos p (List.mem_cons_of_mem _ hrest)
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact hpos (k, n) List.mem_cons_self
      · exact ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr)) p hrest

private theorem lookupNameCount_eq_zero_of_not_mem {acc : List (String × Nat)} {x : String}
    (h : x ∉ acc.map Prod.fst) : lookupNameCount acc x = 0 := by
  induction acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold lookupNameCount
    have hne : k ≠ x := Ne.symm h.1
    simp only [hne, ↓reduceIte]
    exact ih h.2

private theorem incName_lookupNameCount (acc : List (String × Nat)) (name x : String)
    (hnodup : (acc.map Prod.fst).Nodup) :
    lookupNameCount (incName acc name) x =
      if x = name then lookupNameCount acc x + 1 else lookupNameCount acc x := by
  induction acc with
  | nil =>
    unfold incName lookupNameCount
    by_cases hx : x = name
    · subst hx
      simp
    · have hne : name ≠ x := Ne.symm hx
      simp [hx, hne, lookupNameCount]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, lookupNameCount]
      by_cases hx : x = k
      · subst hx
        simp
      · have hne : k ≠ x := Ne.symm hx
        simp [hx, hne]
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, lookupNameCount]
      by_cases hkx : k = x
      · subst hkx
        have hne : k ≠ name := heq
        simp [hne]
      · simp only [hkx, ↓reduceIte]
        exact ih hnodup.2

private theorem mem_iff_lookupNameCount {acc : List (String × Nat)}
    (hnodup : (acc.map Prod.fst).Nodup) (hpos : ∀ p ∈ acc, 0 < p.2)
    (name : String) (n : Nat) :
    (name, n) ∈ acc ↔ n = lookupNameCount acc name ∧ 0 < n := by
  induction acc with
  | nil =>
    simp [lookupNameCount]
  | cons p rest ih =>
    rcases p with ⟨k, m⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hpos_rest : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hpos_head : 0 < m := hpos (k, m) List.mem_cons_self
    unfold lookupNameCount
    by_cases hkn : k = name
    · subst hkn
      simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro (rfl | hrest)
        · exact ⟨rfl, hpos_head⟩
        · exact False.elim (hnodup.1 (List.mem_map.mpr ⟨(k, n), hrest, rfl⟩))
      · rintro ⟨rfl, _⟩
        exact Or.inl rfl
    · simp only [hkn, ↓reduceIte, List.mem_cons, Prod.mk.injEq]
      have hne : name ≠ k := Ne.symm hkn
      simp only [hne, false_and, false_or]
      exact ih hnodup.2 hpos_rest

private theorem foldl_incName_props (cs : List CardDef) (acc : List (String × Nat))
    (hnodup : (acc.map Prod.fst).Nodup) (hpos : ∀ p ∈ acc, 0 < p.2) :
    let res := cs.foldl (fun a c => incName a c.name) acc
    (res.map Prod.fst).Nodup ∧
    (∀ p ∈ res, 0 < p.2) ∧
    (res.map Prod.snd).sum = (acc.map Prod.snd).sum + cs.length ∧
    ∀ name, lookupNameCount res name =
      lookupNameCount acc name + cs.countP (fun c => c.name == name) := by
  induction cs generalizing acc with
  | nil =>
    refine ⟨hnodup, hpos, by simp, fun _ => by simp⟩
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons, List.countP_cons]
    have hnodup1 := incName_nodup acc c.name hnodup
    have hpos1 := incName_pos acc c.name hpos
    have ⟨hn', hp', hsum', hcnt'⟩ := ih (incName acc c.name) hnodup1 hpos1
    refine ⟨hn', hp', ?_, ?_⟩
    · rw [hsum', incName_sum]
      omega
    · intro name
      rw [hcnt' name, incName_lookupNameCount acc c.name name hnodup]
      by_cases heq : c.name = name
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hbeq : (c.name == name) = false := beq_false_of_ne heq
        have hne : name ≠ c.name := Ne.symm heq
        simp only [hbeq, hne, ↓reduceIte, Bool.false_eq_true]
        omega

theorem countNames_nodup (cards : Array CardDef) :
    ((countNames cards).map Prod.fst).Nodup := by
  unfold countNames
  rw [← Array.foldl_toList]
  exact (foldl_incName_props cards.toList [] List.nodup_nil (by simp)).1

theorem countNames_sum (cards : Array CardDef) :
    ((countNames cards).map Prod.snd).sum = cards.size := by
  unfold countNames
  rw [← Array.foldl_toList]
  have h := (foldl_incName_props cards.toList [] List.nodup_nil (by simp)).2.2.1
  simpa using h

private theorem countNames_mem_iff (cards : Array CardDef) (name : String) (n : Nat) :
    (name, n) ∈ countNames cards ↔
      n = cards.toList.countP (fun c => c.name == name) ∧ 0 < n := by
  unfold countNames
  rw [← Array.foldl_toList]
  have h := foldl_incName_props cards.toList [] List.nodup_nil (by simp)
  rw [mem_iff_lookupNameCount h.1 h.2.1 name n, h.2.2.2 name]
  simp [lookupNameCount]

private theorem checkConstructedCounts_ok_iff (cards : Array CardDef)
    (counts : List (String × Nat)) :
    checkConstructedCounts cards counts = .ok () ↔
      ∀ name n, (name, n) ∈ counts →
        match
          (match cards.find? (fun c => c.name == name) with
           | some c => cardDeckCopyLimit? c
           | none => some 4) with
        | some maxAllowed => n ≤ maxAllowed
        | none => True := by
  induction counts with
  | nil =>
    simp [checkConstructedCounts]
  | cons p rest ih =>
    rcases p with ⟨name, n⟩
    unfold checkConstructedCounts
    dsimp only
    cases hfind : cards.find? (fun c => c.name == name) with
    | none =>
      by_cases hgt : n > 4
      · simp only [hgt, ↓reduceIte]
        constructor
        · intro herr; cases herr
        · intro hall
          have hle := hall name n List.mem_cons_self
          simp only [hfind] at hle
          omega
      · simp only [hgt, ↓reduceIte]
        rw [ih]
        constructor
        · intro h name' n' hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            simp only [hfind]
            omega
          · exact h name' n' htail
        · intro h name' n' htail
          exact h name' n' (List.mem_cons_of_mem _ htail)
    | some c =>
      dsimp only
      cases hlim : cardDeckCopyLimit? c with
      | none =>
        dsimp only
        rw [ih]
        constructor
        · intro h name' n' hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            simp only [hfind, hlim]
          · exact h name' n' htail
        · intro h name' n' htail
          exact h name' n' (List.mem_cons_of_mem _ htail)
      | some maxAllowed =>
        dsimp only
        by_cases hgt : n > maxAllowed
        · simp only [hgt, ↓reduceIte]
          constructor
          · intro herr; cases herr
          · intro hall
            have hle := hall name n List.mem_cons_self
            simp only [hfind, hlim] at hle
            omega
        · simp only [hgt, ↓reduceIte]
          rw [ih]
          constructor
          · intro h name' n' hmem
            rcases List.mem_cons.mp hmem with hhead | htail
            · cases hhead
              simp only [hfind, hlim]
              omega
            · exact h name' n' htail
          · intro h name' n' htail
            exact h name' n' (List.mem_cons_of_mem _ htail)

private theorem countP_pos_iff_exists_find? (cards : Array CardDef) (name : String) :
    0 < cards.toList.countP (fun c => c.name == name) ↔
      ∃ c, cards.find? (fun card => card.name == name) = some c := by
  constructor
  · intro hpos
    have hex : ∃ c ∈ cards.toList, (c.name == name) = true := List.countP_pos_iff.mp hpos
    rcases hex with ⟨c0, hc0, hname0⟩
    cases hfind : cards.find? (fun card => card.name == name) with
    | some c => exact ⟨c, rfl⟩
    | none =>
      have hnone := Array.find?_eq_none.mp hfind c0 (Array.mem_def.mpr hc0)
      simp [hname0] at hnone
  · rintro ⟨c, hfind⟩
    have hc : c ∈ cards := Array.mem_of_find?_eq_some hfind
    have hname : (c.name == name) = true :=
      Array.find?_some (p := fun (card : CardDef) => card.name == name) hfind
    exact List.countP_pos_iff.mpr ⟨c, Array.mem_def.mp hc, hname⟩

theorem validateDeck_ok_iff (fmt : Format) (cards : Array CardDef) :
    validateDeck fmt cards = .ok () ↔ DeckValid fmt cards := by
  unfold validateDeck DeckValid
  by_cases hsz : cards.size < fmt.minDeckSize
  · simp only [hsz, ↓reduceIte]
    constructor
    · intro h
      cases h
    · intro h
      omega
  · have hge : fmt.minDeckSize ≤ cards.size := Nat.le_of_not_lt hsz
    simp only [hsz, ↓reduceIte]
    cases fmt with
    | limited =>
      have hne : (Format.limited == Format.constructed) = false := rfl
      simp [hne, pure, Except.pure, hge]
    | constructed =>
      have heq : (Format.constructed == Format.constructed) = true := rfl
      simp only [heq, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      have hiff := checkConstructedCounts_ok_iff cards (countNames cards)
      cases hc : checkConstructedCounts cards (countNames cards) with
      | error e =>
        simp only [hc] at hiff ⊢
        constructor
        · intro h
          cases h
        · rintro ⟨_, hvalid⟩
          have hok : Except.error e = Except.ok () := hiff.mpr (by
            intro name n hmem
            have ⟨hcnt, hpos⟩ := (countNames_mem_iff cards name n).mp hmem
            have ⟨c, hfind⟩ := (countP_pos_iff_exists_find? cards name).mp (hcnt ▸ hpos)
            cases hlim : cardDeckCopyLimit? c with
            | none => simp only [hfind, hlim]
            | some maxAllowed =>
              simp only [hfind, hlim]
              rw [hcnt]
              exact hvalid trivial name c maxAllowed hfind hlim)
          cases hok
      | ok u =>
        cases u
        simp only [hc] at hiff ⊢
        have h := hiff.mp trivial
        constructor
        · intro _
          refine ⟨hge, fun _ name c maxAllowed hfind hlim => ?_⟩
          have hpos : 0 < cards.toList.countP (fun card => card.name == name) :=
            (countP_pos_iff_exists_find? cards name).mpr ⟨c, hfind⟩
          have hmem : (name, cards.toList.countP (fun card => card.name == name)) ∈ countNames cards :=
            (countNames_mem_iff cards name _).mpr ⟨rfl, hpos⟩
          have hcheck := h name _ hmem
          simp only [hfind, hlim] at hcheck
          exact hcheck
        · intro _
          trivial

theorem isLegalDeck_eq_true_iff (fmt : Format) (cards : Array CardDef) :
    isLegalDeck fmt cards = true ↔ DeckValid fmt cards := by
  rw [← validateDeck_ok_iff]
  unfold isLegalDeck
  cases validateDeck fmt cards with
  | ok u =>
    cases u
    simp
  | error _ =>
    simp

end Mtg.Engine
