import Mtg.Engine.Card.Keywords

/-!
# Shared Leaf Keyword & Counter Proof Helpers (`Mtg.Engine.Proofs.CardKeywordHelpers`)

Non-precompiled leaf proof helpers depending only on `Mtg.Engine.Card.Keywords`
(off `Mtg.Engine.GameCore`) so `CardAstContracts`, `RulesSimpleKeywordLayer6`,
`RulesCountedKeywordLayer6`, and per-keyword Layer-6 suites can discharge
`CountedKeyword` `BEq` equivalences and `CounterKind.grantedKeyword?` exclusion
theorems in O(1) without realizing per-module `.splitter` constants.
-/

namespace Mtg.Engine

private theorem countedKeyword_ofNat_ctorIdx (ck : CountedKeyword) :
    CountedKeyword.ofNat ck.ctorIdx = ck := by
  cases ck <;> rfl

theorem countedKeyword_beq_iff (a b : CountedKeyword) :
    (a == b) = true ↔ a = b := by
  constructor
  · intro h
    have hidx : a.ctorIdx = b.ctorIdx := beq_iff_eq.mp h
    have h1 := congrArg CountedKeyword.ofNat hidx
    rw [countedKeyword_ofNat_ctorIdx, countedKeyword_ofNat_ctorIdx] at h1
    exact h1
  · rintro rfl
    exact beq_self_eq_true a.ctorIdx

/-- True iff `kw` is one of the 15 CR 122.1b keyword abilities granted by a keyword counter. -/
def isCounterGrantedKw : KeywordAbility → Bool
  | .simple .flying
  | .simple .firstStrike
  | .simple .doubleStrike
  | .simple .deathtouch
  | .simple .decayed
  | .simple .exalted
  | .simple .haste
  | .simple .indestructible
  | .simple .lifelink
  | .simple .menace
  | .simple .reach
  | .simple .shadow
  | .simple .trample
  | .simple .vigilance
  | .hexproof none => true
  | _ => false

namespace CounterKind

private def isConsecutiveIdx (i : Nat) : List CounterKind → Bool
  | [] => true
  | k :: ks => (k.ctorIdx == i) && isConsecutiveIdx (i + 1) ks

private theorem mem_of_isConsecutiveIdx :
    ∀ (l : List CounterKind) (i : Nat), isConsecutiveIdx i l = true →
      ∀ (k : CounterKind), i ≤ k.ctorIdx → k.ctorIdx < i + l.length → k ∈ l
  | [], _, _, _, _, h2 => by simp at h2; omega
  | x :: xs, i, h, k, h1, h2 => by
    simp only [isConsecutiveIdx, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : k.ctorIdx = i
    · have hxk : x = k := by
        have h' := congrArg CounterKind.ofNat (h.1.trans heq.symm)
        rw [CounterKind.ofNat_ctorIdx, CounterKind.ofNat_ctorIdx] at h'
        exact h'
      exact hxk ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem x (mem_of_isConsecutiveIdx xs (i + 1) h.2 k (by omega)
        (by simp only [List.length_cons] at h2; omega))

set_option maxRecDepth 2048 in
private theorem ctorIdx_lt_all_length (ck : CounterKind) :
    ck.ctorIdx < CounterKind.all.length := by
  have hlen : CounterKind.all.length = 125 := by decide
  rw [hlen]
  cases ck <;> decide

set_option maxRecDepth 2048 in
private theorem all_isConsecutiveIdx : isConsecutiveIdx 0 CounterKind.all = true := by
  decide

/-- Fast `O(N)` completeness proof for `CounterKind.all` via `ctorIdx` bijection. -/
theorem mem_all (k : CounterKind) : k ∈ CounterKind.all :=
  mem_of_isConsecutiveIdx CounterKind.all 0 all_isConsecutiveIdx k (Nat.zero_le _)
    (by simpa using ctorIdx_lt_all_length k)

/-- Inverse lookup mapping each CR 122.1b counter-granted `KeywordAbility` back to its unique
`CounterKind` (and `none` for all other keywords). -/
def grantedKeywordCounter? : KeywordAbility → Option CounterKind
  | .simple .flying => some .flying
  | .simple .firstStrike => some .firstStrike
  | .simple .doubleStrike => some .doubleStrike
  | .simple .deathtouch => some .deathtouch
  | .simple .decayed => some .decayed
  | .simple .exalted => some .exalted
  | .simple .haste => some .haste
  | .hexproof none => some .hexproof
  | .simple .indestructible => some .indestructible
  | .simple .lifelink => some .lifelink
  | .simple .menace => some .menace
  | .simple .reach => some .reach
  | .simple .shadow => some .shadow
  | .simple .trample => some .trample
  | .simple .vigilance => some .vigilance
  | _ => none

/-- Every `some kw` produced by `CounterKind.grantedKeyword?` satisfies `isCounterGrantedKw kw = true`. -/
theorem grantedKeyword?_isCounterGrantedKw (ck : CounterKind) (kw : KeywordAbility)
    (h : ck.grantedKeyword? = some kw) :
    isCounterGrantedKw kw = true := by
  cases ck <;> cases h <;> rfl

/-- Any keyword with `isCounterGrantedKw kw = false` is never granted by any CR 122.1b counter. -/
theorem grantedKeyword?_ne_of_not_counterGranted (ck : CounterKind) (kw : KeywordAbility)
    (hnot : isCounterGrantedKw kw = false) :
    ck.grantedKeyword? ≠ some kw := by
  intro h
  have ht := grantedKeyword?_isCounterGrantedKw ck kw h
  rw [hnot] at ht
  exact Bool.noConfusion ht

/-- No CR 122.1b keyword counter grants any `.counted` keyword ability. -/
theorem grantedKeyword?_ne_counted (ck : CounterKind) (k : CountedKeyword) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted k n) :=
  grantedKeyword?_ne_of_not_counterGranted ck (.counted k n) rfl

/-- Every `some kw` produced by `CounterKind.grantedKeyword?` uniquely identifies its counter via
`grantedKeywordCounter?`. -/
theorem grantedKeyword?_eq_some_imp_counter (k : CounterKind) (kw : KeywordAbility)
    (h : k.grantedKeyword? = some kw) :
    grantedKeywordCounter? kw = some k := by
  cases k <;> cases h <;> rfl

/-- Fast `O(1)` uniqueness characterization for any CR 122.1b keyword counter `ck` granting `kw`,
discharged once here instead of repeating 100+-arm `cases k <;> simp` in each keyword suite. -/
theorem grantedKeyword?_eq_some_iff_of (k ck : CounterKind) (kw : KeywordAbility)
    (hck : ck.grantedKeyword? = some kw)
    (hinv : grantedKeywordCounter? kw = some ck) :
    k.grantedKeyword? = some kw ↔ k = ck := by
  constructor
  · intro h
    exact Option.some.inj ((grantedKeyword?_eq_some_imp_counter k kw h).symm.trans hinv)
  · rintro rfl
    exact hck

end CounterKind

namespace CountedKeyword

private theorem all_getElem?_displayOffset_ck (c : CountedKeyword) :
    CountedKeyword.all[c.displayOffset]? = some c := by
  cases c <;> rfl

/-- Fast `O(1)` membership proof for `CountedKeyword.all` via `displayOffset`. -/
theorem mem_all (c : CountedKeyword) : c ∈ CountedKeyword.all :=
  List.mem_of_getElem? (all_getElem?_displayOffset_ck c)

end CountedKeyword

namespace MechanicKeyword

private theorem all_getElem?_displayOffset_mk (m : MechanicKeyword) :
    MechanicKeyword.all[m.displayOffset]? = some m := by
  cases m <;> rfl

/-- Fast `O(1)` membership proof for `MechanicKeyword.all` via `displayOffset`. -/
theorem mem_all (m : MechanicKeyword) : m ∈ MechanicKeyword.all :=
  List.mem_of_getElem? (all_getElem?_displayOffset_mk m)

end MechanicKeyword

namespace PlaytestSimpleKeyword

private theorem all_getElem?_displayOffset_pk (p : PlaytestSimpleKeyword) :
    PlaytestSimpleKeyword.all[p.displayOffset]? = some p := by
  cases p <;> rfl

/-- Fast `O(1)` membership proof for `PlaytestSimpleKeyword.all` via `displayOffset`. -/
theorem mem_all (p : PlaytestSimpleKeyword) : p ∈ PlaytestSimpleKeyword.all :=
  List.mem_of_getElem? (all_getElem?_displayOffset_pk p)

end PlaytestSimpleKeyword

namespace SimpleKeyword

/-- Fast `O(1)` membership proof for `SimpleKeyword.all` without unfolding `MechanicKeyword.all`
or `PlaytestSimpleKeyword.all`. -/
theorem mem_all (sk : SimpleKeyword) : sk ∈ SimpleKeyword.all := by
  unfold SimpleKeyword.all
  cases sk with
  | mechanic m =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨m, MechanicKeyword.mem_all m, rfl⟩))
  | playtest p =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, PlaytestSimpleKeyword.mem_all p, rfl⟩)
  | _ =>
    exact List.mem_append_left _ (List.mem_append_left _ (by simp))

end SimpleKeyword

end Mtg.Engine
