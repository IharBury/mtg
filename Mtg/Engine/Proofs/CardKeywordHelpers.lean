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

end CounterKind

end Mtg.Engine
