import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.86 Annihilator AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesAnnihilatorLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.86 (Annihilator)** (subrules **CR 702.86a–b** on the 6 November 2026
Comprehensive Rules, completely off `Mtg.Engine.Game`, `Mtg.Engine.OracleParser`, and
`Mtg.Engine.CardPrint`):

- **CR 702.86a / CR 107.3 / CR 113.6 / CR 115.10a / CR 508.3a / CR 603.2c / CR 603.4 / CR 603.10 /
  CR 605.1b / CR 612.2 / CR 613.1c** (AST for both fixed `Annihilator N` via
  `CountedKeyword.annihilator` / `Keyword.annihilator n` and dynamic `Annihilator X` via
  `Keyword.annihilatorX amount`, canonical Oracle name `"annihilator"` and `ParamKeywordTag`
  parsing across lowercase/title forms, `KeywordTag` matching and exact `hasTag` equivalence with
  `hasAnyAnnihilator` across both `Annihilator N` and `Annihilator X`, exact `KeywordAbility.expand`
  producing `annihilatorTrigger n` and `annihilatorXTrigger amount`—plus exact definitional
  agreement `annihilatorXTrigger (.const (Int.ofNat n)) = annihilatorTrigger n`—with zero
  static/activated/special-action/additional-cost/alternative-cost/spell-instruction expansions,
  `usesLookBack = false` per CR 603.10, `isAttackTrigger = true` per CR 508.3a / 603.2d,
  `activeZones = #[.battlefield]` per CR 113.6, `interveningIf? = none` per CR 603.4,
  `effect.targets = .none` per CR 115.10a, `grouping = .perOccurrence` per CR 603.2c,
  `limit = .unlimited`, `isManaAbility = false` per CR 605.1b, and Layer-3 text-change invariance of
  `Keyword.annihilator n`, `annihilatorValues`, `annihilatorCount`, `annihilatorXCount`,
  `annihilatorTotalCount`, and `hasAnyAnnihilator` alongside recursive `ValueExpr` text-change
  preservation on `Keyword.annihilatorX amount`)
- **CR 702.86b / CR 113.2c** (cumulative multiplicity across multiple `Annihilator N` and
  `Annihilator X` instances: `isCumulative = true`, `KeywordAbility.add`/`merge`/`mergeAll`
  preserving every instance additively, `KeywordAbility.expandAll` emitting one trigger per
  instance, and exact `expandedKeywordTriggers` bijection with `annihilatorTotalCount` across
  arbitrary keyword arrays)
- **CR 122.1b** (absence of annihilator keyword counters:
  `CounterKind.grantedKeyword?_ne_annihilator`, `CounterKind.grantedKeyword?_ne_annihilatorX`,
  `keywordCounterAbilities_annihilatorValues_empty`,
  `keywordCounterAbilities_hasAnnihilator_false`,
  `keywordCounterAbilities_hasAnyAnnihilator_false`,
  `keywordCounterAbilities_annihilatorCount_zero`, and
  `keywordCounterAbilities_annihilatorTotalCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.86a–b / 702.178b / 708.2a**
  (CR 113.6 default battlefield-only grant filtering in `keywordFunctionsInZone`—consulted by
  `extractNonBattlefieldSelfL6` for off-battlefield `Max speed` self-grants under CR 702.178b—
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots &
  `lkiEventObjectAsGameObject`, `mkLayer6InitState` face-down/stripped masking and face-up
  multiplicity preservation, `applyLayer6Removal` across `.all`, `.loseIndestructible`, and
  selective `.loseKeywords`, `applyLayer6Entry` cumulative addition, `finalizeLayer6State`
  CR 101.2 `cantHaveKeywords` bounds and `.full`-mode trigger preservation for both
  `Annihilator N` and `Annihilator X`, `evalLayer6Fast` vs. `evalLayer6` agreement, and
  `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesAnnihilator`, which adds CR 702.86a–b / CR 903.4 canonical
Oracle printing and zero Commander color identity, runtime `"attacks"` trigger matching and
`BatchEventMask` isolation (excluding `becameAttacking` per CR 508.3a / 508.4), CR 603.2d trigger
doubling, CR 800.4d departed-controller suppression, CR 310.9b,d / 506.2 / 506.4c / 508.5 / 608.2h
defending-player and battlefield candidate-permanent resolution (including removed-from-combat /
left-battlefield LKI attackers and Indestructible / Hexproof / Shroud / Protection inclusion), and
end-to-end `execMoveZone` / `answerChooseObjects` / `stepInterpCont` / `sacrificePermanentsLoop` /
`sacrificeToGraveyard` sacrifice resolution (covering departed defending players, `Annihilator 0`
and negative-clamped `Annihilator X`, zero sacrificeable permanents, CR 101.2 `cantSacrificeObject`
including opponent-only static prohibitions, `≤ N` simultaneous auto-sacrifice, `Annihilator 1`
all-creatures `beginSacrificeCreature`, `> N` mandatory exact-`N` defending-player choice with
decline/invalid-pick rejection, and non-destruction owner-graveyard routing).
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Annihilator n` keyword ability (CR 702.86a). -/
def annihilator (n : Nat) : KeywordAbility := .counted .annihilator n

/-- Canonical `Annihilator X` keyword ability parameterized by `amount` (CR 702.86a / CR 107.3). -/
def annihilatorX (amount : ValueExpr) : KeywordAbility := .annihilatorX amount

end Keyword

namespace KeywordAbility

/-- The CR 702.86a sacrifice-choice instruction body shared by `Annihilator N` and `Annihilator X`:
defending player chooses exact `amount` permanents they control on the battlefield to sacrifice. -/
def annihilatorSacrificeBody (amount : ValueExpr) : Instruction :=
  .moveZone (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
    { choice? := some { chooser := .player .defendingPlayer, count := .exact amount } }

/-- The CR 702.86a triggered ability expanded from `Annihilator n`:
`"Whenever this creature attacks, defending player sacrifices N permanents."` -/
def annihilatorTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .attacks (.sameAs .this)
    effect := { body := annihilatorSacrificeBody (.const (Int.ofNat n)) } }

/-- The CR 702.86a / CR 107.3 triggered ability expanded from `Annihilator X` (`amount`):
`"Whenever this creature attacks, defending player sacrifices X permanents."` -/
def annihilatorXTrigger (amount : ValueExpr) : TriggeredAbility :=
  { word := .whenever
    pattern := .attacks (.sameAs .this)
    effect := { body := annihilatorSacrificeBody amount } }

/-- True when `k` is a dynamic `Annihilator X` keyword ability (CR 702.86a / CR 107.3). -/
def isAnnihilatorXKw : KeywordAbility → Bool
  | .annihilatorX _ => true
  | _ => false

/-- True when `k` is any annihilator keyword ability (`Annihilator N` or `Annihilator X`,
CR 702.86a). -/
def isAnnihilatorKw : KeywordAbility → Bool
  | .counted .annihilator _ => true
  | .annihilatorX _ => true
  | _ => false

/-- True when `ks` contains any fixed `Annihilator N` keyword ability (CR 702.86a). -/
def hasAnnihilator (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasCounted .annihilator ks

/-- Individual `N` values for each fixed `.counted .annihilator n` instance in `ks`, preserving
order and multiplicity (CR 702.86a–b). -/
def annihilatorValues (ks : Array KeywordAbility) : Array Nat :=
  KeywordAbility.countedValues .annihilator ks

/-- Number of fixed `Annihilator N` instances in `ks` (CR 702.86b). -/
def annihilatorCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .annihilator ks

/-- Number of dynamic `Annihilator X` instances in `ks` (CR 702.86b). -/
def annihilatorXCount (ks : Array KeywordAbility) : Nat :=
  (ks.filter isAnnihilatorXKw).size

/-- True when `ks` contains any annihilator keyword ability (`Annihilator N` or `Annihilator X`,
CR 702.86a). -/
def hasAnyAnnihilator (ks : Array KeywordAbility) : Bool :=
  ks.any isAnnihilatorKw

/-- Total number of annihilator instances (`Annihilator N` plus `Annihilator X`) in `ks`
(CR 702.86b: each triggers separately). -/
def annihilatorTotalCount (ks : Array KeywordAbility) : Nat :=
  (ks.filter isAnnihilatorKw).size

/-- Recognizer matching exclusively expanded CR 702.86a annihilator triggered abilities
(`annihilatorTrigger n` and `annihilatorXTrigger amount`). -/
def isAnnihilatorTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever, .attacks (.sameAs .this), .perOccurrence, none,
    [.battlefield], .unlimited, [], [],
    .moveZone (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice mods =>
    match mods.choice? with
    | some ch =>
      match ch.chooser, ch.count with
      | .player .defendingPlayer, .exact _ =>
        !ch.invertSelection && !ch.atRandom && !ch.revealFirst &&
          ch.filter?.isNone && ch.groupConstraint?.isNone &&
          ch.unlessMatching?.isNone && ch.extremeMetric?.isNone &&
          ch.onePerType.isEmpty && !ch.randomOwnerZone
      | _, _ => false
    | none => false
  | _, _, _, _, _, _, _, _, _ => false

end KeywordAbility

namespace Game

/-- True when `o` currently has any fixed `Annihilator N` keyword ability in Layer 6
(CR 702.86a). -/
def hasAnnihilator (g : Game) (o : GameObject) : Bool :=
  g.hasCounted .annihilator o

/-- Individual values for each fixed `.counted .annihilator n` instance currently on `o` in Layer 6,
preserving order and multiplicity (CR 702.86a–b). -/
def annihilatorValues (g : Game) (o : GameObject) : Array Nat :=
  g.countedValues .annihilator o

/-- Number of fixed `Annihilator N` instances currently on `o` in Layer 6 (CR 702.86b). -/
def annihilatorCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .annihilator o

/-- Number of dynamic `Annihilator X` instances currently on `o` in Layer 6 (CR 702.86b). -/
def annihilatorXCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.annihilatorXCount (g.currentKeywords o)

/-- True when `o` currently has any annihilator keyword ability (`Annihilator N` or `Annihilator X`)
in Layer 6 (CR 702.86a). -/
def hasAnyAnnihilator (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasAnyAnnihilator (g.currentKeywords o)

/-- Total number of annihilator instances (`Annihilator N` plus `Annihilator X`) currently on `o`
in Layer 6 (CR 702.86b). -/
def annihilatorTotalCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.annihilatorTotalCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `isAnnihilatorKw` / `isAnnihilatorXKw` -/

private theorem array_filter_size_eq_list_length_an {α : Type} (xs : Array α) (p : α → Bool) :
    (xs.filter p).size = (xs.toList.filter p).length := by
  have h := @Array.size_eq_length_toList α (xs.filter p)
  rw [h, Array.toList_filter]

private theorem array_filter_size_push_an {α : Type} (xs : Array α) (x : α) (p : α → Bool) :
    ((xs.push x).filter p).size = (xs.filter p).size + (if p x then 1 else 0) := by
  rw [array_filter_size_eq_list_length_an, array_filter_size_eq_list_length_an,
    Array.toList_push, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  cases p x <;> simp

private theorem array_filter_size_append_an {α : Type} (a b : Array α) (p : α → Bool) :
    ((a ++ b).filter p).size = (a.filter p).size + (b.filter p).size := by
  rw [array_filter_size_eq_list_length_an, array_filter_size_eq_list_length_an,
    array_filter_size_eq_list_length_an, Array.toList_append, List.filter_append, List.length_append]

private theorem list_filter_length_le_an {α : Type} (xs : List α) (p q : α → Bool) :
    ((xs.filter p).filter q).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    cases hp : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hq : q x with
      | false => simpa only [Bool.false_eq_true, ↓reduceIte] using ih
      | true =>
        simp only [↓reduceIte, List.length_cons]
        omega
    | true =>
      simp only [↓reduceIte, List.filter_cons]
      cases hq : q x with
      | false => simpa only [Bool.false_eq_true, ↓reduceIte] using ih
      | true =>
        simp only [↓reduceIte, List.length_cons]
        omega

private theorem array_filter_filter_size_le_an {α : Type} (xs : Array α) (p q : α → Bool) :
    ((xs.filter p).filter q).size ≤ (xs.filter q).size := by
  rw [array_filter_size_eq_list_length_an, array_filter_size_eq_list_length_an, Array.toList_filter]
  exact list_filter_length_le_an xs.toList p q

private theorem list_filter_length_pos_iff_any_an {α : Type} (xs : List α) (p : α → Bool) :
    0 < (xs.filter p).length ↔ xs.any p = true := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons, List.any_cons]
    cases hp : p x with
    | true => simp
    | false => simp [ih]

private theorem list_filter_disjoint_add_an {α : Type} (xs : List α) (p q : α → Bool)
    (hdisj : ∀ x, !(p x && q x) = true) :
    (xs.filter (fun x => p x || q x)).length =
      (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    have hd := hdisj x
    cases hp : p x <;> cases hq : q x
    · simp [ih]
    · simp [ih]; omega
    · simp [ih]; omega
    · simp [hp, hq] at hd

private theorem isAnnihilatorKw_eq_or (k : KeywordAbility) :
    KeywordAbility.isAnnihilatorKw k =
      ((KeywordAbility.countedVal? .annihilator k).isSome || KeywordAbility.isAnnihilatorXKw k) := by
  cases k with
  | counted ck n => cases ck <;> rfl
  | annihilatorX _ => rfl
  | _ => rfl

/-! ### 1. CR 702.86a / CR 107.3 / CR 605.1b / CR 612.2 / CR 613.1c — AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace CountedKeyword

/-- CR 702.86a: Canonical Oracle text name of `CountedKeyword.annihilator`. -/
theorem annihilator_oracleName : CountedKeyword.annihilator.oracleName = "annihilator" := rfl

/-- CR 702.86a: `CountedKeyword.annihilator` belongs to `CountedKeyword.all`. -/
theorem annihilator_mem_all : CountedKeyword.annihilator ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .annihilator

/-- CR 702.86a: `CountedKeyword.ofOracle?` parses `"annihilator"` to `some .annihilator`. -/
theorem annihilator_ofOracle? : CountedKeyword.ofOracle? "annihilator" = some .annihilator := rfl

/-- CR 702.86b / CR 113.2c: Multiple instances of annihilator on the same creature trigger
separately (`CountedKeyword.isCumulative = true`). -/
theorem annihilator_isCumulative : CountedKeyword.annihilator.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.86a: Canonical Oracle text name of `ParamKeywordTag.counted .annihilator`. -/
theorem counted_annihilator_oracleName :
    (ParamKeywordTag.counted .annihilator).oracleName = "annihilator" := rfl

/-- CR 702.86a: `ParamKeywordTag.ofOracle?` parses `"annihilator"` to
`some (.counted .annihilator)`. -/
theorem counted_annihilator_ofOracle? :
    ParamKeywordTag.ofOracle? "annihilator" = some (.counted .annihilator) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "annihilator".trimAscii.copy = "annihilator" :=
    trimAscii_copy_eq_self_of_no_ws "annihilator" (by decide)
  have hlow : "annihilator".map Char.toLower = "annihilator" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.86a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Annihilator"` to
`some (.counted .annihilator)`. -/
theorem counted_annihilator_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Annihilator" = some (.counted .annihilator) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Annihilator".trimAscii.copy = "Annihilator" :=
    trimAscii_copy_eq_self_of_no_ws "Annihilator" (by decide)
  have hlow : "Annihilator".map Char.toLower = "annihilator" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.86a: Layer-3 text changes leave `CountedKeyword.annihilator` unchanged. -/
theorem applyTextChanges_countedKeyword_annihilator (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.annihilator = CountedKeyword.annihilator := rfl

/-- CR 612.2 / 613.1c / 702.86a: Layer-3 text changes leave fixed `Annihilator n` unchanged. -/
theorem applyTextChanges_annihilator (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .annihilator n) =
      KeywordAbility.counted .annihilator n :=
  applyTextChanges_counted .annihilator tcs n

/-- CR 612.2 / 613.1c / 702.86a: Empty text changes leave `Annihilator X` (`amount`) unchanged. -/
theorem applyTextChanges_annihilatorX_empty (amount : ValueExpr) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.annihilatorX amount) =
      KeywordAbility.annihilatorX amount := rfl

/-- CR 612.2 / 613.1c / 702.86a: Layer-3 text changes preserve the `KeywordAbility.annihilatorX`
constructor and recursively transform its embedded `amount` expression. -/
theorem applyTextChanges_annihilatorX (tcs : Array TextChange) (amount : ValueExpr) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.annihilatorX amount) =
      KeywordAbility.annihilatorX (HasTextChange.applyTextChanges tcs amount) := by
  cases hemp : tcs.isEmpty with
  | true =>
    have h0 : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst h0
    rfl
  | false =>
    change (if tcs.isEmpty then KeywordAbility.annihilatorX amount
            else KeywordAbility.annihilatorX (HasTextChange.applyTextChanges tcs amount)) = _
    simp [hemp]

/-- CR 612.2 / 613.1c / 702.86a: Layer-3 text changes preserve `isAnnihilatorXKw` on every
keyword ability. -/
theorem isAnnihilatorXKw_applyTextChanges (tcs : Array TextChange) (k : KeywordAbility) :
    KeywordAbility.isAnnihilatorXKw (HasTextChange.applyTextChanges tcs k) =
      KeywordAbility.isAnnihilatorXKw k := by
  cases hemp : tcs.isEmpty with
  | true =>
    have h0 : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst h0
    cases k <;> rfl
  | false =>
    cases k <;> (
      change KeywordAbility.isAnnihilatorXKw (if tcs.isEmpty then _ else _) = _
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl)

/-- CR 612.2 / 613.1c / 702.86a: Layer-3 text changes preserve `isAnnihilatorKw` on every
keyword ability. -/
theorem isAnnihilatorKw_applyTextChanges (tcs : Array TextChange) (k : KeywordAbility) :
    KeywordAbility.isAnnihilatorKw (HasTextChange.applyTextChanges tcs k) =
      KeywordAbility.isAnnihilatorKw k := by
  cases hemp : tcs.isEmpty with
  | true =>
    have h0 : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst h0
    cases k <;> rfl
  | false =>
    cases k with
    | counted ck n =>
      rw [applyTextChanges_counted ck tcs n]
    | annihilatorX amt =>
      rw [applyTextChanges_annihilatorX tcs amt]
      rfl
    | _ =>
      change KeywordAbility.isAnnihilatorKw (if tcs.isEmpty then _ else _) = _
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- CR 612.2 / 613.1c / 702.86a: Empty text changes leave `annihilatorTrigger n` unchanged. -/
theorem applyTextChanges_empty_annihilatorTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.annihilatorTrigger n) =
      KeywordAbility.annihilatorTrigger n := rfl

/-- CR 612.2 / 613.1c / 702.86a: Empty text changes leave `annihilatorXTrigger amount` unchanged. -/
theorem applyTextChanges_empty_annihilatorXTrigger (amount : ValueExpr) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.annihilatorXTrigger amount) =
      KeywordAbility.annihilatorXTrigger amount := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.86b / CR 113.2c: Fixed `Annihilator n` is cumulative. -/
theorem annihilator_isCumulative (n : Nat) :
    (KeywordAbility.counted .annihilator n).isCumulative = true := rfl

/-- CR 702.86b / CR 113.2c: Dynamic `Annihilator X` is cumulative. -/
theorem annihilatorX_isCumulative (amount : ValueExpr) :
    (KeywordAbility.annihilatorX amount).isCumulative = true := rfl

/-- CR 702.86a: `Annihilator n` matches `.param (.counted .annihilator)`. -/
theorem matchesTag_annihilator (n : Nat) :
    (KeywordAbility.counted .annihilator n).matchesTag (.param (.counted .annihilator)) = true := rfl

/-- CR 702.86a: `Annihilator X` matches `.param (.counted .annihilator)`. -/
theorem matchesTag_annihilatorX (amount : ValueExpr) :
    (KeywordAbility.annihilatorX amount).matchesTag (.param (.counted .annihilator)) = true := rfl

/-- CR 702.86a: `Annihilator n` never matches any simple keyword tag. -/
theorem matchesTag_annihilator_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .annihilator n).matchesTag (.simple sk) = false := rfl

/-- CR 702.86a: `Annihilator X` never matches any simple keyword tag. -/
theorem matchesTag_annihilatorX_simple_false (amount : ValueExpr) (sk : SimpleKeyword) :
    (KeywordAbility.annihilatorX amount).matchesTag (.simple sk) = false := rfl

/-- CR 702.86a: `Annihilator n` matches `.param pt` iff `pt = .counted .annihilator`. -/
theorem matchesTag_annihilator_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .annihilator n).matchesTag (.param pt) = true ↔
      pt = .counted .annihilator :=
  matchesTag_counted_param_iff .annihilator n pt

/-- CR 702.86a: `Annihilator X` matches `.param pt` iff `pt = .counted .annihilator`. -/
theorem matchesTag_annihilatorX_param_iff (amount : ValueExpr) (pt : ParamKeywordTag) :
    (KeywordAbility.annihilatorX amount).matchesTag (.param pt) = true ↔
      pt = .counted .annihilator := by
  cases pt with
  | counted ck =>
    cases ck with
    | annihilator => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.86a: A `KeywordAbility` matches `.param (.counted .annihilator)` iff it is either a
fixed `Annihilator n` or a dynamic `Annihilator X`. -/
theorem matchesTag_eq_param_annihilator_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .annihilator)) = true ↔
      (∃ n, kw = .counted .annihilator n) ∨ (∃ amount, kw = .annihilatorX amount) := by
  cases kw with
  | counted ck n =>
    cases ck with
    | annihilator => exact ⟨fun _ => Or.inl ⟨n, rfl⟩, fun _ => rfl⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact nomatch h⟩
  | annihilatorX amount =>
    exact ⟨fun _ => Or.inr ⟨amount, rfl⟩, fun _ => rfl⟩
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk <;> exact ⟨fun h => Bool.noConfusion h, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact nomatch h⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact nomatch h⟩

/-- CR 702.86a: `matchesTag (.param (.counted .annihilator))` agrees identically with
`isAnnihilatorKw`. -/
theorem matchesTag_param_annihilator_eq_isAnnihilatorKw (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .annihilator)) = isAnnihilatorKw kw := by
  apply Bool.eq_iff_iff.mpr
  rw [matchesTag_eq_param_annihilator_iff]
  cases kw with
  | counted ck n =>
    cases ck with
    | annihilator => simp [isAnnihilatorKw]
    | _ => simp [isAnnihilatorKw]
  | annihilatorX amount => simp [isAnnihilatorKw]
  | _ => simp [isAnnihilatorKw]

/-- CR 702.86a: `KeywordAbility.hasTag ks (.param (.counted .annihilator))` agrees identically
with `KeywordAbility.hasAnyAnnihilator ks` (covering both `Annihilator N` and `Annihilator X`). -/
theorem hasTag_annihilator_eq_hasAnyAnnihilator (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .annihilator)) =
      KeywordAbility.hasAnyAnnihilator ks := by
  unfold KeywordAbility.hasTag KeywordAbility.hasAnyAnnihilator
  congr 1
  funext k
  exact matchesTag_param_annihilator_eq_isAnnihilatorKw k

/-- CR 702.86a: `KeywordAbility.expand (.counted .annihilator n)` produces exclusively the single
attack triggered ability `annihilatorTrigger n` and no static/activated/special-action/cost/spell
expansions. -/
theorem expand_annihilator_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .annihilator n)).triggeredAbilities = #[annihilatorTrigger n] ∧
    (KeywordAbility.expand (.counted .annihilator n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .annihilator n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .annihilator n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .annihilator n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .annihilator n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .annihilator n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.86a / CR 107.3: `KeywordAbility.expand (.annihilatorX amount)` produces exclusively the
single attack triggered ability `annihilatorXTrigger amount` and no
static/activated/special-action/cost/spell expansions. -/
theorem expand_annihilatorX_triggered (amount : ValueExpr) :
    (KeywordAbility.expand (.annihilatorX amount)).triggeredAbilities = #[annihilatorXTrigger amount] ∧
    (KeywordAbility.expand (.annihilatorX amount)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.annihilatorX amount)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.annihilatorX amount)).specialActions = #[] ∧
    (KeywordAbility.expand (.annihilatorX amount)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.annihilatorX amount)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.annihilatorX amount)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.86a / CR 107.3: Dynamic `Annihilator X` specialized to a constant `Int.ofNat n` expands
to the exact same triggered ability as fixed `Annihilator n`. -/
theorem annihilatorXTrigger_const_eq_annihilatorTrigger (n : Nat) :
    annihilatorXTrigger (.const (Int.ofNat n)) = annihilatorTrigger n := rfl

/-- CR 702.86a / CR 508.3a / CR 603.10: `annihilatorTrigger n` is a non-look-back attack trigger. -/
theorem expand_annihilator_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .annihilator n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, true)] := by
  rw [(expand_annihilator_triggered n).1]
  simp [annihilatorTrigger, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

/-- CR 702.86a / CR 508.3a / CR 603.10: `annihilatorXTrigger amount` is a non-look-back attack
trigger. -/
theorem expand_annihilatorX_pattern_flags (amount : ValueExpr) :
    ((KeywordAbility.expand (.annihilatorX amount)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, true)] := by
  rw [(expand_annihilatorX_triggered amount).1]
  simp [annihilatorXTrigger, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

/-- CR 702.86a / CR 113.6 / CR 115.10a / CR 603.2c / CR 603.4 / CR 605.1b: Complete field
characterization of `annihilatorTrigger n` (unconditional, non-targeting, battlefield-only,
non-mana-ability using the stack, instructing defending player to sacrifice `n` permanents). -/
theorem annihilatorTrigger_fields (n : Nat) :
    (annihilatorTrigger n).word = .whenever ∧
    (annihilatorTrigger n).pattern = .attacks (.sameAs .this) ∧
    (annihilatorTrigger n).grouping = .perOccurrence ∧
    (annihilatorTrigger n).interveningIf? = none ∧
    (annihilatorTrigger n).activeZones = #[.battlefield] ∧
    (annihilatorTrigger n).limit = .unlimited ∧
    (annihilatorTrigger n).effect.targets = .none ∧
    (annihilatorTrigger n).effect.body = annihilatorSacrificeBody (.const (Int.ofNat n)) ∧
    (annihilatorTrigger n).onceEachTurn = false ∧
    (annihilatorTrigger n).onceEver = false ∧
    (annihilatorTrigger n).optionalOnceEachTurn = false ∧
    (annihilatorTrigger n).isManaAbility = false ∧
    (annihilatorTrigger n).isManaSpentCastScry = false := by
  have hmana : (annihilatorTrigger n).isManaAbility = false := by
    simp [annihilatorTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- CR 702.86a / CR 107.3 / CR 113.6 / CR 115.10a / CR 603.2c / CR 603.4 / CR 605.1b: Complete
field characterization of `annihilatorXTrigger amount` (unconditional, non-targeting,
battlefield-only, non-mana-ability using the stack, instructing defending player to sacrifice
`amount` permanents). -/
theorem annihilatorXTrigger_fields (amount : ValueExpr) :
    (annihilatorXTrigger amount).word = .whenever ∧
    (annihilatorXTrigger amount).pattern = .attacks (.sameAs .this) ∧
    (annihilatorXTrigger amount).grouping = .perOccurrence ∧
    (annihilatorXTrigger amount).interveningIf? = none ∧
    (annihilatorXTrigger amount).activeZones = #[.battlefield] ∧
    (annihilatorXTrigger amount).limit = .unlimited ∧
    (annihilatorXTrigger amount).effect.targets = .none ∧
    (annihilatorXTrigger amount).effect.body = annihilatorSacrificeBody amount ∧
    (annihilatorXTrigger amount).onceEachTurn = false ∧
    (annihilatorXTrigger amount).onceEver = false ∧
    (annihilatorXTrigger amount).optionalOnceEachTurn = false ∧
    (annihilatorXTrigger amount).isManaAbility = false ∧
    (annihilatorXTrigger amount).isManaSpentCastScry = false := by
  have hmana : (annihilatorXTrigger amount).isManaAbility = false := by
    simp [annihilatorXTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

theorem isAnnihilatorTrigger_annihilatorTrigger (n : Nat) :
    isAnnihilatorTrigger (annihilatorTrigger n) = true := rfl

theorem isAnnihilatorTrigger_annihilatorXTrigger (amount : ValueExpr) :
    isAnnihilatorTrigger (annihilatorXTrigger amount) = true := rfl

theorem annihilatorValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.annihilatorValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.annihilatorValues ks :=
  countedValues_applyTextChanges .annihilator tcs ks

theorem annihilatorCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.annihilatorCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.annihilatorCount ks :=
  countedCount_applyTextChanges .annihilator tcs ks

theorem hasAnnihilator_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasAnnihilator (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasAnnihilator ks :=
  hasCounted_applyTextChanges .annihilator tcs ks

theorem annihilatorXCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.annihilatorXCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.annihilatorXCount ks := by
  change KeywordAbility.annihilatorXCount
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · unfold annihilatorXCount
    rw [array_filter_size_eq_list_length_an, array_filter_size_eq_list_length_an,
      Array.toList_map, List.filter_map, List.length_map]
    congr 1
    have hcomp : isAnnihilatorXKw ∘ HasTextChange.applyTextChanges tcs = isAnnihilatorXKw := by
      funext k
      exact HasTextChange.isAnnihilatorXKw_applyTextChanges tcs k
    rw [hcomp]

theorem annihilatorTotalCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.annihilatorTotalCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.annihilatorTotalCount ks := by
  change KeywordAbility.annihilatorTotalCount
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · unfold annihilatorTotalCount
    rw [array_filter_size_eq_list_length_an, array_filter_size_eq_list_length_an,
      Array.toList_map, List.filter_map, List.length_map]
    congr 1
    have hcomp : isAnnihilatorKw ∘ HasTextChange.applyTextChanges tcs = isAnnihilatorKw := by
      funext k
      exact HasTextChange.isAnnihilatorKw_applyTextChanges tcs k
    rw [hcomp]

theorem hasAnyAnnihilator_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasAnyAnnihilator (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasAnyAnnihilator ks := by
  change KeywordAbility.hasAnyAnnihilator
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · unfold hasAnyAnnihilator
    rw [← Array.any_toList, ← Array.any_toList, Array.toList_map, List.any_map]
    have hcomp : isAnnihilatorKw ∘ HasTextChange.applyTextChanges tcs = isAnnihilatorKw := by
      funext k
      exact HasTextChange.isAnnihilatorKw_applyTextChanges tcs k
    rw [hcomp]

/-! ### 2. CR 702.86b / CR 113.2c — Cumulativity & Multiplicity Preservation -/

theorem annihilatorCount_eq_annihilatorValues_size (ks : Array KeywordAbility) :
    KeywordAbility.annihilatorCount ks = (KeywordAbility.annihilatorValues ks).size :=
  countedCount_eq_countedValues_size .annihilator ks

theorem hasAnnihilator_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasAnnihilator ks = true ↔ ∃ n, KeywordAbility.counted .annihilator n ∈ ks :=
  hasCounted_iff_exists_mem .annihilator ks

theorem annihilatorCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.annihilatorCount ks ↔ KeywordAbility.hasAnnihilator ks = true :=
  countedCount_pos_iff .annihilator ks

theorem annihilatorTotalCount_eq_add (ks : Array KeywordAbility) :
    KeywordAbility.annihilatorTotalCount ks =
      KeywordAbility.annihilatorCount ks + KeywordAbility.annihilatorXCount ks := by
  have hcnt : KeywordAbility.annihilatorCount ks =
      (ks.toList.filter (fun k => (countedVal? .annihilator k).isSome)).length := by
    rw [annihilatorCount_eq_annihilatorValues_size, annihilatorValues,
      Array.size_eq_length_toList, countedValues_eq_toList_filterMap]
    induction ks.toList with
    | nil => rfl
    | cons k rest ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      cases hval : countedVal? .annihilator k with
      | none => simp [ih]
      | some n => simp [ih]
  unfold annihilatorTotalCount annihilatorXCount
  rw [array_filter_size_eq_list_length_an, array_filter_size_eq_list_length_an, hcnt]
  have hfn : isAnnihilatorKw =
      (fun k => (countedVal? .annihilator k).isSome || isAnnihilatorXKw k) :=
    funext isAnnihilatorKw_eq_or
  rw [hfn, list_filter_disjoint_add_an]
  intro k
  cases k with
  | counted ck n => cases ck <;> rfl
  | annihilatorX _ => rfl
  | _ => rfl

theorem annihilatorTotalCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.annihilatorTotalCount ks ↔ KeywordAbility.hasAnyAnnihilator ks = true := by
  unfold annihilatorTotalCount hasAnyAnnihilator
  rw [array_filter_size_eq_list_length_an, ← Array.any_toList]
  exact list_filter_length_pos_iff_any_an ks.toList isAnnihilatorKw

theorem hasAnyAnnihilator_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasAnyAnnihilator ks = true ↔
      (∃ n, KeywordAbility.counted .annihilator n ∈ ks) ∨
      (∃ amount, KeywordAbility.annihilatorX amount ∈ ks) := by
  unfold hasAnyAnnihilator
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, his⟩
    have hmem : k ∈ ks := Array.mem_toList_iff.mp hk
    cases k with
    | counted ck n =>
      cases ck with
      | annihilator => exact Or.inl ⟨n, hmem⟩
      | _ => exact Bool.noConfusion his
    | annihilatorX amount => exact Or.inr ⟨amount, hmem⟩
    | _ => exact Bool.noConfusion his
  · rintro (⟨n, hmem⟩ | ⟨amount, hmem⟩)
    · exact ⟨.counted .annihilator n, Array.mem_toList_iff.mpr hmem, rfl⟩
    · exact ⟨.annihilatorX amount, Array.mem_toList_iff.mpr hmem, rfl⟩

theorem add_annihilator (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .annihilator n) = ks.push (.counted .annihilator n) :=
  add_counted .annihilator rfl ks n

theorem add_annihilatorX (ks : Array KeywordAbility) (amount : ValueExpr) :
    KeywordAbility.add ks (.annihilatorX amount) = ks.push (.annihilatorX amount) := by
  unfold KeywordAbility.add
  simp only [KeywordAbility.isCumulative, Bool.true_or, ↓reduceIte]

theorem annihilatorValues_add_annihilator (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.annihilatorValues (KeywordAbility.add ks (.counted .annihilator n)) =
      (KeywordAbility.annihilatorValues ks).push n :=
  countedValues_add_counted .annihilator rfl ks n

theorem annihilatorValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.annihilatorValues (KeywordAbility.add ks k) =
      match k with
      | .counted .annihilator n => (KeywordAbility.annihilatorValues ks).push n
      | _ => KeywordAbility.annihilatorValues ks := by
  change KeywordAbility.countedValues .annihilator (KeywordAbility.add ks k) = _
  rw [countedValues_add .annihilator rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem annihilatorCount_add_annihilator (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.annihilatorCount (KeywordAbility.add ks (.counted .annihilator n)) =
      KeywordAbility.annihilatorCount ks + 1 :=
  countedCount_add_counted .annihilator rfl ks n

theorem annihilatorCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.annihilatorCount (KeywordAbility.add ks k) =
      KeywordAbility.annihilatorCount ks + match k with | .counted .annihilator _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .annihilator (KeywordAbility.add ks k) = _
  rw [countedCount_add .annihilator rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem annihilatorTotalCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.annihilatorTotalCount (KeywordAbility.add ks k) =
      KeywordAbility.annihilatorTotalCount ks + (if isAnnihilatorKw k then 1 else 0) := by
  cases his : isAnnihilatorKw k with
  | true =>
    have hcum : k.isCumulative = true := by
      cases k with
      | counted ck n => cases ck <;> first | rfl | exact Bool.noConfusion his
      | annihilatorX _ => rfl
      | _ => exact Bool.noConfusion his
    unfold KeywordAbility.add annihilatorTotalCount
    simp only [hcum, Bool.true_or, ↓reduceIte]
    rw [array_filter_size_push_an, his]
    rfl
  | false =>
    unfold KeywordAbility.add annihilatorTotalCount
    split
    · rw [array_filter_size_push_an, his]
    · simp

theorem annihilatorTotalCount_add_annihilator (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.annihilatorTotalCount (KeywordAbility.add ks (.counted .annihilator n)) =
      KeywordAbility.annihilatorTotalCount ks + 1 :=
  annihilatorTotalCount_add ks (.counted .annihilator n)

theorem annihilatorTotalCount_add_annihilatorX (ks : Array KeywordAbility) (amount : ValueExpr) :
    KeywordAbility.annihilatorTotalCount (KeywordAbility.add ks (.annihilatorX amount)) =
      KeywordAbility.annihilatorTotalCount ks + 1 :=
  annihilatorTotalCount_add ks (.annihilatorX amount)

theorem merge_annihilator_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .annihilator n] #[.counted .annihilator m] =
      #[.counted .annihilator n, .counted .annihilator m] :=
  merge_counted_preserves_multiplicity .annihilator rfl n m

theorem merge_annihilatorX_preserves_multiplicity (a b : ValueExpr) :
    KeywordAbility.merge #[.annihilatorX a] #[.annihilatorX b] =
      #[.annihilatorX a, .annihilatorX b] := by
  unfold KeywordAbility.merge
  simp [Array.foldl, KeywordAbility.add, KeywordAbility.isCumulative]

theorem merge_annihilator_mixed_preserves_multiplicity (n : Nat) (amount : ValueExpr) :
    KeywordAbility.merge #[.counted .annihilator n] #[.annihilatorX amount] =
      #[.counted .annihilator n, .annihilatorX amount] := by
  unfold KeywordAbility.merge
  simp [Array.foldl, KeywordAbility.add, KeywordAbility.isCumulative]

theorem annihilatorValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.annihilatorValues (KeywordAbility.merge a b) =
      KeywordAbility.annihilatorValues a ++ KeywordAbility.annihilatorValues b :=
  countedValues_merge .annihilator rfl a b

theorem merge_hasAnnihilator_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasAnnihilator (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasAnnihilator a = true ∨ KeywordAbility.hasAnnihilator b = true :=
  merge_hasCounted_iff .annihilator rfl a b

theorem annihilatorCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.annihilatorCount (KeywordAbility.merge a b) =
      KeywordAbility.annihilatorCount a + KeywordAbility.annihilatorCount b :=
  countedCount_merge .annihilator rfl a b

theorem annihilatorCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.annihilatorCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.annihilatorCount ks) 0 :=
  countedCount_mergeAll .annihilator rfl kss

private theorem foldl_add_annihilatorTotalCount (a : Array KeywordAbility)
    (bs : List KeywordAbility) :
    KeywordAbility.annihilatorTotalCount (bs.foldl KeywordAbility.add a) =
      KeywordAbility.annihilatorTotalCount a + (bs.filter isAnnihilatorKw).length := by
  induction bs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    rw [ih, annihilatorTotalCount_add]
    cases isAnnihilatorKw k <;> simp <;> omega

theorem annihilatorTotalCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.annihilatorTotalCount (KeywordAbility.merge a b) =
      KeywordAbility.annihilatorTotalCount a + KeywordAbility.annihilatorTotalCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList, foldl_add_annihilatorTotalCount]
  unfold annihilatorTotalCount
  rw [array_filter_size_eq_list_length_an b]

theorem merge_hasAnyAnnihilator_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasAnyAnnihilator (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasAnyAnnihilator a = true ∨ KeywordAbility.hasAnyAnnihilator b = true := by
  rw [← annihilatorTotalCount_pos_iff, ← annihilatorTotalCount_pos_iff,
    ← annihilatorTotalCount_pos_iff, annihilatorTotalCount_merge]
  omega

private theorem foldl_merge_annihilatorTotalCount (acc : Array KeywordAbility)
    (kss : List (Array KeywordAbility)) :
    KeywordAbility.annihilatorTotalCount (kss.foldl KeywordAbility.merge acc) =
      kss.foldl (fun n ks => n + KeywordAbility.annihilatorTotalCount ks)
        (KeywordAbility.annihilatorTotalCount acc) := by
  induction kss generalizing acc with
  | nil => rfl
  | cons ks rest ih =>
    simp only [List.foldl_cons]
    rw [ih, annihilatorTotalCount_merge]

theorem annihilatorTotalCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.annihilatorTotalCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.annihilatorTotalCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact foldl_merge_annihilatorTotalCount #[] kss.toList

theorem expandAll_append_triggeredAbilities_an (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities :=
  expandAll_append_triggeredAbilities a b

theorem expandAll_push_annihilator_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .annihilator n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (annihilatorTrigger n) :=
  expandAll_push_counted_triggeredAbilities .annihilator annihilatorTrigger (fun _ => rfl) ks n

theorem expandAll_push_annihilatorX_triggeredAbilities (ks : Array KeywordAbility)
    (amount : ValueExpr) :
    (KeywordAbility.expandAll (ks.push (.annihilatorX amount))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (annihilatorXTrigger amount) := by
  have hpush : ks.push (.annihilatorX amount) = ks ++ #[.annihilatorX amount] := by
    apply Array.ext'; simp
  rw [hpush, expandAll_append_triggeredAbilities_an]
  have hsingle : (KeywordAbility.expandAll #[.annihilatorX amount]).triggeredAbilities =
      #[annihilatorXTrigger amount] := by
    unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
    rw [← Array.foldl_toList, Array.toList_map, List.toList_toArray,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    dsimp only [ExpandedKeyword.empty, ExpandedKeyword.merge]
    rw [Array.empty_append, (expand_annihilatorX_triggered amount).1]
  rw [hsingle]
  apply Array.ext'; simp

theorem expandAll_replicate_annihilator_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .annihilator n))).triggeredAbilities =
      Array.replicate k (annihilatorTrigger n) :=
  expandAll_replicate_counted_triggeredAbilities .annihilator annihilatorTrigger (fun _ => rfl) k n

theorem expandAll_map_annihilator_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .annihilator))).triggeredAbilities =
      ns.map annihilatorTrigger :=
  expandAll_map_counted_triggeredAbilities .annihilator annihilatorTrigger (fun _ => rfl) ns

end KeywordAbility

namespace EventObject

theorem hasAnnihilator_iff_mem (eo : EventObject) :
    KeywordAbility.hasAnnihilator eo.keywords = true ↔
      ∃ n, KeywordAbility.counted .annihilator n ∈ eo.keywords :=
  KeywordAbility.hasAnnihilator_iff_exists_mem eo.keywords

theorem hasAnyAnnihilator_iff_mem (eo : EventObject) :
    KeywordAbility.hasAnyAnnihilator eo.keywords = true ↔
      (∃ n, KeywordAbility.counted .annihilator n ∈ eo.keywords) ∨
      (∃ amount, KeywordAbility.annihilatorX amount ∈ eo.keywords) :=
  KeywordAbility.hasAnyAnnihilator_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Annihilator Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants `Annihilator N`. -/
theorem grantedKeyword?_ne_annihilator (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .annihilator n) :=
  CounterKind.grantedKeyword?_ne_counted ck .annihilator n

/-- CR 122.1b: No keyword counter grants `Annihilator X`. -/
theorem grantedKeyword?_ne_annihilatorX (ck : CounterKind) (amount : ValueExpr) :
    ck.grantedKeyword? ≠ some (.annihilatorX amount) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted ck (.annihilatorX amount) rfl

end CounterKind

namespace Game

theorem keywordCounterAbilities_annihilatorValues_empty (o : GameObject) :
    KeywordAbility.annihilatorValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_countedValues_empty .annihilator rfl o

theorem keywordCounterAbilities_hasAnnihilator_false (o : GameObject) :
    KeywordAbility.hasAnnihilator (Game.keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasCounted_false .annihilator rfl o

theorem keywordCounterAbilities_annihilatorCount_zero (o : GameObject) :
    KeywordAbility.annihilatorCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .annihilator rfl o

private theorem annihilatorTotalCount_replicate_nonAn (cnt : Nat) (kw : KeywordAbility)
    (hnon : KeywordAbility.isAnnihilatorKw kw = false) :
    KeywordAbility.annihilatorTotalCount (Array.replicate cnt kw) = 0 := by
  unfold KeywordAbility.annihilatorTotalCount
  rw [array_filter_size_eq_list_length_an, Array.toList_replicate]
  induction cnt with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.filter_cons, hnon, Bool.false_eq_true, ↓reduceIte]
    exact ih

theorem keywordCounterAbilities_annihilatorTotalCount_zero (o : GameObject) :
    KeywordAbility.annihilatorTotalCount (Game.keywordCounterAbilities o) = 0 := by
  unfold Game.keywordCounterAbilities
  split
  · rfl
  · rw [← Array.foldl_toList]
    have hall : ∀ p ∈ CounterKind.keywordCounters.toList,
        KeywordAbility.isAnnihilatorKw p.2 = false := by
      decide
    suffices h : ∀ (xs : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ xs, KeywordAbility.isAnnihilatorKw p.2 = false) →
        KeywordAbility.annihilatorTotalCount acc = 0 →
        KeywordAbility.annihilatorTotalCount (xs.foldl (fun a (p : CounterKind × KeywordAbility) =>
          let cnt := o.status.counterCount p.1
          if cnt > 0 then
            let kwArr := if p.2.isCumulative then Array.replicate cnt p.2 else #[p.2]
            KeywordAbility.merge a kwArr
          else a) acc) = 0 from h CounterKind.keywordCounters.toList #[] hall rfl
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hxs hacc
      simp only [List.foldl_cons]
      apply ih
      · intro q hq; exact hxs q (List.mem_cons_of_mem p hq)
      · have hp : KeywordAbility.isAnnihilatorKw p.2 = false := hxs p List.mem_cons_self
        split
        · rw [KeywordAbility.annihilatorTotalCount_merge, hacc, Nat.zero_add]
          split
          · exact annihilatorTotalCount_replicate_nonAn _ p.2 hp
          · unfold KeywordAbility.annihilatorTotalCount
            rw [array_filter_size_eq_list_length_an]
            simp [hp]
        · exact hacc

theorem keywordCounterAbilities_hasAnyAnnihilator_false (o : GameObject) :
    KeywordAbility.hasAnyAnnihilator (Game.keywordCounterAbilities o) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.annihilatorTotalCount_pos_iff _).mpr h
  rw [keywordCounterAbilities_annihilatorTotalCount_zero] at hpos
  omega

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.86a–b / 702.178b / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6: Fixed `Annihilator n` functions only on the battlefield (consulted by
`extractNonBattlefieldSelfL6` when filtering off-battlefield `Max speed` grants under CR 702.178b). -/
theorem keywordFunctionsInZone_annihilator (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .annihilator n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 113.6: Dynamic `Annihilator X` functions only on the battlefield (consulted by
`extractNonBattlefieldSelfL6` when filtering off-battlefield `Max speed` grants under CR 702.178b). -/
theorem keywordFunctionsInZone_annihilatorX (zk : ZoneKind) (amount : ValueExpr) :
    keywordFunctionsInZone zk (.annihilatorX amount) = (zk == .battlefield) := by
  cases zk <;> rfl

theorem expandedKeywordTriggers_annihilator_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .annihilator n] = #[KeywordAbility.annihilatorTrigger n] := rfl

theorem expandedKeywordTriggers_annihilatorX_singleton (amount : ValueExpr) :
    expandedKeywordTriggers #[.annihilatorX amount] = #[KeywordAbility.annihilatorXTrigger amount] := rfl

theorem expandedKeywordTriggers_annihilator_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .annihilator n, .counted .annihilator m] =
      #[KeywordAbility.annihilatorTrigger n, KeywordAbility.annihilatorTrigger m] := rfl

theorem expandedKeywordTriggers_append_an (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

theorem expandedKeywordTriggers_push_annihilator (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .annihilator n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.annihilatorTrigger n) :=
  expandedKeywordTriggers_push_counted .annihilator KeywordAbility.annihilatorTrigger
    (fun _ => rfl) ks n

theorem expandedKeywordTriggers_push_annihilatorX (ks : Array KeywordAbility) (amount : ValueExpr) :
    expandedKeywordTriggers (ks.push (.annihilatorX amount)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.annihilatorXTrigger amount) := by
  have hpush : ks.push (.annihilatorX amount) = ks ++ #[.annihilatorX amount] := by
    apply Array.ext'; simp
  rw [hpush, expandedKeywordTriggers_append_an, expandedKeywordTriggers_annihilatorX_singleton]
  apply Array.ext'; simp

theorem expandedKeywordTriggers_annihilator_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .annihilator n)) =
      Array.replicate k (KeywordAbility.annihilatorTrigger n) :=
  expandedKeywordTriggers_counted_replicate .annihilator KeywordAbility.annihilatorTrigger
    (fun _ => rfl) k n

theorem expandedKeywordTriggers_annihilator_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .annihilator)) =
      ns.map KeywordAbility.annihilatorTrigger :=
  expandedKeywordTriggers_counted_map .annihilator KeywordAbility.annihilatorTrigger
    (fun _ => rfl) ns

private theorem expandedKeywordTriggers_singleton_filter_isAnnihilatorTrigger_size
    (k : KeywordAbility) :
    ((expandedKeywordTriggers #[k]).filter KeywordAbility.isAnnihilatorTrigger).size =
      if KeywordAbility.isAnnihilatorKw k then 1 else 0 := by
  unfold expandedKeywordTriggers
  rw [array_filter_size_eq_list_length_an, ← Array.foldl_toList, List.toList_toArray]
  dsimp only [List.foldl_cons, List.foldl_nil]
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> try (rw [Array.empty_append]) <;> rfl
    | playtest pk => cases pk <;> rfl
    | _ => try (rw [Array.empty_append]) <;> rfl
  | playtest pk => cases pk <;> rfl
  | counted ck n =>
    cases ck with
    | annihilator => rw [Array.empty_append]; rfl
    | _ => try (rw [Array.empty_append]) <;> rfl
  | annihilatorX amt => rw [Array.empty_append]; rfl
  | _ => try (rw [Array.empty_append]) <;> rfl

/-- CR 702.86a–b / CR 113.2c: Exact bijection between all annihilator keyword instances
(`Annihilator N` and `Annihilator X`) in `ks` and expanded annihilator triggers in
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_filter_isAnnihilatorTrigger_size (ks : Array KeywordAbility) :
    ((expandedKeywordTriggers ks).filter KeywordAbility.isAnnihilatorTrigger).size =
      KeywordAbility.annihilatorTotalCount ks := by
  rcases ks with ⟨xs⟩
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hsplit : Array.mk (x :: rest) = #[x] ++ Array.mk rest := by apply Array.ext'; simp
    rw [hsplit, expandedKeywordTriggers_append_an, array_filter_size_append_an, ih,
      expandedKeywordTriggers_singleton_filter_isAnnihilatorTrigger_size]
    unfold KeywordAbility.annihilatorTotalCount
    rw [array_filter_size_append_an, array_filter_size_eq_list_length_an #[x]]
    cases han : KeywordAbility.isAnnihilatorKw x <;> simp [han]

/-- CR 702.86a: Every fixed `Annihilator n` in `ks` emits `annihilatorTrigger n` in
`expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_annihilator_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .annihilator n ∈ ks) :
    KeywordAbility.annihilatorTrigger n ∈ expandedKeywordTriggers ks := by
  rcases ks with ⟨xs⟩
  induction xs with
  | nil => simp at hmem
  | cons x rest ih =>
    have hsplit : Array.mk (x :: rest) = #[x] ++ Array.mk rest := by apply Array.ext'; simp
    rw [hsplit] at hmem ⊢
    rw [expandedKeywordTriggers_append_an, Array.mem_append]
    rw [Array.mem_append] at hmem
    rcases hmem with hx | hxs
    · have hx' : x = .counted .annihilator n := by simpa [eq_comm] using hx
      subst hx'
      exact Or.inl (by simp [expandedKeywordTriggers_annihilator_singleton])
    · exact Or.inr (ih hxs)

/-- CR 702.86a / CR 107.3: Every dynamic `Annihilator X` (`amount`) in `ks` emits
`annihilatorXTrigger amount` in `expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_annihilatorX_of_mem {ks : Array KeywordAbility}
    {amount : ValueExpr} (hmem : KeywordAbility.annihilatorX amount ∈ ks) :
    KeywordAbility.annihilatorXTrigger amount ∈ expandedKeywordTriggers ks := by
  rcases ks with ⟨xs⟩
  induction xs with
  | nil => simp at hmem
  | cons x rest ih =>
    have hsplit : Array.mk (x :: rest) = #[x] ++ Array.mk rest := by apply Array.ext'; simp
    rw [hsplit] at hmem ⊢
    rw [expandedKeywordTriggers_append_an, Array.mem_append]
    rw [Array.mem_append] at hmem
    rcases hmem with hx | hxs
    · have hx' : x = .annihilatorX amount := by simpa [eq_comm] using hx
      subst hx'
      exact Or.inl (by simp [expandedKeywordTriggers_annihilatorX_singleton])
    · exact Or.inr (ih hxs)

theorem resolveProtectionKeywords_annihilatorValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.annihilatorValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.annihilatorValues ks :=
  resolveProtectionKeywords_countedValues .annihilator src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_annihilatorCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.annihilatorCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.annihilatorCount ks :=
  resolveProtectionKeywords_countedCount .annihilator src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_hasAnnihilator (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasAnnihilator (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasAnnihilator ks :=
  resolveProtectionKeywords_hasCounted .annihilator src ks dropUnchosen cmdId?

private theorem foldl_colorAll_preserves_annihilatorTotalCount (cmdCI : ColorSet)
    (cs : List Color) (acc : Array KeywordAbility) :
    KeywordAbility.annihilatorTotalCount
        (cs.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) acc) =
      KeywordAbility.annihilatorTotalCount acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    split
    · exact ih acc
    · rw [ih]
      unfold KeywordAbility.annihilatorTotalCount
      rw [array_filter_size_push_an]
      rfl

theorem resolveProtectionKeywords_annihilatorTotalCount (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.annihilatorTotalCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.annihilatorTotalCount ks := by
  let step : Array KeywordAbility → KeywordAbility → Array KeywordAbility := fun acc k =>
    match k with
    | .protection .chosenCardType =>
      match src.status.chosenCardType with
      | some t => acc.push (.protection (.cardType t))
      | none => if dropUnchosen then acc else acc.push (.protection .chosenCardType)
    | .protection (.color .chosenOnSource) =>
      match src.status.chosenColor with
      | some c => acc.push (.protection (.color (.literal c)))
      | none => if dropUnchosen then acc else acc.push (.protection (.color .chosenOnSource))
    | .protection (.subtype .chosenOnSource) =>
      match src.status.chosenCreatureType with
      | some ty => acc.push (.protection (.subtype (.literal ty)))
      | none => if dropUnchosen then acc else acc.push (.protection (.subtype .chosenOnSource))
    | .protection .notInCommanderIdentity =>
      match cmdId? with
      | some cmdCI =>
        Color.all.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) acc
      | none => if dropUnchosen then acc else acc.push (.protection .notInCommanderIdentity)
    | .hexproof (some (.color .chosenOnSource)) =>
      match src.status.chosenColor with
      | some c => acc.push (.hexproof (some (.color (.literal c))))
      | none => if dropUnchosen then acc else acc.push (.hexproof (some (.color .chosenOnSource)))
    | .hexproof (some (.subtype .chosenOnSource)) =>
      match src.status.chosenCreatureType with
      | some ty => acc.push (.hexproof (some (.subtype (.literal ty))))
      | none => if dropUnchosen then acc else acc.push (.hexproof (some (.subtype .chosenOnSource)))
    | other => acc.push other
  have hstep : ∀ (acc : Array KeywordAbility) (k : KeywordAbility),
      KeywordAbility.annihilatorTotalCount (step acc k) =
        KeywordAbility.annihilatorTotalCount acc +
          (if KeywordAbility.isAnnihilatorKw k then 1 else 0) := by
    intro acc k
    have hpush_non : ∀ (a : Array KeywordAbility) (x : KeywordAbility),
        KeywordAbility.isAnnihilatorKw x = false →
        KeywordAbility.annihilatorTotalCount (a.push x) =
          KeywordAbility.annihilatorTotalCount a := fun a x hx => by
      unfold KeywordAbility.annihilatorTotalCount
      rw [array_filter_size_push_an, hx]
      rfl
    cases k with
    | protection q =>
      cases q with
      | chosenCardType =>
        dsimp only [step]
        cases src.status.chosenCardType with
        | some t => exact hpush_non acc _ rfl
        | none =>
          cases dropUnchosen with
          | true => rfl
          | false => exact hpush_non acc _ rfl
      | color cs =>
        cases cs with
        | chosenOnSource =>
          dsimp only [step]
          cases src.status.chosenColor with
          | some c => exact hpush_non acc _ rfl
          | none =>
            cases dropUnchosen with
            | true => rfl
            | false => exact hpush_non acc _ rfl
        | _ => exact hpush_non acc _ rfl
      | subtype ss =>
        cases ss with
        | chosenOnSource =>
          dsimp only [step]
          cases src.status.chosenCreatureType with
          | some ty => exact hpush_non acc _ rfl
          | none =>
            cases dropUnchosen with
            | true => rfl
            | false => exact hpush_non acc _ rfl
        | _ => exact hpush_non acc _ rfl
      | notInCommanderIdentity =>
        dsimp only [step]
        cases cmdId? with
        | some cmdCI =>
          exact foldl_colorAll_preserves_annihilatorTotalCount cmdCI Color.all acc
        | none =>
          cases dropUnchosen with
          | true => rfl
          | false => exact hpush_non acc _ rfl
      | _ => exact hpush_non acc _ rfl
    | hexproof q? =>
      cases q? with
      | some q =>
        cases q with
        | color cs =>
          cases cs with
          | chosenOnSource =>
            dsimp only [step]
            cases src.status.chosenColor with
            | some c => exact hpush_non acc _ rfl
            | none =>
              cases dropUnchosen with
              | true => rfl
              | false => exact hpush_non acc _ rfl
          | _ => exact hpush_non acc _ rfl
        | subtype ss =>
          cases ss with
          | chosenOnSource =>
            dsimp only [step]
            cases src.status.chosenCreatureType with
            | some ty => exact hpush_non acc _ rfl
            | none =>
              cases dropUnchosen with
              | true => rfl
              | false => exact hpush_non acc _ rfl
          | _ => exact hpush_non acc _ rfl
        | _ => exact hpush_non acc _ rfl
      | none => exact hpush_non acc _ rfl
    | counted ck n =>
      dsimp only [step]
      unfold KeywordAbility.annihilatorTotalCount
      rw [array_filter_size_push_an]
    | annihilatorX amt =>
      dsimp only [step]
      unfold KeywordAbility.annihilatorTotalCount
      rw [array_filter_size_push_an]
    | _ =>
      dsimp only [step]
      unfold KeywordAbility.annihilatorTotalCount
      rw [array_filter_size_push_an]
  have hfold : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.annihilatorTotalCount (xs.foldl step acc) =
        KeywordAbility.annihilatorTotalCount acc +
          (xs.filter KeywordAbility.isAnnihilatorKw).length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons]
      rw [ih, hstep]
      cases KeywordAbility.isAnnihilatorKw k <;> simp <;> omega
  change KeywordAbility.annihilatorTotalCount (ks.foldl step #[]) = _
  rw [← Array.foldl_toList, hfold]
  have hempty : KeywordAbility.annihilatorTotalCount #[] = 0 := rfl
  rw [hempty, Nat.zero_add]
  unfold KeywordAbility.annihilatorTotalCount
  exact (array_filter_size_eq_list_length_an ks KeywordAbility.isAnnihilatorKw).symm

theorem resolveProtectionKeywords_hasAnyAnnihilator (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasAnyAnnihilator (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasAnyAnnihilator ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.annihilatorTotalCount_pos_iff, ← KeywordAbility.annihilatorTotalCount_pos_iff,
    resolveProtectionKeywords_annihilatorTotalCount src ks dropUnchosen cmdId?]

theorem baseKeywordsWithCounters_lki_annihilatorValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.annihilatorValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.annihilatorValues o.printed.keywords :=
  baseKeywordsWithCounters_lki_countedValues .annihilator g o hlki

theorem baseKeywordsWithCounters_lki_annihilatorTotalCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.annihilatorTotalCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.annihilatorTotalCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_annihilatorTotalCount o o.printed.keywords false

theorem baseKeywordsWithCounters_faceDown_annihilatorValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.annihilatorValues (g.baseKeywordsWithCounters o) = #[] :=
  baseKeywordsWithCounters_faceDown_countedValues_empty .annihilator rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceDown_no_annihilator (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasAnnihilator (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.annihilatorCount (g.baseKeywordsWithCounters o) = 0 ∧
    KeywordAbility.hasAnyAnnihilator (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.annihilatorTotalCount (g.baseKeywordsWithCounters o) = 0 := by
  have h1 := baseKeywordsWithCounters_faceDown_no_counted .annihilator rfl g o hlki hfd
  have htot : KeywordAbility.annihilatorTotalCount (g.baseKeywordsWithCounters o) = 0 := by
    unfold baseKeywordsWithCounters
    simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
    exact keywordCounterAbilities_annihilatorTotalCount_zero o
  have hany : KeywordAbility.hasAnyAnnihilator (g.baseKeywordsWithCounters o) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hpos := (KeywordAbility.annihilatorTotalCount_pos_iff _).mpr h
    omega
  exact ⟨h1.1, h1.2, hany, htot⟩

theorem baseKeywordsWithCounters_faceUp_annihilatorValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.annihilatorValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.annihilatorValues (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedValues .annihilator rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_annihilatorCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.annihilatorCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.annihilatorCount (g.baseCard o).keywords ∧
    KeywordAbility.hasAnnihilator (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasAnnihilator (g.baseCard o).keywords ∧
    KeywordAbility.annihilatorTotalCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.annihilatorTotalCount (g.baseCard o).keywords ∧
    KeywordAbility.hasAnyAnnihilator (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasAnyAnnihilator (g.baseCard o).keywords := by
  have h1 := baseKeywordsWithCounters_faceUp_countedCount_and_has .annihilator rfl g o hlki hfd
  have htot : KeywordAbility.annihilatorTotalCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.annihilatorTotalCount (g.baseCard o).keywords := by
    unfold baseKeywordsWithCounters
    simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
    rw [KeywordAbility.annihilatorTotalCount_merge, resolveProtectionKeywords_annihilatorTotalCount,
      keywordCounterAbilities_annihilatorTotalCount_zero, Nat.add_zero]
    split
    · rfl
    · exact KeywordAbility.annihilatorTotalCount_applyTextChanges (g.evalLayer3 o)
        (g.baseCard o).keywords
  have hany : KeywordAbility.hasAnyAnnihilator (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasAnyAnnihilator (g.baseCard o).keywords := by
    apply Bool.eq_iff_iff.mpr
    rw [← KeywordAbility.annihilatorTotalCount_pos_iff, ← KeywordAbility.annihilatorTotalCount_pos_iff,
      htot]
  exact ⟨h1.1, h1.2, htot, hany⟩

theorem annihilatorValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.annihilatorValues o = KeywordAbility.annihilatorValues o.printed.keywords :=
  countedValues_lkiSnapshot .annihilator g o hlki

theorem hasAnnihilator_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasAnnihilator o = KeywordAbility.hasAnnihilator o.printed.keywords ∧
    g.annihilatorCount o = KeywordAbility.annihilatorCount o.printed.keywords ∧
    g.hasAnyAnnihilator o = KeywordAbility.hasAnyAnnihilator o.printed.keywords ∧
    g.annihilatorTotalCount o = KeywordAbility.annihilatorTotalCount o.printed.keywords := by
  have h1 := hasCounted_and_count_lkiSnapshot .annihilator g o hlki
  have htot : g.annihilatorTotalCount o = KeywordAbility.annihilatorTotalCount o.printed.keywords := by
    unfold annihilatorTotalCount currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
    simp only [hlki, ↓reduceIte, reduceCtorEq]
    exact resolveProtectionKeywords_annihilatorTotalCount o o.printed.keywords false
  have hany : g.hasAnyAnnihilator o = KeywordAbility.hasAnyAnnihilator o.printed.keywords := by
    apply Bool.eq_iff_iff.mpr
    unfold hasAnyAnnihilator
    rw [← KeywordAbility.annihilatorTotalCount_pos_iff, ← KeywordAbility.annihilatorTotalCount_pos_iff]
    exact htot ▸ Iff.rfl
  exact ⟨h1.1, h1.2, hany, htot⟩

theorem annihilatorValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.annihilatorValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.annihilatorValues eo.keywords :=
  countedValues_lkiEventObjectAsGameObject .annihilator rfl g eo

theorem hasAnnihilator_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasAnnihilator (lkiEventObjectAsGameObject eo) = KeywordAbility.hasAnnihilator eo.keywords ∧
    g.annihilatorCount (lkiEventObjectAsGameObject eo) = KeywordAbility.annihilatorCount eo.keywords ∧
    g.hasAnyAnnihilator (lkiEventObjectAsGameObject eo) = KeywordAbility.hasAnyAnnihilator eo.keywords ∧
    g.annihilatorTotalCount (lkiEventObjectAsGameObject eo) =
      KeywordAbility.annihilatorTotalCount eo.keywords := by
  have h1 := hasCounted_and_count_lkiEventObjectAsGameObject .annihilator rfl g eo
  have htot : g.annihilatorTotalCount (lkiEventObjectAsGameObject eo) =
      KeywordAbility.annihilatorTotalCount eo.keywords := by
    have hlki : (lkiEventObjectAsGameObject eo).isLkiSnapshot = true := rfl
    rw [(hasAnnihilator_and_count_lkiSnapshot g _ hlki).2.2.2]
    unfold lkiEventObjectAsGameObject
    dsimp only
    have hpush : ∀ ks, KeywordAbility.annihilatorTotalCount
        (if (decide (eo.toxic > 0) && KeywordAbility.toxicTotal ks == 0) = true
         then ks.push (.toxic eo.toxic) else ks) = KeywordAbility.annihilatorTotalCount ks := fun ks => by
      split
      · unfold KeywordAbility.annihilatorTotalCount
        rw [array_filter_size_push_an]; rfl
      · rfl
    split
    · have hch : KeywordAbility.annihilatorTotalCount #[Keyword.changeling] = 0 := rfl
      rw [hpush, KeywordAbility.annihilatorTotalCount_merge, hch, Nat.add_zero]
    · exact hpush eo.keywords
  have hany : g.hasAnyAnnihilator (lkiEventObjectAsGameObject eo) =
      KeywordAbility.hasAnyAnnihilator eo.keywords := by
    apply Bool.eq_iff_iff.mpr
    unfold hasAnyAnnihilator
    rw [← KeywordAbility.annihilatorTotalCount_pos_iff, ← KeywordAbility.annihilatorTotalCount_pos_iff]
    exact htot ▸ Iff.rfl
  exact ⟨h1.1, h1.2, hany, htot⟩

theorem mkLayer6InitState_masked_no_annihilator (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.annihilatorValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasAnnihilator
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.annihilatorCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    KeywordAbility.hasAnyAnnihilator
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.annihilatorTotalCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false := by
  have h1 := mkLayer6InitState_masked_no_counted .annihilator mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs
  have h4 : KeywordAbility.hasAnyAnnihilator
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
    unfold mkLayer6InitState
    simp only [↓reduceIte]
    split <;> simp [KeywordAbility.hasAnyAnnihilator, KeywordAbility.isAnnihilatorKw]
  have h5 : KeywordAbility.annihilatorTotalCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 := by
    unfold mkLayer6InitState
    simp only [↓reduceIte]
    split <;> simp [KeywordAbility.annihilatorTotalCount, KeywordAbility.isAnnihilatorKw]
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h4, h5, h1.2.2.2⟩

theorem mkLayer6InitState_faceUp_annihilator (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.annihilatorValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.annihilatorValues bc.keywords ∧
    KeywordAbility.annihilatorCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.annihilatorCount bc.keywords ∧
    KeywordAbility.hasAnnihilator
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasAnnihilator bc.keywords ∧
    KeywordAbility.annihilatorTotalCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.annihilatorTotalCount bc.keywords ∧
    KeywordAbility.hasAnyAnnihilator
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasAnyAnnihilator bc.keywords := by
  have h1 := mkLayer6InitState_faceUp_counted .annihilator mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs
  have htot : KeywordAbility.annihilatorTotalCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.annihilatorTotalCount bc.keywords := by
    unfold mkLayer6InitState
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (mode == .statics && !trackKw) = false := by
      cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [resolveProtectionKeywords_annihilatorTotalCount]
    split
    · rfl
    · exact KeywordAbility.annihilatorTotalCount_applyTextChanges oTcs bc.keywords
  have hany : KeywordAbility.hasAnyAnnihilator
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasAnyAnnihilator bc.keywords := by
    apply Bool.eq_iff_iff.mpr
    rw [← KeywordAbility.annihilatorTotalCount_pos_iff, ← KeywordAbility.annihilatorTotalCount_pos_iff,
      htot]
  exact ⟨h1.1, h1.2.1, h1.2.2, htot, hany⟩

theorem applyLayer6Removal_all_no_annihilator (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.annihilatorValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasAnnihilator (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.annihilatorCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    KeywordAbility.hasAnyAnnihilator (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.annihilatorTotalCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false := by
  have h1 := applyLayer6Removal_all_no_counted .annihilator trackKw isOnBf st
  exact ⟨h1.1, h1.2.1, h1.2.2.1,
    by simp [applyLayer6Removal, KeywordAbility.hasAnyAnnihilator],
    by simp [applyLayer6Removal, KeywordAbility.annihilatorTotalCount],
    h1.2.2.2.1, h1.2.2.2.2⟩

theorem applyLayer6Removal_loseIndestructible_preserves_annihilator (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.annihilatorValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.annihilatorValues st.kw ∧
    KeywordAbility.annihilatorTotalCount
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.annihilatorTotalCount st.kw := by
  refine ⟨applyLayer6Removal_loseIndestructible_preserves_counted .annihilator trackKw isOnBf st, ?_⟩
  unfold applyLayer6Removal
  dsimp only
  split
  · unfold KeywordAbility.annihilatorTotalCount
    rw [array_filter_size_eq_list_length_an, array_filter_size_eq_list_length_an, Array.toList_filter]
    suffices h : ∀ xs : List KeywordAbility,
        ((xs.filter (fun k => k != Keyword.indestructible)).filter
          KeywordAbility.isAnnihilatorKw).length =
        (xs.filter KeywordAbility.isAnnihilatorKw).length from h st.kw.toList
    intro xs
    induction xs with
    | nil => rfl
    | cons k rest ih =>
      simp only [List.filter_cons]
      cases han : KeywordAbility.isAnnihilatorKw k with
      | true =>
        have hne : (k != Keyword.indestructible) = true := by
          cases k with
          | counted ck n => cases ck <;> first | rfl | exact Bool.noConfusion han
          | annihilatorX _ => rfl
          | _ => exact Bool.noConfusion han
        simp only [hne, ↓reduceIte, List.filter_cons, han, List.length_cons]
        exact congrArg (· + 1) ih
      | false =>
        cases hne : (k != Keyword.indestructible) with
        | true =>
          simp only [↓reduceIte, List.filter_cons, han, Bool.false_eq_true]
          exact ih
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih
  · rfl

theorem applyLayer6Removal_loseKeywords_annihilatorValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.annihilatorValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.annihilatorValues st.kw).filter
        (fun n => !ks.contains (.counted .annihilator n)) :=
  applyLayer6Removal_loseKeywords_countedValues .annihilator isOnBf ks st

theorem applyLayer6Removal_loseKeywords_preserves_annihilator (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasAnnihilator ks = false) :
    KeywordAbility.annihilatorValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.annihilatorValues st.kw :=
  applyLayer6Removal_loseKeywords_preserves_counted .annihilator trackKw isOnBf ks st hno

theorem applyLayer6Removal_annihilatorCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.annihilatorCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.annihilatorCount st.kw :=
  applyLayer6Removal_countedCount_le .annihilator trackKw isOnBf rem st

theorem applyLayer6Removal_annihilatorTotalCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.annihilatorTotalCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.annihilatorTotalCount st.kw := by
  cases rem with
  | none => exact Nat.le_refl _
  | all => simp [applyLayer6Removal, KeywordAbility.annihilatorTotalCount]
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_filter_size_le_an st.kw _ KeywordAbility.isAnnihilatorKw
    · exact Nat.le_refl _
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_filter_size_le_an st.kw _ KeywordAbility.isAnnihilatorKw
    · exact Nat.le_refl _

theorem applyLayer6Entry_hasAnnihilator_of_addAnnihilator (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasAnnihilator e.addKw = true) :
    KeywordAbility.hasAnnihilator (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasCounted_of_addCounted .annihilator rfl mode isOnBf tsOf cur e hadd

theorem applyLayer6Entry_hasAnyAnnihilator_of_addAnyAnnihilator (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasAnyAnnihilator e.addKw = true) :
    KeywordAbility.hasAnyAnnihilator (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode <;> simp only [↓reduceIte] <;>
    exact (KeywordAbility.merge_hasAnyAnnihilator_iff _ _).mpr (Or.inr hadd)

theorem applyLayer6Entry_annihilator_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.annihilatorValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.annihilatorValues cur.kw ++ KeywordAbility.annihilatorValues e.addKw ∧
    KeywordAbility.annihilatorCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.annihilatorCount cur.kw + KeywordAbility.annihilatorCount e.addKw ∧
    KeywordAbility.annihilatorTotalCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.annihilatorTotalCount cur.kw + KeywordAbility.annihilatorTotalCount e.addKw := by
  have h1 := applyLayer6Entry_counted_of_no_removal .annihilator rfl mode isOnBf tsOf cur e hrem
  have htot : KeywordAbility.annihilatorTotalCount
      (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.annihilatorTotalCount cur.kw + KeywordAbility.annihilatorTotalCount e.addKw := by
    unfold applyLayer6Entry
    have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
    cases mode <;> simp only [hr, ↓reduceIte] <;>
      exact KeywordAbility.annihilatorTotalCount_merge cur.kw e.addKw
  exact ⟨h1.1, h1.2, htot⟩

theorem finalizeLayer6State_annihilatorCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.annihilatorCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.annihilatorCount st.kw :=
  finalizeLayer6State_countedCount_le .annihilator g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

theorem finalizeLayer6State_annihilatorTotalCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.annihilatorTotalCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.annihilatorTotalCount st.kw := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.annihilatorTotalCount st'.kw ≤
      KeywordAbility.annihilatorTotalCount st.kw := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_annihilatorTotalCount_le true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

/-- CR 702.86a: Every fixed `Annihilator n` surviving Layer 6 produces `annihilatorTrigger n` in
`finalizeLayer6State .full`. -/
theorem finalizeLayer6State_full_annihilator_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .annihilator n ∈ fin.kw →
      KeywordAbility.annihilatorTrigger n ∈ fin.triggers := by
  intro fin n hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.annihilatorTrigger n ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_annihilator_of_mem hmem
  exact Array.mem_append_left _ (Array.mem_append_right _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hkw))))

/-- CR 702.86a / CR 107.3: Every dynamic `Annihilator X` (`amount`) surviving Layer 6 produces
`annihilatorXTrigger amount` in `finalizeLayer6State .full`. -/
theorem finalizeLayer6State_full_annihilatorX_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ amount, KeywordAbility.annihilatorX amount ∈ fin.kw →
      KeywordAbility.annihilatorXTrigger amount ∈ fin.triggers := by
  intro fin amount hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.annihilatorXTrigger amount ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_annihilatorX_of_mem hmem
  exact Array.mem_append_left _ (Array.mem_append_right _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hkw))))

/-- CR 702.86a–b / CR 113.2c: Every annihilator instance (`Annihilator N` or `Annihilator X`)
surviving Layer 6 contributes at least one matching annihilator trigger in
`finalizeLayer6State .full`. -/
theorem finalizeLayer6State_full_annihilatorTriggers_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.annihilatorTotalCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isAnnihilatorTrigger).size := by
  intro fin
  change KeywordAbility.annihilatorTotalCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isAnnihilatorTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  repeat rw [array_filter_size_append_an]
  rw [expandedKeywordTriggers_filter_isAnnihilatorTrigger_size]
  omega

theorem evalLayer6Fast_hasAnnihilator_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAnnihilator (g.evalLayer6Fast o).kw =
      KeywordAbility.hasAnnihilator (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasAnnihilator (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_annihilatorValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.annihilatorValues (g.evalLayer6Fast o).kw =
      KeywordAbility.annihilatorValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.annihilatorValues (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_annihilatorCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.annihilatorCount (g.evalLayer6Fast o).kw =
      KeywordAbility.annihilatorCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.annihilatorCount (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_hasAnyAnnihilator_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAnyAnnihilator (g.evalLayer6Fast o).kw =
      KeywordAbility.hasAnyAnnihilator (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasAnyAnnihilator (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_annihilatorTotalCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.annihilatorTotalCount (g.evalLayer6Fast o).kw =
      KeywordAbility.annihilatorTotalCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.annihilatorTotalCount (g.evalLayer6Fast_kw o)

theorem triggeredAbilities_eq_evalLayer6_annihilator (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

theorem snapshot_hasAnnihilator_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasAnnihilator (g.snapshot o).keywords =
      KeywordAbility.hasAnnihilator (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasAnnihilator_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAnnihilator (g.snapshot o).keywords =
      KeywordAbility.hasAnnihilator (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasAnnihilator_eq_evalLayer6 g o

theorem snapshot_annihilatorValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.annihilatorValues (g.snapshot o).keywords =
      KeywordAbility.annihilatorValues (g.evalLayer6Fast o).kw := rfl

theorem snapshot_annihilatorValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.annihilatorValues (g.snapshot o).keywords =
      KeywordAbility.annihilatorValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_annihilatorValues_eq_evalLayer6 g o

theorem snapshot_annihilatorCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.annihilatorCount (g.snapshot o).keywords =
      KeywordAbility.annihilatorCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_annihilatorCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.annihilatorCount (g.snapshot o).keywords =
      KeywordAbility.annihilatorCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_annihilatorCount_eq_evalLayer6 g o

theorem snapshot_hasAnyAnnihilator_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasAnyAnnihilator (g.snapshot o).keywords =
      KeywordAbility.hasAnyAnnihilator (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasAnyAnnihilator_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAnyAnnihilator (g.snapshot o).keywords =
      KeywordAbility.hasAnyAnnihilator (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasAnyAnnihilator_eq_evalLayer6 g o

theorem snapshot_annihilatorTotalCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.annihilatorTotalCount (g.snapshot o).keywords =
      KeywordAbility.annihilatorTotalCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_annihilatorTotalCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.annihilatorTotalCount (g.snapshot o).keywords =
      KeywordAbility.annihilatorTotalCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_annihilatorTotalCount_eq_evalLayer6 g o

theorem snapshot_triggeredAbilities_eq_evalLayer6_annihilator (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
