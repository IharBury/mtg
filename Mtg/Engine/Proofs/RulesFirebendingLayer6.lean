import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.189 Firebending AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesFirebendingLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.189 (Firebending)** (subrules **CR 702.189a–b** on the 6 November 2026
Comprehensive Rules, completely off `Mtg.Engine.Game`, `Mtg.Engine.OracleParser`, and
`Mtg.Engine.CardPrint`):

- **CR 702.189a / CR 107.3 / CR 605.1b / CR 612.2 / CR 613.1c** (AST for both fixed `Firebending N`
  via `CountedKeyword.firebending` / `Keyword.firebending n` and dynamic `Firebending X` via
  `Keyword.firebendingX amount`, canonical Oracle name `"firebending"` and `ParamKeywordTag`
  parsing across lowercase/title forms, `KeywordTag` matching and exact `hasTag` equivalence with
  `hasAnyFirebending` across both `Firebending N` and `Firebending X`, exact
  `KeywordAbility.expand` producing `firebendingTrigger n` and `firebendingXTrigger amount` with
  zero static/activated/special-action/additional-cost/alternative-cost/spell-instruction
  expansions, `usesLookBack = false` per CR 603.10, `isAttackTrigger = true` per CR 508.3a /
  603.2d, `activeZones = #[.battlefield]` per CR 113.6, `interveningIf? = none` per CR 603.4,
  `effect.targets = .none` per CR 115.10a, `grouping = .perOccurrence` per CR 603.2c,
  `limit = .unlimited`, `isManaAbility = false` per CR 605.1b, `dontLoseUntilEndOfCombat = true`
  per CR 702.189a, `isFirebending = true` per CR 702.189b, and Layer-3 text-change invariance of
  `Keyword.firebending n`, `firebendingValues`, `firebendingCount`, `firebendingXCount`,
  `firebendingTotalCount`, and `hasAnyFirebending` alongside recursive `ValueExpr` text-change
  preservation on `Keyword.firebendingX amount`)
- **CR 113.2c / CR 702.189a** (cumulative multiplicity across multiple `Firebending N` and
  `Firebending X` instances: `isCumulative = true`, `KeywordAbility.add`/`merge`/`mergeAll`
  preserving every instance additively, `KeywordAbility.expandAll` emitting one trigger per
  instance, and exact `expandedKeywordTriggers` bijection with `firebendingTotalCount` across
  arbitrary keyword arrays)
- **CR 122.1b** (absence of firebending keyword counters:
  `CounterKind.grantedKeyword?_ne_firebending`, `CounterKind.grantedKeyword?_ne_firebendingX`,
  `keywordCounterAbilities_firebendingValues_empty`, `keywordCounterAbilities_hasAnyFirebending_false`,
  and `keywordCounterAbilities_firebendingTotalCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.189a / 708.2a**
  (CR 113.6 default battlefield-only grant filtering in `keywordFunctionsInZone`—consulted by
  `extractNonBattlefieldSelfL6` for off-battlefield `Max speed` self-grants under CR 702.178b—
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots &
  `lkiEventObjectAsGameObject`, `mkLayer6InitState` face-down/stripped masking and face-up
  multiplicity preservation, `applyLayer6Removal` across `.all`, `.loseIndestructible`, and
  selective `.loseKeywords`, `applyLayer6Entry` cumulative addition, `finalizeLayer6State`
  CR 101.2 `cantHaveKeywords` bounds and `.full`-mode trigger preservation for both
  `Firebending N` and `Firebending X`, `evalLayer6Fast` vs. `evalLayer6` agreement, and
  `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesFirebending`, which adds CR 702.189a–b runtime attack
trigger matching, CR 603.2d trigger doubling, CR 800.4d departed-controller suppression,
`evalManaSpec` / `execPlayer` / `execAddManaLoop` / `addManaUnits` resolution for both
`Firebending N` (including `N = 0`) and `Firebending X` (including CR 107.1b negative clamping and
CR 608.2h LKI power fallback), CR 113.7a / 400.7 source independence, CR 810.5 Two-Headed Giant
per-player mana pool isolation, CR 106.4 / 500.5 / 500.5a / 703.4q / 725.1–725.2 mana retention
across combat steps vs. emptying at end of combat / non-combat steps / early turn or phase ends,
and CR 702.189b `PlayerEvent.bent .firebend` watcher triggers (`TriggerPattern.bend`) and turn
history (`TurnHistoryPred.bent .firebend`).
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Firebending n` keyword ability (CR 702.189a). -/
def firebending (n : Nat) : KeywordAbility := .counted .firebending n

/-- Canonical `Firebending X` keyword ability parameterized by `amount` (CR 702.189a / CR 107.3). -/
def firebendingX (amount : ValueExpr) : KeywordAbility := .firebendingX amount

end Keyword

namespace KeywordAbility

/-- The CR 702.189a–b mana-production specification for fixed `Firebending n`:
`N {R}` retained until end of combat (`dontLoseUntilEndOfCombat := true`) and flagged as
firebending (`isFirebending := true`). -/
def firebendingManaSpec (n : Nat) : ManaProductionSpec :=
  { spec := .fixed (Array.replicate n (.colored .red))
    dontLoseUntilEndOfCombat := true
    isFirebending := true }

/-- The CR 702.189a–b mana-production specification for dynamic `Firebending X` (`amount`):
`X {R}` retained until end of combat (`dontLoseUntilEndOfCombat := true`) and flagged as
firebending (`isFirebending := true`). -/
def firebendingXManaSpec (amount : ValueExpr) : ManaProductionSpec :=
  { spec := .sequence #[(.colored .red, amount)]
    dontLoseUntilEndOfCombat := true
    isFirebending := true }

/-- The CR 702.189a triggered ability expanded from `Firebending n`:
`"Whenever this creature attacks, add N {R}. Until end of combat, you don't lose this mana as
steps and phases end."` -/
def firebendingTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .attacks (.sameAs .this)
    effect := { body := .player (.addMana .you (firebendingManaSpec n)) } }

/-- The CR 702.189a / CR 107.3 triggered ability expanded from `Firebending X` (`amount`):
`"Whenever this creature attacks, add X {R}. Until end of combat, you don't lose this mana as
steps and phases end."` -/
def firebendingXTrigger (amount : ValueExpr) : TriggeredAbility :=
  { word := .whenever
    pattern := .attacks (.sameAs .this)
    effect := { body := .player (.addMana .you (firebendingXManaSpec amount)) } }

/-- True when `k` is a dynamic `Firebending X` keyword ability (CR 702.189a / CR 107.3). -/
def isFirebendingXKw : KeywordAbility → Bool
  | .firebendingX _ => true
  | _ => false

/-- True when `k` is any firebending keyword ability (`Firebending N` or `Firebending X`,
CR 702.189a). -/
def isFirebendingKw : KeywordAbility → Bool
  | .counted .firebending _ => true
  | .firebendingX _ => true
  | _ => false

/-- True when `ks` contains any fixed `Firebending N` keyword ability (CR 702.189a). -/
def hasFirebending (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasCounted .firebending ks

/-- Individual `N` values for each fixed `.counted .firebending n` instance in `ks`, preserving
order and multiplicity (CR 702.189a / CR 113.2c). -/
def firebendingValues (ks : Array KeywordAbility) : Array Nat :=
  KeywordAbility.countedValues .firebending ks

/-- Number of fixed `Firebending N` instances in `ks` (CR 113.2c). -/
def firebendingCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .firebending ks

/-- Number of dynamic `Firebending X` instances in `ks` (CR 113.2c). -/
def firebendingXCount (ks : Array KeywordAbility) : Nat :=
  (ks.filter isFirebendingXKw).size

/-- True when `ks` contains any firebending keyword ability (`Firebending N` or `Firebending X`,
CR 702.189a). -/
def hasAnyFirebending (ks : Array KeywordAbility) : Bool :=
  ks.any isFirebendingKw

/-- Total number of firebending instances (`Firebending N` plus `Firebending X`) in `ks`
(CR 113.2c: each triggers separately). -/
def firebendingTotalCount (ks : Array KeywordAbility) : Nat :=
  (ks.filter isFirebendingKw).size

/-- Recognizer matching exclusively expanded CR 702.189a firebending triggered abilities
(`firebendingTrigger n` and `firebendingXTrigger amount`). -/
def isFirebendingTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever, .attacks (.sameAs .this), .perOccurrence, none,
    [.battlefield], .unlimited, [], [],
    .player (.addMana .you mp) =>
    mp.restriction.isNone && mp.riders.isEmpty && mp.damageYou == 0 &&
      !mp.dontLoseUntilEot && mp.dontLoseUntilEndOfCombat && mp.isFirebending
  | _, _, _, _, _, _, _, _, _ => false

end KeywordAbility

namespace Game

/-- True when `o` currently has any fixed `Firebending N` keyword ability in Layer 6
(CR 702.189a). -/
def hasFirebending (g : Game) (o : GameObject) : Bool :=
  g.hasCounted .firebending o

/-- Individual values for each fixed `.counted .firebending n` instance currently on `o` in Layer 6,
preserving order and multiplicity (CR 702.189a / CR 113.2c). -/
def firebendingValues (g : Game) (o : GameObject) : Array Nat :=
  g.countedValues .firebending o

/-- Number of fixed `Firebending N` instances currently on `o` in Layer 6 (CR 113.2c). -/
def firebendingCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .firebending o

/-- Number of dynamic `Firebending X` instances currently on `o` in Layer 6 (CR 113.2c). -/
def firebendingXCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.firebendingXCount (g.currentKeywords o)

/-- True when `o` currently has any firebending keyword ability (`Firebending N` or `Firebending X`)
in Layer 6 (CR 702.189a). -/
def hasAnyFirebending (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasAnyFirebending (g.currentKeywords o)

/-- Total number of firebending instances (`Firebending N` plus `Firebending X`) currently on `o`
in Layer 6 (CR 113.2c). -/
def firebendingTotalCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.firebendingTotalCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `isFirebendingKw` / `isFirebendingXKw` -/

private theorem array_filter_size_eq_list_length_fb {α : Type} (xs : Array α) (p : α → Bool) :
    (xs.filter p).size = (xs.toList.filter p).length := by
  have h := @Array.size_eq_length_toList α (xs.filter p)
  rw [h, Array.toList_filter]

private theorem array_filter_size_push_fb {α : Type} (xs : Array α) (x : α) (p : α → Bool) :
    ((xs.push x).filter p).size = (xs.filter p).size + (if p x then 1 else 0) := by
  rw [array_filter_size_eq_list_length_fb, array_filter_size_eq_list_length_fb,
    Array.toList_push, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  cases p x <;> simp

private theorem array_filter_size_append_fb {α : Type} (a b : Array α) (p : α → Bool) :
    ((a ++ b).filter p).size = (a.filter p).size + (b.filter p).size := by
  rw [array_filter_size_eq_list_length_fb, array_filter_size_eq_list_length_fb,
    array_filter_size_eq_list_length_fb, Array.toList_append, List.filter_append, List.length_append]

private theorem list_filter_length_le_fb {α : Type} (xs : List α) (p q : α → Bool) :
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

private theorem array_filter_filter_size_le_fb {α : Type} (xs : Array α) (p q : α → Bool) :
    ((xs.filter p).filter q).size ≤ (xs.filter q).size := by
  rw [array_filter_size_eq_list_length_fb, array_filter_size_eq_list_length_fb, Array.toList_filter]
  exact list_filter_length_le_fb xs.toList p q

private theorem list_filter_length_pos_iff_any_fb {α : Type} (xs : List α) (p : α → Bool) :
    0 < (xs.filter p).length ↔ xs.any p = true := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons, List.any_cons]
    cases hp : p x with
    | true => simp
    | false => simp [ih]

private theorem list_filter_disjoint_add_fb {α : Type} (xs : List α) (p q : α → Bool)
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

private theorem isFirebendingKw_eq_or (k : KeywordAbility) :
    KeywordAbility.isFirebendingKw k =
      ((KeywordAbility.countedVal? .firebending k).isSome || KeywordAbility.isFirebendingXKw k) := by
  cases k with
  | counted ck n => cases ck <;> rfl
  | firebendingX _ => rfl
  | _ => rfl

/-! ### 1. CR 702.189a / CR 107.3 / CR 605.1b / CR 612.2 / CR 613.1c — AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace CountedKeyword

/-- CR 702.189a: Canonical Oracle text name of `CountedKeyword.firebending`. -/
theorem firebending_oracleName : CountedKeyword.firebending.oracleName = "firebending" := rfl

/-- CR 702.189a: `CountedKeyword.firebending` belongs to `CountedKeyword.all`. -/
theorem firebending_mem_all : CountedKeyword.firebending ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .firebending

/-- CR 702.189a: `CountedKeyword.ofOracle?` parses `"firebending"` to `some .firebending`. -/
theorem firebending_ofOracle? : CountedKeyword.ofOracle? "firebending" = some .firebending := rfl

/-- CR 113.2c / CR 702.189a: Multiple instances of firebending on the same creature trigger
separately (`CountedKeyword.isCumulative = true`). -/
theorem firebending_isCumulative : CountedKeyword.firebending.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.189a: Canonical Oracle text name of `ParamKeywordTag.counted .firebending`. -/
theorem counted_firebending_oracleName :
    (ParamKeywordTag.counted .firebending).oracleName = "firebending" := rfl

/-- CR 702.189a: `ParamKeywordTag.ofOracle?` parses `"firebending"` to `some (.counted .firebending)`. -/
theorem counted_firebending_ofOracle? :
    ParamKeywordTag.ofOracle? "firebending" = some (.counted .firebending) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "firebending".trimAscii.copy = "firebending" :=
    trimAscii_copy_eq_self_of_no_ws "firebending" (by decide)
  have hlow : "firebending".map Char.toLower = "firebending" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.189a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Firebending"` to
`some (.counted .firebending)`. -/
theorem counted_firebending_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Firebending" = some (.counted .firebending) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Firebending".trimAscii.copy = "Firebending" :=
    trimAscii_copy_eq_self_of_no_ws "Firebending" (by decide)
  have hlow : "Firebending".map Char.toLower = "firebending" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.189a: Layer-3 text changes leave `CountedKeyword.firebending` unchanged. -/
theorem applyTextChanges_countedKeyword_firebending (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.firebending = CountedKeyword.firebending := rfl

/-- CR 612.2 / 613.1c / 702.189a: Layer-3 text changes leave fixed `Firebending n` unchanged. -/
theorem applyTextChanges_firebending (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .firebending n) =
      KeywordAbility.counted .firebending n :=
  applyTextChanges_counted .firebending tcs n

/-- CR 612.2 / 613.1c / 702.189a: Empty text changes leave `Firebending X` (`amount`) unchanged. -/
theorem applyTextChanges_firebendingX_empty (amount : ValueExpr) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.firebendingX amount) =
      KeywordAbility.firebendingX amount := rfl

/-- CR 612.2 / 613.1c / 702.189a: Layer-3 text changes preserve the `KeywordAbility.firebendingX`
constructor and recursively transform its embedded `amount` expression. -/
theorem applyTextChanges_firebendingX (tcs : Array TextChange) (amount : ValueExpr) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.firebendingX amount) =
      KeywordAbility.firebendingX (HasTextChange.applyTextChanges tcs amount) := by
  cases hemp : tcs.isEmpty with
  | true =>
    have h0 : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst h0
    rfl
  | false =>
    change (if tcs.isEmpty then KeywordAbility.firebendingX amount
            else KeywordAbility.firebendingX (HasTextChange.applyTextChanges tcs amount)) = _
    simp [hemp]

/-- CR 612.2 / 613.1c / 702.189a: Layer-3 text changes preserve `isFirebendingXKw` on every
keyword ability. -/
theorem isFirebendingXKw_applyTextChanges (tcs : Array TextChange) (k : KeywordAbility) :
    KeywordAbility.isFirebendingXKw (HasTextChange.applyTextChanges tcs k) =
      KeywordAbility.isFirebendingXKw k := by
  cases hemp : tcs.isEmpty with
  | true =>
    have h0 : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst h0
    cases k <;> rfl
  | false =>
    cases k <;> (
      change KeywordAbility.isFirebendingXKw (if tcs.isEmpty then _ else _) = _
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl)

/-- CR 612.2 / 613.1c / 702.189a: Layer-3 text changes preserve `isFirebendingKw` on every
keyword ability. -/
theorem isFirebendingKw_applyTextChanges (tcs : Array TextChange) (k : KeywordAbility) :
    KeywordAbility.isFirebendingKw (HasTextChange.applyTextChanges tcs k) =
      KeywordAbility.isFirebendingKw k := by
  cases hemp : tcs.isEmpty with
  | true =>
    have h0 : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst h0
    cases k <;> rfl
  | false =>
    cases k with
    | counted ck n =>
      rw [applyTextChanges_counted ck tcs n]
    | firebendingX amt =>
      rw [applyTextChanges_firebendingX tcs amt]
      rfl
    | _ =>
      change KeywordAbility.isFirebendingKw (if tcs.isEmpty then _ else _) = _
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- CR 612.2 / 613.1c / 702.189a: Empty text changes leave `firebendingTrigger n` unchanged. -/
theorem applyTextChanges_empty_firebendingTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.firebendingTrigger n) =
      KeywordAbility.firebendingTrigger n := rfl

/-- CR 612.2 / 613.1c / 702.189a: Empty text changes leave `firebendingXTrigger amount` unchanged. -/
theorem applyTextChanges_empty_firebendingXTrigger (amount : ValueExpr) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.firebendingXTrigger amount) =
      KeywordAbility.firebendingXTrigger amount := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 113.2c / CR 702.189a: Fixed `Firebending n` is cumulative. -/
theorem firebending_isCumulative (n : Nat) :
    (KeywordAbility.counted .firebending n).isCumulative = true := rfl

/-- CR 113.2c / CR 702.189a: Dynamic `Firebending X` is cumulative. -/
theorem firebendingX_isCumulative (amount : ValueExpr) :
    (KeywordAbility.firebendingX amount).isCumulative = true := rfl

/-- CR 702.189a: `Firebending n` matches `.param (.counted .firebending)`. -/
theorem matchesTag_firebending (n : Nat) :
    (KeywordAbility.counted .firebending n).matchesTag (.param (.counted .firebending)) = true := rfl

/-- CR 702.189a: `Firebending X` matches `.param (.counted .firebending)`. -/
theorem matchesTag_firebendingX (amount : ValueExpr) :
    (KeywordAbility.firebendingX amount).matchesTag (.param (.counted .firebending)) = true := rfl

/-- CR 702.189a: `Firebending n` never matches any simple keyword tag. -/
theorem matchesTag_firebending_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .firebending n).matchesTag (.simple sk) = false := rfl

/-- CR 702.189a: `Firebending X` never matches any simple keyword tag. -/
theorem matchesTag_firebendingX_simple_false (amount : ValueExpr) (sk : SimpleKeyword) :
    (KeywordAbility.firebendingX amount).matchesTag (.simple sk) = false := rfl

/-- CR 702.189a: `Firebending n` matches `.param pt` iff `pt = .counted .firebending`. -/
theorem matchesTag_firebending_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .firebending n).matchesTag (.param pt) = true ↔
      pt = .counted .firebending :=
  matchesTag_counted_param_iff .firebending n pt

/-- CR 702.189a: `Firebending X` matches `.param pt` iff `pt = .counted .firebending`. -/
theorem matchesTag_firebendingX_param_iff (amount : ValueExpr) (pt : ParamKeywordTag) :
    (KeywordAbility.firebendingX amount).matchesTag (.param pt) = true ↔
      pt = .counted .firebending := by
  cases pt with
  | counted ck =>
    cases ck with
    | firebending => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.189a: A `KeywordAbility` matches `.param (.counted .firebending)` iff it is either a
fixed `Firebending n` or a dynamic `Firebending X`. -/
theorem matchesTag_eq_param_firebending_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .firebending)) = true ↔
      (∃ n, kw = .counted .firebending n) ∨ (∃ amount, kw = .firebendingX amount) := by
  cases kw with
  | counted ck n =>
    cases ck with
    | firebending => exact ⟨fun _ => Or.inl ⟨n, rfl⟩, fun _ => rfl⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact nomatch h⟩
  | firebendingX amount =>
    exact ⟨fun _ => Or.inr ⟨amount, rfl⟩, fun _ => rfl⟩
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk <;> exact ⟨fun h => Bool.noConfusion h, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact nomatch h⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact nomatch h⟩

/-- CR 702.189a: `matchesTag (.param (.counted .firebending))` agrees identically with
`isFirebendingKw`. -/
theorem matchesTag_param_firebending_eq_isFirebendingKw (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .firebending)) = isFirebendingKw kw := by
  apply Bool.eq_iff_iff.mpr
  rw [matchesTag_eq_param_firebending_iff]
  cases kw with
  | counted ck n =>
    cases ck with
    | firebending => simp [isFirebendingKw]
    | _ => simp [isFirebendingKw]
  | firebendingX amount => simp [isFirebendingKw]
  | _ => simp [isFirebendingKw]

/-- CR 702.189a: `KeywordAbility.hasTag ks (.param (.counted .firebending))` agrees identically
with `KeywordAbility.hasAnyFirebending ks` (covering both `Firebending N` and `Firebending X`). -/
theorem hasTag_firebending_eq_hasAnyFirebending (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .firebending)) =
      KeywordAbility.hasAnyFirebending ks := by
  unfold KeywordAbility.hasTag KeywordAbility.hasAnyFirebending
  congr 1
  funext k
  exact matchesTag_param_firebending_eq_isFirebendingKw k

/-- CR 702.189a: `KeywordAbility.expand (.counted .firebending n)` produces exclusively the single
attack triggered ability `firebendingTrigger n` and no static/activated/special-action/cost/spell
expansions. -/
theorem expand_firebending_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .firebending n)).triggeredAbilities = #[firebendingTrigger n] ∧
    (KeywordAbility.expand (.counted .firebending n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .firebending n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .firebending n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .firebending n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .firebending n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .firebending n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.189a / CR 107.3: `KeywordAbility.expand (.firebendingX amount)` produces exclusively the
single attack triggered ability `firebendingXTrigger amount` and no
static/activated/special-action/cost/spell expansions. -/
theorem expand_firebendingX_triggered (amount : ValueExpr) :
    (KeywordAbility.expand (.firebendingX amount)).triggeredAbilities = #[firebendingXTrigger amount] ∧
    (KeywordAbility.expand (.firebendingX amount)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.firebendingX amount)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.firebendingX amount)).specialActions = #[] ∧
    (KeywordAbility.expand (.firebendingX amount)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.firebendingX amount)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.firebendingX amount)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.189a / CR 508.3a / CR 603.10: `firebendingTrigger n` is a non-look-back attack trigger. -/
theorem expand_firebending_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .firebending n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, true)] := by
  rw [(expand_firebending_triggered n).1]
  simp [firebendingTrigger, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

/-- CR 702.189a / CR 508.3a / CR 603.10: `firebendingXTrigger amount` is a non-look-back attack
trigger. -/
theorem expand_firebendingX_pattern_flags (amount : ValueExpr) :
    ((KeywordAbility.expand (.firebendingX amount)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, true)] := by
  rw [(expand_firebendingX_triggered amount).1]
  simp [firebendingXTrigger, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

/-- CR 702.189a–b / CR 113.6 / CR 115.10a / CR 603.2c / CR 603.4 / CR 605.1b: Complete field
characterization of `firebendingTrigger n` (unconditional, non-targeting, battlefield-only,
non-mana-ability using the stack, adding `n {R}` retained until end of combat, and flagged
`isFirebending := true`). -/
theorem firebendingTrigger_fields (n : Nat) :
    (firebendingTrigger n).word = .whenever ∧
    (firebendingTrigger n).pattern = .attacks (.sameAs .this) ∧
    (firebendingTrigger n).grouping = .perOccurrence ∧
    (firebendingTrigger n).interveningIf? = none ∧
    (firebendingTrigger n).activeZones = #[.battlefield] ∧
    (firebendingTrigger n).limit = .unlimited ∧
    (firebendingTrigger n).effect.targets = .none ∧
    (firebendingTrigger n).effect.body = .player (.addMana .you (firebendingManaSpec n)) ∧
    (firebendingManaSpec n).dontLoseUntilEndOfCombat = true ∧
    (firebendingManaSpec n).dontLoseUntilEot = false ∧
    (firebendingManaSpec n).isFirebending = true ∧
    (firebendingManaSpec n).restriction = none ∧
    (firebendingManaSpec n).riders = #[] ∧
    (firebendingManaSpec n).damageYou = 0 ∧
    (firebendingTrigger n).onceEachTurn = false ∧
    (firebendingTrigger n).onceEver = false ∧
    (firebendingTrigger n).optionalOnceEachTurn = false ∧
    (firebendingTrigger n).isManaAbility = false ∧
    (firebendingTrigger n).isManaSpentCastScry = false := by
  have hmana : (firebendingTrigger n).isManaAbility = false := by
    simp [firebendingTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- CR 702.189a–b / CR 107.3 / CR 113.6 / CR 115.10a / CR 603.2c / CR 603.4 / CR 605.1b: Complete
field characterization of `firebendingXTrigger amount` (unconditional, non-targeting,
battlefield-only, non-mana-ability using the stack, adding `amount {R}` retained until end of
combat, and flagged `isFirebending := true`). -/
theorem firebendingXTrigger_fields (amount : ValueExpr) :
    (firebendingXTrigger amount).word = .whenever ∧
    (firebendingXTrigger amount).pattern = .attacks (.sameAs .this) ∧
    (firebendingXTrigger amount).grouping = .perOccurrence ∧
    (firebendingXTrigger amount).interveningIf? = none ∧
    (firebendingXTrigger amount).activeZones = #[.battlefield] ∧
    (firebendingXTrigger amount).limit = .unlimited ∧
    (firebendingXTrigger amount).effect.targets = .none ∧
    (firebendingXTrigger amount).effect.body = .player (.addMana .you (firebendingXManaSpec amount)) ∧
    (firebendingXManaSpec amount).dontLoseUntilEndOfCombat = true ∧
    (firebendingXManaSpec amount).dontLoseUntilEot = false ∧
    (firebendingXManaSpec amount).isFirebending = true ∧
    (firebendingXManaSpec amount).restriction = none ∧
    (firebendingXManaSpec amount).riders = #[] ∧
    (firebendingXManaSpec amount).damageYou = 0 ∧
    (firebendingXTrigger amount).onceEachTurn = false ∧
    (firebendingXTrigger amount).onceEver = false ∧
    (firebendingXTrigger amount).optionalOnceEachTurn = false ∧
    (firebendingXTrigger amount).isManaAbility = false ∧
    (firebendingXTrigger amount).isManaSpentCastScry = false := by
  have hmana : (firebendingXTrigger amount).isManaAbility = false := by
    simp [firebendingXTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

theorem isFirebendingTrigger_firebendingTrigger (n : Nat) :
    isFirebendingTrigger (firebendingTrigger n) = true := rfl

theorem isFirebendingTrigger_firebendingXTrigger (amount : ValueExpr) :
    isFirebendingTrigger (firebendingXTrigger amount) = true := rfl

theorem firebendingValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.firebendingValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.firebendingValues ks :=
  countedValues_applyTextChanges .firebending tcs ks

theorem firebendingCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.firebendingCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.firebendingCount ks :=
  countedCount_applyTextChanges .firebending tcs ks

theorem hasFirebending_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasFirebending (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasFirebending ks :=
  hasCounted_applyTextChanges .firebending tcs ks

theorem firebendingXCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.firebendingXCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.firebendingXCount ks := by
  change KeywordAbility.firebendingXCount
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · unfold firebendingXCount
    rw [array_filter_size_eq_list_length_fb, array_filter_size_eq_list_length_fb,
      Array.toList_map, List.filter_map, List.length_map]
    congr 1
    have hcomp : isFirebendingXKw ∘ HasTextChange.applyTextChanges tcs = isFirebendingXKw := by
      funext k
      exact HasTextChange.isFirebendingXKw_applyTextChanges tcs k
    rw [hcomp]

theorem firebendingTotalCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.firebendingTotalCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.firebendingTotalCount ks := by
  change KeywordAbility.firebendingTotalCount
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · unfold firebendingTotalCount
    rw [array_filter_size_eq_list_length_fb, array_filter_size_eq_list_length_fb,
      Array.toList_map, List.filter_map, List.length_map]
    congr 1
    have hcomp : isFirebendingKw ∘ HasTextChange.applyTextChanges tcs = isFirebendingKw := by
      funext k
      exact HasTextChange.isFirebendingKw_applyTextChanges tcs k
    rw [hcomp]

theorem hasAnyFirebending_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasAnyFirebending (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasAnyFirebending ks := by
  change KeywordAbility.hasAnyFirebending
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · unfold hasAnyFirebending
    rw [← Array.any_toList, ← Array.any_toList, Array.toList_map, List.any_map]
    have hcomp : isFirebendingKw ∘ HasTextChange.applyTextChanges tcs = isFirebendingKw := by
      funext k
      exact HasTextChange.isFirebendingKw_applyTextChanges tcs k
    rw [hcomp]

/-! ### 2. CR 113.2c / CR 702.189a — Cumulativity & Multiplicity Preservation -/

theorem firebendingCount_eq_firebendingValues_size (ks : Array KeywordAbility) :
    KeywordAbility.firebendingCount ks = (KeywordAbility.firebendingValues ks).size :=
  countedCount_eq_countedValues_size .firebending ks

theorem hasFirebending_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasFirebending ks = true ↔ ∃ n, KeywordAbility.counted .firebending n ∈ ks :=
  hasCounted_iff_exists_mem .firebending ks

theorem firebendingCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.firebendingCount ks ↔ KeywordAbility.hasFirebending ks = true :=
  countedCount_pos_iff .firebending ks

theorem firebendingTotalCount_eq_add (ks : Array KeywordAbility) :
    KeywordAbility.firebendingTotalCount ks =
      KeywordAbility.firebendingCount ks + KeywordAbility.firebendingXCount ks := by
  have hcnt : KeywordAbility.firebendingCount ks =
      (ks.toList.filter (fun k => (countedVal? .firebending k).isSome)).length := by
    rw [firebendingCount_eq_firebendingValues_size, firebendingValues,
      Array.size_eq_length_toList, countedValues_eq_toList_filterMap]
    induction ks.toList with
    | nil => rfl
    | cons k rest ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      cases hval : countedVal? .firebending k with
      | none => simp [ih]
      | some n => simp [ih]
  unfold firebendingTotalCount firebendingXCount
  rw [array_filter_size_eq_list_length_fb, array_filter_size_eq_list_length_fb, hcnt]
  have hfn : isFirebendingKw =
      (fun k => (countedVal? .firebending k).isSome || isFirebendingXKw k) :=
    funext isFirebendingKw_eq_or
  rw [hfn, list_filter_disjoint_add_fb]
  intro k
  cases k with
  | counted ck n => cases ck <;> rfl
  | firebendingX _ => rfl
  | _ => rfl

theorem firebendingTotalCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.firebendingTotalCount ks ↔ KeywordAbility.hasAnyFirebending ks = true := by
  unfold firebendingTotalCount hasAnyFirebending
  rw [array_filter_size_eq_list_length_fb, ← Array.any_toList]
  exact list_filter_length_pos_iff_any_fb ks.toList isFirebendingKw

theorem hasAnyFirebending_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasAnyFirebending ks = true ↔
      (∃ n, KeywordAbility.counted .firebending n ∈ ks) ∨
      (∃ amount, KeywordAbility.firebendingX amount ∈ ks) := by
  unfold hasAnyFirebending
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, his⟩
    have hmem : k ∈ ks := Array.mem_toList_iff.mp hk
    cases k with
    | counted ck n =>
      cases ck with
      | firebending => exact Or.inl ⟨n, hmem⟩
      | _ => exact Bool.noConfusion his
    | firebendingX amount => exact Or.inr ⟨amount, hmem⟩
    | _ => exact Bool.noConfusion his
  · rintro (⟨n, hmem⟩ | ⟨amount, hmem⟩)
    · exact ⟨.counted .firebending n, Array.mem_toList_iff.mpr hmem, rfl⟩
    · exact ⟨.firebendingX amount, Array.mem_toList_iff.mpr hmem, rfl⟩

theorem add_firebending (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .firebending n) = ks.push (.counted .firebending n) :=
  add_counted .firebending rfl ks n

theorem add_firebendingX (ks : Array KeywordAbility) (amount : ValueExpr) :
    KeywordAbility.add ks (.firebendingX amount) = ks.push (.firebendingX amount) := by
  unfold KeywordAbility.add
  simp only [KeywordAbility.isCumulative, Bool.true_or, ↓reduceIte]

theorem firebendingValues_add_firebending (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.firebendingValues (KeywordAbility.add ks (.counted .firebending n)) =
      (KeywordAbility.firebendingValues ks).push n :=
  countedValues_add_counted .firebending rfl ks n

theorem firebendingValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.firebendingValues (KeywordAbility.add ks k) =
      match k with
      | .counted .firebending n => (KeywordAbility.firebendingValues ks).push n
      | _ => KeywordAbility.firebendingValues ks := by
  change KeywordAbility.countedValues .firebending (KeywordAbility.add ks k) = _
  rw [countedValues_add .firebending rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem firebendingCount_add_firebending (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.firebendingCount (KeywordAbility.add ks (.counted .firebending n)) =
      KeywordAbility.firebendingCount ks + 1 :=
  countedCount_add_counted .firebending rfl ks n

theorem firebendingCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.firebendingCount (KeywordAbility.add ks k) =
      KeywordAbility.firebendingCount ks + match k with | .counted .firebending _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .firebending (KeywordAbility.add ks k) = _
  rw [countedCount_add .firebending rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem firebendingTotalCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.firebendingTotalCount (KeywordAbility.add ks k) =
      KeywordAbility.firebendingTotalCount ks + (if isFirebendingKw k then 1 else 0) := by
  cases his : isFirebendingKw k with
  | true =>
    have hcum : k.isCumulative = true := by
      cases k with
      | counted ck n => cases ck <;> first | rfl | exact Bool.noConfusion his
      | firebendingX _ => rfl
      | _ => exact Bool.noConfusion his
    unfold KeywordAbility.add firebendingTotalCount
    simp only [hcum, Bool.true_or, ↓reduceIte]
    rw [array_filter_size_push_fb, his]
    rfl
  | false =>
    unfold KeywordAbility.add firebendingTotalCount
    split
    · rw [array_filter_size_push_fb, his]
    · simp

theorem firebendingTotalCount_add_firebending (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.firebendingTotalCount (KeywordAbility.add ks (.counted .firebending n)) =
      KeywordAbility.firebendingTotalCount ks + 1 :=
  firebendingTotalCount_add ks (.counted .firebending n)

theorem firebendingTotalCount_add_firebendingX (ks : Array KeywordAbility) (amount : ValueExpr) :
    KeywordAbility.firebendingTotalCount (KeywordAbility.add ks (.firebendingX amount)) =
      KeywordAbility.firebendingTotalCount ks + 1 :=
  firebendingTotalCount_add ks (.firebendingX amount)

theorem merge_firebending_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .firebending n] #[.counted .firebending m] =
      #[.counted .firebending n, .counted .firebending m] :=
  merge_counted_preserves_multiplicity .firebending rfl n m

theorem merge_firebendingX_preserves_multiplicity (a b : ValueExpr) :
    KeywordAbility.merge #[.firebendingX a] #[.firebendingX b] =
      #[.firebendingX a, .firebendingX b] := by
  unfold KeywordAbility.merge
  simp [Array.foldl, KeywordAbility.add, KeywordAbility.isCumulative]

theorem merge_firebending_mixed_preserves_multiplicity (n : Nat) (amount : ValueExpr) :
    KeywordAbility.merge #[.counted .firebending n] #[.firebendingX amount] =
      #[.counted .firebending n, .firebendingX amount] := by
  unfold KeywordAbility.merge
  simp [Array.foldl, KeywordAbility.add, KeywordAbility.isCumulative]

theorem firebendingValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.firebendingValues (KeywordAbility.merge a b) =
      KeywordAbility.firebendingValues a ++ KeywordAbility.firebendingValues b :=
  countedValues_merge .firebending rfl a b

theorem merge_hasFirebending_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasFirebending (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasFirebending a = true ∨ KeywordAbility.hasFirebending b = true :=
  merge_hasCounted_iff .firebending rfl a b

theorem firebendingCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.firebendingCount (KeywordAbility.merge a b) =
      KeywordAbility.firebendingCount a + KeywordAbility.firebendingCount b :=
  countedCount_merge .firebending rfl a b

theorem firebendingCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.firebendingCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.firebendingCount ks) 0 :=
  countedCount_mergeAll .firebending rfl kss

private theorem foldl_add_firebendingTotalCount (a : Array KeywordAbility) (bs : List KeywordAbility) :
    KeywordAbility.firebendingTotalCount (bs.foldl KeywordAbility.add a) =
      KeywordAbility.firebendingTotalCount a + (bs.filter isFirebendingKw).length := by
  induction bs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    rw [ih, firebendingTotalCount_add]
    cases isFirebendingKw k <;> simp <;> omega

theorem firebendingTotalCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.firebendingTotalCount (KeywordAbility.merge a b) =
      KeywordAbility.firebendingTotalCount a + KeywordAbility.firebendingTotalCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList, foldl_add_firebendingTotalCount]
  unfold firebendingTotalCount
  rw [array_filter_size_eq_list_length_fb b]

theorem merge_hasAnyFirebending_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasAnyFirebending (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasAnyFirebending a = true ∨ KeywordAbility.hasAnyFirebending b = true := by
  rw [← firebendingTotalCount_pos_iff, ← firebendingTotalCount_pos_iff,
    ← firebendingTotalCount_pos_iff, firebendingTotalCount_merge]
  omega

private theorem foldl_merge_firebendingTotalCount (acc : Array KeywordAbility)
    (kss : List (Array KeywordAbility)) :
    KeywordAbility.firebendingTotalCount (kss.foldl KeywordAbility.merge acc) =
      kss.foldl (fun n ks => n + KeywordAbility.firebendingTotalCount ks)
        (KeywordAbility.firebendingTotalCount acc) := by
  induction kss generalizing acc with
  | nil => rfl
  | cons ks rest ih =>
    simp only [List.foldl_cons]
    rw [ih, firebendingTotalCount_merge]

theorem firebendingTotalCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.firebendingTotalCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.firebendingTotalCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact foldl_merge_firebendingTotalCount #[] kss.toList

theorem expandAll_append_triggeredAbilities_fb (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities :=
  expandAll_append_triggeredAbilities a b

theorem expandAll_push_firebending_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .firebending n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (firebendingTrigger n) :=
  expandAll_push_counted_triggeredAbilities .firebending firebendingTrigger (fun _ => rfl) ks n

theorem expandAll_push_firebendingX_triggeredAbilities (ks : Array KeywordAbility)
    (amount : ValueExpr) :
    (KeywordAbility.expandAll (ks.push (.firebendingX amount))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (firebendingXTrigger amount) := by
  have hpush : ks.push (.firebendingX amount) = ks ++ #[.firebendingX amount] := by
    apply Array.ext'; simp
  rw [hpush, expandAll_append_triggeredAbilities_fb]
  have hsingle : (KeywordAbility.expandAll #[.firebendingX amount]).triggeredAbilities =
      #[firebendingXTrigger amount] := by
    unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
    rw [← Array.foldl_toList, Array.toList_map, List.toList_toArray,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    dsimp only [ExpandedKeyword.empty, ExpandedKeyword.merge]
    rw [Array.empty_append, (expand_firebendingX_triggered amount).1]
  rw [hsingle]
  apply Array.ext'; simp

theorem expandAll_replicate_firebending_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .firebending n))).triggeredAbilities =
      Array.replicate k (firebendingTrigger n) :=
  expandAll_replicate_counted_triggeredAbilities .firebending firebendingTrigger (fun _ => rfl) k n

theorem expandAll_map_firebending_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .firebending))).triggeredAbilities =
      ns.map firebendingTrigger :=
  expandAll_map_counted_triggeredAbilities .firebending firebendingTrigger (fun _ => rfl) ns

end KeywordAbility

namespace EventObject

theorem hasFirebending_iff_mem (eo : EventObject) :
    KeywordAbility.hasFirebending eo.keywords = true ↔
      ∃ n, KeywordAbility.counted .firebending n ∈ eo.keywords :=
  KeywordAbility.hasFirebending_iff_exists_mem eo.keywords

theorem hasAnyFirebending_iff_mem (eo : EventObject) :
    KeywordAbility.hasAnyFirebending eo.keywords = true ↔
      (∃ n, KeywordAbility.counted .firebending n ∈ eo.keywords) ∨
      (∃ amount, KeywordAbility.firebendingX amount ∈ eo.keywords) :=
  KeywordAbility.hasAnyFirebending_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Firebending Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants `Firebending N`. -/
theorem grantedKeyword?_ne_firebending (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .firebending n) :=
  CounterKind.grantedKeyword?_ne_counted ck .firebending n

/-- CR 122.1b: No keyword counter grants `Firebending X`. -/
theorem grantedKeyword?_ne_firebendingX (ck : CounterKind) (amount : ValueExpr) :
    ck.grantedKeyword? ≠ some (.firebendingX amount) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted ck (.firebendingX amount) rfl

end CounterKind

namespace Game

theorem keywordCounterAbilities_firebendingValues_empty (o : GameObject) :
    KeywordAbility.firebendingValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_countedValues_empty .firebending rfl o

theorem keywordCounterAbilities_hasFirebending_false (o : GameObject) :
    KeywordAbility.hasFirebending (Game.keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasCounted_false .firebending rfl o

theorem keywordCounterAbilities_firebendingCount_zero (o : GameObject) :
    KeywordAbility.firebendingCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .firebending rfl o

private theorem firebendingTotalCount_replicate_nonFb (cnt : Nat) (kw : KeywordAbility)
    (hnon : KeywordAbility.isFirebendingKw kw = false) :
    KeywordAbility.firebendingTotalCount (Array.replicate cnt kw) = 0 := by
  unfold KeywordAbility.firebendingTotalCount
  rw [array_filter_size_eq_list_length_fb, Array.toList_replicate]
  induction cnt with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.filter_cons, hnon, Bool.false_eq_true, ↓reduceIte]
    exact ih

theorem keywordCounterAbilities_firebendingTotalCount_zero (o : GameObject) :
    KeywordAbility.firebendingTotalCount (Game.keywordCounterAbilities o) = 0 := by
  unfold Game.keywordCounterAbilities
  split
  · rfl
  · rw [← Array.foldl_toList]
    have hall : ∀ p ∈ CounterKind.keywordCounters.toList,
        KeywordAbility.isFirebendingKw p.2 = false := by
      decide
    suffices h : ∀ (xs : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ xs, KeywordAbility.isFirebendingKw p.2 = false) →
        KeywordAbility.firebendingTotalCount acc = 0 →
        KeywordAbility.firebendingTotalCount (xs.foldl (fun a (p : CounterKind × KeywordAbility) =>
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
      · have hp : KeywordAbility.isFirebendingKw p.2 = false := hxs p List.mem_cons_self
        split
        · rw [KeywordAbility.firebendingTotalCount_merge, hacc, Nat.zero_add]
          split
          · exact firebendingTotalCount_replicate_nonFb _ p.2 hp
          · unfold KeywordAbility.firebendingTotalCount
            rw [array_filter_size_eq_list_length_fb]
            simp [hp]
        · exact hacc

theorem keywordCounterAbilities_hasAnyFirebending_false (o : GameObject) :
    KeywordAbility.hasAnyFirebending (Game.keywordCounterAbilities o) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.firebendingTotalCount_pos_iff _).mpr h
  rw [keywordCounterAbilities_firebendingTotalCount_zero] at hpos
  omega

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.189a / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6: Fixed `Firebending n` functions only on the battlefield (consulted by
`extractNonBattlefieldSelfL6` when filtering off-battlefield `Max speed` grants under CR 702.178b). -/
theorem keywordFunctionsInZone_firebending (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .firebending n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 113.6: Dynamic `Firebending X` functions only on the battlefield (consulted by
`extractNonBattlefieldSelfL6` when filtering off-battlefield `Max speed` grants under CR 702.178b). -/
theorem keywordFunctionsInZone_firebendingX (zk : ZoneKind) (amount : ValueExpr) :
    keywordFunctionsInZone zk (.firebendingX amount) = (zk == .battlefield) := by
  cases zk <;> rfl

theorem expandedKeywordTriggers_firebending_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .firebending n] = #[KeywordAbility.firebendingTrigger n] := rfl

theorem expandedKeywordTriggers_firebendingX_singleton (amount : ValueExpr) :
    expandedKeywordTriggers #[.firebendingX amount] = #[KeywordAbility.firebendingXTrigger amount] := rfl

theorem expandedKeywordTriggers_firebending_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .firebending n, .counted .firebending m] =
      #[KeywordAbility.firebendingTrigger n, KeywordAbility.firebendingTrigger m] := rfl

theorem expandedKeywordTriggers_append_fb (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

theorem expandedKeywordTriggers_push_firebending (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .firebending n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.firebendingTrigger n) :=
  expandedKeywordTriggers_push_counted .firebending KeywordAbility.firebendingTrigger
    (fun _ => rfl) ks n

theorem expandedKeywordTriggers_push_firebendingX (ks : Array KeywordAbility) (amount : ValueExpr) :
    expandedKeywordTriggers (ks.push (.firebendingX amount)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.firebendingXTrigger amount) := by
  have hpush : ks.push (.firebendingX amount) = ks ++ #[.firebendingX amount] := by
    apply Array.ext'; simp
  rw [hpush, expandedKeywordTriggers_append_fb, expandedKeywordTriggers_firebendingX_singleton]
  apply Array.ext'; simp

theorem expandedKeywordTriggers_firebending_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .firebending n)) =
      Array.replicate k (KeywordAbility.firebendingTrigger n) :=
  expandedKeywordTriggers_counted_replicate .firebending KeywordAbility.firebendingTrigger
    (fun _ => rfl) k n

theorem expandedKeywordTriggers_firebending_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .firebending)) =
      ns.map KeywordAbility.firebendingTrigger :=
  expandedKeywordTriggers_counted_map .firebending KeywordAbility.firebendingTrigger
    (fun _ => rfl) ns

private theorem expandedKeywordTriggers_singleton_filter_isFirebendingTrigger_size
    (k : KeywordAbility) :
    ((expandedKeywordTriggers #[k]).filter KeywordAbility.isFirebendingTrigger).size =
      if KeywordAbility.isFirebendingKw k then 1 else 0 := by
  unfold expandedKeywordTriggers
  rw [array_filter_size_eq_list_length_fb, ← Array.foldl_toList, List.toList_toArray]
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
    | firebending => rw [Array.empty_append]; rfl
    | _ => try (rw [Array.empty_append]) <;> rfl
  | firebendingX amt => rw [Array.empty_append]; rfl
  | _ => try (rw [Array.empty_append]) <;> rfl

/-- CR 113.2c / CR 702.189a: Exact bijection between all firebending keyword instances
(`Firebending N` and `Firebending X`) in `ks` and expanded firebending triggers in
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_filter_isFirebendingTrigger_size (ks : Array KeywordAbility) :
    ((expandedKeywordTriggers ks).filter KeywordAbility.isFirebendingTrigger).size =
      KeywordAbility.firebendingTotalCount ks := by
  rcases ks with ⟨xs⟩
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hsplit : Array.mk (x :: rest) = #[x] ++ Array.mk rest := by apply Array.ext'; simp
    rw [hsplit, expandedKeywordTriggers_append_fb, array_filter_size_append_fb, ih,
      expandedKeywordTriggers_singleton_filter_isFirebendingTrigger_size]
    unfold KeywordAbility.firebendingTotalCount
    rw [array_filter_size_append_fb, array_filter_size_eq_list_length_fb #[x]]
    cases hfb : KeywordAbility.isFirebendingKw x <;> simp [hfb]

/-- CR 702.189a: Every fixed `Firebending n` in `ks` emits `firebendingTrigger n` in
`expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_firebending_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .firebending n ∈ ks) :
    KeywordAbility.firebendingTrigger n ∈ expandedKeywordTriggers ks := by
  rcases ks with ⟨xs⟩
  induction xs with
  | nil => simp at hmem
  | cons x rest ih =>
    have hsplit : Array.mk (x :: rest) = #[x] ++ Array.mk rest := by apply Array.ext'; simp
    rw [hsplit] at hmem ⊢
    rw [expandedKeywordTriggers_append_fb, Array.mem_append]
    rw [Array.mem_append] at hmem
    rcases hmem with hx | hxs
    · have hx' : x = .counted .firebending n := by simpa [eq_comm] using hx
      subst hx'
      exact Or.inl (by simp [expandedKeywordTriggers_firebending_singleton])
    · exact Or.inr (ih hxs)

/-- CR 702.189a / CR 107.3: Every dynamic `Firebending X` (`amount`) in `ks` emits
`firebendingXTrigger amount` in `expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_firebendingX_of_mem {ks : Array KeywordAbility}
    {amount : ValueExpr} (hmem : KeywordAbility.firebendingX amount ∈ ks) :
    KeywordAbility.firebendingXTrigger amount ∈ expandedKeywordTriggers ks := by
  rcases ks with ⟨xs⟩
  induction xs with
  | nil => simp at hmem
  | cons x rest ih =>
    have hsplit : Array.mk (x :: rest) = #[x] ++ Array.mk rest := by apply Array.ext'; simp
    rw [hsplit] at hmem ⊢
    rw [expandedKeywordTriggers_append_fb, Array.mem_append]
    rw [Array.mem_append] at hmem
    rcases hmem with hx | hxs
    · have hx' : x = .firebendingX amount := by simpa [eq_comm] using hx
      subst hx'
      exact Or.inl (by simp [expandedKeywordTriggers_firebendingX_singleton])
    · exact Or.inr (ih hxs)

theorem resolveProtectionKeywords_firebendingValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.firebendingValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.firebendingValues ks :=
  resolveProtectionKeywords_countedValues .firebending src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_firebendingCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.firebendingCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.firebendingCount ks :=
  resolveProtectionKeywords_countedCount .firebending src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_hasFirebending (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasFirebending (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasFirebending ks :=
  resolveProtectionKeywords_hasCounted .firebending src ks dropUnchosen cmdId?

private theorem foldl_colorAll_preserves_firebendingTotalCount (cmdCI : ColorSet)
    (cs : List Color) (acc : Array KeywordAbility) :
    KeywordAbility.firebendingTotalCount
        (cs.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) acc) =
      KeywordAbility.firebendingTotalCount acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    split
    · exact ih acc
    · rw [ih]
      unfold KeywordAbility.firebendingTotalCount
      rw [array_filter_size_push_fb]
      rfl

theorem resolveProtectionKeywords_firebendingTotalCount (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.firebendingTotalCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.firebendingTotalCount ks := by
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
      KeywordAbility.firebendingTotalCount (step acc k) =
        KeywordAbility.firebendingTotalCount acc +
          (if KeywordAbility.isFirebendingKw k then 1 else 0) := by
    intro acc k
    have hpush_non : ∀ (a : Array KeywordAbility) (x : KeywordAbility),
        KeywordAbility.isFirebendingKw x = false →
        KeywordAbility.firebendingTotalCount (a.push x) =
          KeywordAbility.firebendingTotalCount a := fun a x hx => by
      unfold KeywordAbility.firebendingTotalCount
      rw [array_filter_size_push_fb, hx]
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
          exact foldl_colorAll_preserves_firebendingTotalCount cmdCI Color.all acc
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
      unfold KeywordAbility.firebendingTotalCount
      rw [array_filter_size_push_fb]
    | firebendingX amt =>
      dsimp only [step]
      unfold KeywordAbility.firebendingTotalCount
      rw [array_filter_size_push_fb]
    | _ =>
      dsimp only [step]
      unfold KeywordAbility.firebendingTotalCount
      rw [array_filter_size_push_fb]
  have hfold : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.firebendingTotalCount (xs.foldl step acc) =
        KeywordAbility.firebendingTotalCount acc +
          (xs.filter KeywordAbility.isFirebendingKw).length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons]
      rw [ih, hstep]
      cases KeywordAbility.isFirebendingKw k <;> simp <;> omega
  change KeywordAbility.firebendingTotalCount (ks.foldl step #[]) = _
  rw [← Array.foldl_toList, hfold]
  have hempty : KeywordAbility.firebendingTotalCount #[] = 0 := rfl
  rw [hempty, Nat.zero_add]
  unfold KeywordAbility.firebendingTotalCount
  exact (array_filter_size_eq_list_length_fb ks KeywordAbility.isFirebendingKw).symm

theorem resolveProtectionKeywords_hasAnyFirebending (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasAnyFirebending (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasAnyFirebending ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.firebendingTotalCount_pos_iff, ← KeywordAbility.firebendingTotalCount_pos_iff,
    resolveProtectionKeywords_firebendingTotalCount src ks dropUnchosen cmdId?]

theorem baseKeywordsWithCounters_lki_firebendingValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.firebendingValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.firebendingValues o.printed.keywords :=
  baseKeywordsWithCounters_lki_countedValues .firebending g o hlki

theorem baseKeywordsWithCounters_lki_firebendingTotalCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.firebendingTotalCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.firebendingTotalCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_firebendingTotalCount o o.printed.keywords false

theorem baseKeywordsWithCounters_faceDown_firebendingValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.firebendingValues (g.baseKeywordsWithCounters o) = #[] :=
  baseKeywordsWithCounters_faceDown_countedValues_empty .firebending rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceDown_no_firebending (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasFirebending (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.firebendingCount (g.baseKeywordsWithCounters o) = 0 ∧
    KeywordAbility.hasAnyFirebending (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.firebendingTotalCount (g.baseKeywordsWithCounters o) = 0 := by
  have h1 := baseKeywordsWithCounters_faceDown_no_counted .firebending rfl g o hlki hfd
  have htot : KeywordAbility.firebendingTotalCount (g.baseKeywordsWithCounters o) = 0 := by
    unfold baseKeywordsWithCounters
    simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
    exact keywordCounterAbilities_firebendingTotalCount_zero o
  have hany : KeywordAbility.hasAnyFirebending (g.baseKeywordsWithCounters o) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hpos := (KeywordAbility.firebendingTotalCount_pos_iff _).mpr h
    omega
  exact ⟨h1.1, h1.2, hany, htot⟩

theorem baseKeywordsWithCounters_faceUp_firebendingValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.firebendingValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.firebendingValues (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedValues .firebending rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_firebendingCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.firebendingCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.firebendingCount (g.baseCard o).keywords ∧
    KeywordAbility.hasFirebending (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFirebending (g.baseCard o).keywords ∧
    KeywordAbility.firebendingTotalCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.firebendingTotalCount (g.baseCard o).keywords ∧
    KeywordAbility.hasAnyFirebending (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasAnyFirebending (g.baseCard o).keywords := by
  have h1 := baseKeywordsWithCounters_faceUp_countedCount_and_has .firebending rfl g o hlki hfd
  have htot : KeywordAbility.firebendingTotalCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.firebendingTotalCount (g.baseCard o).keywords := by
    unfold baseKeywordsWithCounters
    simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
    rw [KeywordAbility.firebendingTotalCount_merge, resolveProtectionKeywords_firebendingTotalCount,
      keywordCounterAbilities_firebendingTotalCount_zero, Nat.add_zero]
    split
    · rfl
    · exact KeywordAbility.firebendingTotalCount_applyTextChanges (g.evalLayer3 o)
        (g.baseCard o).keywords
  have hany : KeywordAbility.hasAnyFirebending (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasAnyFirebending (g.baseCard o).keywords := by
    apply Bool.eq_iff_iff.mpr
    rw [← KeywordAbility.firebendingTotalCount_pos_iff, ← KeywordAbility.firebendingTotalCount_pos_iff,
      htot]
  exact ⟨h1.1, h1.2, htot, hany⟩

theorem firebendingValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.firebendingValues o = KeywordAbility.firebendingValues o.printed.keywords :=
  countedValues_lkiSnapshot .firebending g o hlki

theorem hasFirebending_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasFirebending o = KeywordAbility.hasFirebending o.printed.keywords ∧
    g.firebendingCount o = KeywordAbility.firebendingCount o.printed.keywords ∧
    g.hasAnyFirebending o = KeywordAbility.hasAnyFirebending o.printed.keywords ∧
    g.firebendingTotalCount o = KeywordAbility.firebendingTotalCount o.printed.keywords := by
  have h1 := hasCounted_and_count_lkiSnapshot .firebending g o hlki
  have htot : g.firebendingTotalCount o = KeywordAbility.firebendingTotalCount o.printed.keywords := by
    unfold firebendingTotalCount currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
    simp only [hlki, ↓reduceIte, reduceCtorEq]
    exact resolveProtectionKeywords_firebendingTotalCount o o.printed.keywords false
  have hany : g.hasAnyFirebending o = KeywordAbility.hasAnyFirebending o.printed.keywords := by
    apply Bool.eq_iff_iff.mpr
    unfold hasAnyFirebending
    rw [← KeywordAbility.firebendingTotalCount_pos_iff, ← KeywordAbility.firebendingTotalCount_pos_iff]
    exact htot ▸ Iff.rfl
  exact ⟨h1.1, h1.2, hany, htot⟩

theorem firebendingValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.firebendingValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.firebendingValues eo.keywords :=
  countedValues_lkiEventObjectAsGameObject .firebending rfl g eo

theorem hasFirebending_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasFirebending (lkiEventObjectAsGameObject eo) = KeywordAbility.hasFirebending eo.keywords ∧
    g.firebendingCount (lkiEventObjectAsGameObject eo) = KeywordAbility.firebendingCount eo.keywords ∧
    g.hasAnyFirebending (lkiEventObjectAsGameObject eo) = KeywordAbility.hasAnyFirebending eo.keywords ∧
    g.firebendingTotalCount (lkiEventObjectAsGameObject eo) =
      KeywordAbility.firebendingTotalCount eo.keywords := by
  have h1 := hasCounted_and_count_lkiEventObjectAsGameObject .firebending rfl g eo
  have htot : g.firebendingTotalCount (lkiEventObjectAsGameObject eo) =
      KeywordAbility.firebendingTotalCount eo.keywords := by
    have hlki : (lkiEventObjectAsGameObject eo).isLkiSnapshot = true := rfl
    rw [(hasFirebending_and_count_lkiSnapshot g _ hlki).2.2.2]
    unfold lkiEventObjectAsGameObject
    dsimp only
    have hpush : ∀ ks, KeywordAbility.firebendingTotalCount
        (if (decide (eo.toxic > 0) && KeywordAbility.toxicTotal ks == 0) = true
         then ks.push (.toxic eo.toxic) else ks) = KeywordAbility.firebendingTotalCount ks := fun ks => by
      split
      · unfold KeywordAbility.firebendingTotalCount
        rw [array_filter_size_push_fb]; rfl
      · rfl
    split
    · have hch : KeywordAbility.firebendingTotalCount #[Keyword.changeling] = 0 := rfl
      rw [hpush, KeywordAbility.firebendingTotalCount_merge, hch, Nat.add_zero]
    · exact hpush eo.keywords
  have hany : g.hasAnyFirebending (lkiEventObjectAsGameObject eo) =
      KeywordAbility.hasAnyFirebending eo.keywords := by
    apply Bool.eq_iff_iff.mpr
    unfold hasAnyFirebending
    rw [← KeywordAbility.firebendingTotalCount_pos_iff, ← KeywordAbility.firebendingTotalCount_pos_iff]
    exact htot ▸ Iff.rfl
  exact ⟨h1.1, h1.2, hany, htot⟩

theorem mkLayer6InitState_masked_no_firebending (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.firebendingValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasFirebending
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.firebendingCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    KeywordAbility.hasAnyFirebending
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.firebendingTotalCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false := by
  have h1 := mkLayer6InitState_masked_no_counted .firebending mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs
  have h4 : KeywordAbility.hasAnyFirebending
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
    unfold mkLayer6InitState
    simp only [↓reduceIte]
    split <;> simp [KeywordAbility.hasAnyFirebending, KeywordAbility.isFirebendingKw]
  have h5 : KeywordAbility.firebendingTotalCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 := by
    unfold mkLayer6InitState
    simp only [↓reduceIte]
    split <;> simp [KeywordAbility.firebendingTotalCount, KeywordAbility.isFirebendingKw]
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h4, h5, h1.2.2.2⟩

theorem mkLayer6InitState_faceUp_firebending (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.firebendingValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.firebendingValues bc.keywords ∧
    KeywordAbility.firebendingCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.firebendingCount bc.keywords ∧
    KeywordAbility.hasFirebending
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasFirebending bc.keywords ∧
    KeywordAbility.firebendingTotalCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.firebendingTotalCount bc.keywords ∧
    KeywordAbility.hasAnyFirebending
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasAnyFirebending bc.keywords := by
  have h1 := mkLayer6InitState_faceUp_counted .firebending mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs
  have htot : KeywordAbility.firebendingTotalCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.firebendingTotalCount bc.keywords := by
    unfold mkLayer6InitState
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (mode == .statics && !trackKw) = false := by
      cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [resolveProtectionKeywords_firebendingTotalCount]
    split
    · rfl
    · exact KeywordAbility.firebendingTotalCount_applyTextChanges oTcs bc.keywords
  have hany : KeywordAbility.hasAnyFirebending
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasAnyFirebending bc.keywords := by
    apply Bool.eq_iff_iff.mpr
    rw [← KeywordAbility.firebendingTotalCount_pos_iff, ← KeywordAbility.firebendingTotalCount_pos_iff,
      htot]
  exact ⟨h1.1, h1.2.1, h1.2.2, htot, hany⟩

theorem applyLayer6Removal_all_no_firebending (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.firebendingValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasFirebending (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.firebendingCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    KeywordAbility.hasAnyFirebending (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.firebendingTotalCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false := by
  have h1 := applyLayer6Removal_all_no_counted .firebending trackKw isOnBf st
  exact ⟨h1.1, h1.2.1, h1.2.2.1,
    by simp [applyLayer6Removal, KeywordAbility.hasAnyFirebending],
    by simp [applyLayer6Removal, KeywordAbility.firebendingTotalCount],
    h1.2.2.2.1, h1.2.2.2.2⟩

theorem applyLayer6Removal_loseIndestructible_preserves_firebending (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.firebendingValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.firebendingValues st.kw ∧
    KeywordAbility.firebendingTotalCount
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.firebendingTotalCount st.kw := by
  refine ⟨applyLayer6Removal_loseIndestructible_preserves_counted .firebending trackKw isOnBf st, ?_⟩
  unfold applyLayer6Removal
  dsimp only
  split
  · unfold KeywordAbility.firebendingTotalCount
    rw [array_filter_size_eq_list_length_fb, array_filter_size_eq_list_length_fb, Array.toList_filter]
    suffices h : ∀ xs : List KeywordAbility,
        ((xs.filter (fun k => k != Keyword.indestructible)).filter
          KeywordAbility.isFirebendingKw).length =
        (xs.filter KeywordAbility.isFirebendingKw).length from h st.kw.toList
    intro xs
    induction xs with
    | nil => rfl
    | cons k rest ih =>
      simp only [List.filter_cons]
      cases hfb : KeywordAbility.isFirebendingKw k with
      | true =>
        have hne : (k != Keyword.indestructible) = true := by
          cases k with
          | counted ck n => cases ck <;> first | rfl | exact Bool.noConfusion hfb
          | firebendingX _ => rfl
          | _ => exact Bool.noConfusion hfb
        simp only [hne, ↓reduceIte, List.filter_cons, hfb, List.length_cons]
        exact congrArg (· + 1) ih
      | false =>
        cases hne : (k != Keyword.indestructible) with
        | true =>
          simp only [↓reduceIte, List.filter_cons, hfb, Bool.false_eq_true]
          exact ih
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih
  · rfl

theorem applyLayer6Removal_loseKeywords_firebendingValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.firebendingValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.firebendingValues st.kw).filter
        (fun n => !ks.contains (.counted .firebending n)) :=
  applyLayer6Removal_loseKeywords_countedValues .firebending isOnBf ks st

theorem applyLayer6Removal_loseKeywords_preserves_firebending (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasFirebending ks = false) :
    KeywordAbility.firebendingValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.firebendingValues st.kw :=
  applyLayer6Removal_loseKeywords_preserves_counted .firebending trackKw isOnBf ks st hno

theorem applyLayer6Removal_firebendingCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.firebendingCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.firebendingCount st.kw :=
  applyLayer6Removal_countedCount_le .firebending trackKw isOnBf rem st

theorem applyLayer6Removal_firebendingTotalCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.firebendingTotalCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.firebendingTotalCount st.kw := by
  cases rem with
  | none => exact Nat.le_refl _
  | all => simp [applyLayer6Removal, KeywordAbility.firebendingTotalCount]
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_filter_size_le_fb st.kw _ KeywordAbility.isFirebendingKw
    · exact Nat.le_refl _
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_filter_size_le_fb st.kw _ KeywordAbility.isFirebendingKw
    · exact Nat.le_refl _

theorem applyLayer6Entry_hasFirebending_of_addFirebending (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasFirebending e.addKw = true) :
    KeywordAbility.hasFirebending (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasCounted_of_addCounted .firebending rfl mode isOnBf tsOf cur e hadd

theorem applyLayer6Entry_hasAnyFirebending_of_addAnyFirebending (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasAnyFirebending e.addKw = true) :
    KeywordAbility.hasAnyFirebending (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode <;> simp only [↓reduceIte] <;>
    exact (KeywordAbility.merge_hasAnyFirebending_iff _ _).mpr (Or.inr hadd)

theorem applyLayer6Entry_firebending_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.firebendingValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.firebendingValues cur.kw ++ KeywordAbility.firebendingValues e.addKw ∧
    KeywordAbility.firebendingCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.firebendingCount cur.kw + KeywordAbility.firebendingCount e.addKw ∧
    KeywordAbility.firebendingTotalCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.firebendingTotalCount cur.kw + KeywordAbility.firebendingTotalCount e.addKw := by
  have h1 := applyLayer6Entry_counted_of_no_removal .firebending rfl mode isOnBf tsOf cur e hrem
  have htot : KeywordAbility.firebendingTotalCount
      (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.firebendingTotalCount cur.kw + KeywordAbility.firebendingTotalCount e.addKw := by
    unfold applyLayer6Entry
    have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
    cases mode <;> simp only [hr, ↓reduceIte] <;>
      exact KeywordAbility.firebendingTotalCount_merge cur.kw e.addKw
  exact ⟨h1.1, h1.2, htot⟩

theorem finalizeLayer6State_firebendingCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.firebendingCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.firebendingCount st.kw :=
  finalizeLayer6State_countedCount_le .firebending g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

theorem finalizeLayer6State_firebendingTotalCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.firebendingTotalCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.firebendingTotalCount st.kw := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.firebendingTotalCount st'.kw ≤
      KeywordAbility.firebendingTotalCount st.kw := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_firebendingTotalCount_le true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

/-- CR 702.189a: Every fixed `Firebending n` surviving Layer 6 produces `firebendingTrigger n` in
`finalizeLayer6State .full`. -/
theorem finalizeLayer6State_full_firebending_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .firebending n ∈ fin.kw →
      KeywordAbility.firebendingTrigger n ∈ fin.triggers := by
  intro fin n hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.firebendingTrigger n ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_firebending_of_mem hmem
  exact Array.mem_append_left _ (Array.mem_append_right _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hkw))))

/-- CR 702.189a / CR 107.3: Every dynamic `Firebending X` (`amount`) surviving Layer 6 produces
`firebendingXTrigger amount` in `finalizeLayer6State .full`. -/
theorem finalizeLayer6State_full_firebendingX_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ amount, KeywordAbility.firebendingX amount ∈ fin.kw →
      KeywordAbility.firebendingXTrigger amount ∈ fin.triggers := by
  intro fin amount hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.firebendingXTrigger amount ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_firebendingX_of_mem hmem
  exact Array.mem_append_left _ (Array.mem_append_right _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hkw))))

/-- CR 113.2c / CR 702.189a: Every firebending instance (`Firebending N` or `Firebending X`)
surviving Layer 6 contributes at least one matching firebending trigger in
`finalizeLayer6State .full`. -/
theorem finalizeLayer6State_full_firebendingTriggers_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.firebendingTotalCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isFirebendingTrigger).size := by
  intro fin
  change KeywordAbility.firebendingTotalCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isFirebendingTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  repeat rw [array_filter_size_append_fb]
  rw [expandedKeywordTriggers_filter_isFirebendingTrigger_size]
  omega

theorem evalLayer6Fast_hasFirebending_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFirebending (g.evalLayer6Fast o).kw =
      KeywordAbility.hasFirebending (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasFirebending (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_firebendingValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.firebendingValues (g.evalLayer6Fast o).kw =
      KeywordAbility.firebendingValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.firebendingValues (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_firebendingCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.firebendingCount (g.evalLayer6Fast o).kw =
      KeywordAbility.firebendingCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.firebendingCount (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_hasAnyFirebending_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAnyFirebending (g.evalLayer6Fast o).kw =
      KeywordAbility.hasAnyFirebending (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasAnyFirebending (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_firebendingTotalCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.firebendingTotalCount (g.evalLayer6Fast o).kw =
      KeywordAbility.firebendingTotalCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.firebendingTotalCount (g.evalLayer6Fast_kw o)

theorem triggeredAbilities_eq_evalLayer6_firebending (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

theorem snapshot_hasFirebending_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasFirebending (g.snapshot o).keywords =
      KeywordAbility.hasFirebending (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasFirebending_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFirebending (g.snapshot o).keywords =
      KeywordAbility.hasFirebending (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasFirebending_eq_evalLayer6 g o

theorem snapshot_firebendingValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.firebendingValues (g.snapshot o).keywords =
      KeywordAbility.firebendingValues (g.evalLayer6Fast o).kw := rfl

theorem snapshot_firebendingValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.firebendingValues (g.snapshot o).keywords =
      KeywordAbility.firebendingValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_firebendingValues_eq_evalLayer6 g o

theorem snapshot_firebendingCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.firebendingCount (g.snapshot o).keywords =
      KeywordAbility.firebendingCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_firebendingCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.firebendingCount (g.snapshot o).keywords =
      KeywordAbility.firebendingCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_firebendingCount_eq_evalLayer6 g o

theorem snapshot_hasAnyFirebending_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasAnyFirebending (g.snapshot o).keywords =
      KeywordAbility.hasAnyFirebending (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasAnyFirebending_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAnyFirebending (g.snapshot o).keywords =
      KeywordAbility.hasAnyFirebending (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasAnyFirebending_eq_evalLayer6 g o

theorem snapshot_firebendingTotalCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.firebendingTotalCount (g.snapshot o).keywords =
      KeywordAbility.firebendingTotalCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_firebendingTotalCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.firebendingTotalCount (g.snapshot o).keywords =
      KeywordAbility.firebendingTotalCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_firebendingTotalCount_eq_evalLayer6 g o

theorem snapshot_triggeredAbilities_eq_evalLayer6_firebending (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
