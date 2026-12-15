import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.39 Provoke AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesProvokeLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.39 (Provoke)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.39a** (AST, `MechanicKeyword.provoke` / `SimpleKeyword.mechanic .provoke` canonical
  Oracle name `"provoke"` and parsing across lowercase/title/uppercase forms, `KeywordTag`
  matching and `hasTag` equivalence with `KeywordAbility.hasProvoke`, exact
  `KeywordAbility.expand Keyword.provoke` producing the sole `"Whenever this creature attacks,
  you may choose to have target creature defending player controls block this creature this combat
  if able. If you do, untap that creature."` triggered ability `provokeTrigger` with zero static,
  activated, special-action, additional-cost, alternative-cost, or spell-instruction expansions,
  `usesLookBack = false` per CR 603.10, `isAttackTrigger = true` per CR 508.3a / 603.2d,
  `activeZones = #[.battlefield]` per CR 113.6, `interveningIf? = none` per CR 603.4,
  `effect.targets = TargetSpec.ofDomain provokeTargetDomain` (mandatory 1-target slot per
  CR 115.1d / 603.3d), `grouping = .perOccurrence` per CR 603.2c, `limit = .unlimited`,
  `isManaAbility = false` per CR 605.1b, `isManaSpentCastScry = false`, Layer-3 text-change
  invariance across `Keyword.provoke`, `hasProvoke`, and `provokeCount` per CR 612.2 / 613.1c,
  and `EventObject` / `staticLkiHasKeyword` / `viewHasKeywordWith` LKI consistency)
- **CR 702.39b** (cumulative multiplicity of multiple provoke instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.provoke` instance additively,
  `KeywordAbility.provokeCount` exact additivity across `add`, `merge`, `mergeAll`, and
  `Array.replicate`, `KeywordAbility.expandAll` emitting one `provokeTrigger` per
  `Keyword.provoke` instance, and exact `expandedKeywordTriggers` bijection with
  `KeywordAbility.provokeCount` across arbitrary keyword arrays)
- **CR 122.1b** (absence of provoke keyword counters: `CounterKind.grantedKeyword?_ne_provoke`,
  `keywordCounterAbilities_hasProvoke_false`, and `keywordCounterAbilities_provokeCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.39a–b / 702.178b / 708.2a**
  (CR 702.178b battlefield-only zone filter in `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down/stripped masking and
  face-up multiplicity preservation, `applyLayer6Removal` across `.all`, `.loseIndestructible`, and
  selective `.loseKeywords`, `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2
  `cantHaveKeywords` suppression and `.full`-mode trigger preservation, `evalLayer6Fast` vs.
  `evalLayer6` agreement on keywords, provoke count, and triggered abilities, and
  `Game.snapshot` / `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesProvoke`, which adds CR 702.39a–b runtime trigger-pattern
matching, CR 603.2d attack-trigger doubling, CR 800.4d departed-controller suppression, combat
reducers, CR 508.5 defending-player target-domain resolution, `execInstallEffect` `mustBlockObject`
installation, CR 509.1c `mustBlockObjectTargets` multiplicity preservation, CR 511.2 end-of-combat
expiry, and CR 122.1d `untapPermanent` semantics.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- Recognizer matching exclusively `KeywordAbility.provokeTrigger` (used to establish an exact
bijection between `Keyword.provoke` instances and expanded provoke triggers across arbitrary
keyword arrays). -/
def isProvokeTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever,
    .attacks (.sameAs .this) .any false 1 none false none,
    .perOccurrence, none, [.battlefield], .unlimited,
    [{ domain := .object { zones := #[.battlefield], owner := .any }
          (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .isDefendingPlayer }]),
       count := .exact 1, division? := none, groupConstraint? := none, forEach? := none,
       onlyIf? := none, xBound? := none, atRandom := false, chooser? := none,
       altDomainIf? := none, altCountIf? := none }],
    [],
    .optional .you none
      (.seq #[
        .installEffect (.applyRule .untilEndOfCombat
          (.combat (.mustBlockObject
            (.matching { zones := { zones := #[.battlefield], owner := .any }, pred := .sameAs (.target 0) })
            .this))),
        .permanent (.setTapped (.target 0) false none)
      ])
      .noop 1 => true
  | _, _, _, _, _, _, _, _, _ => false

theorem isProvokeTrigger_provokeTrigger :
    isProvokeTrigger provokeTrigger = true := rfl

end KeywordAbility

/-! ### Private Helpers for `Keyword.provoke` -/

private theorem list_countSimple_provoke_filter_eq (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) (init : Nat) :
    (xs.filter p).foldl (fun n k => if k == Keyword.provoke then n + 1 else n) init =
      if p Keyword.provoke then
        xs.foldl (fun n k => if k == Keyword.provoke then n + 1 else n) init
      else init := by
  induction xs generalizing init with
  | nil =>
    cases p Keyword.provoke <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | true =>
      by_cases hk : k = Keyword.provoke
      · subst hk
        have hbeq : (Keyword.provoke == Keyword.provoke) = true :=
          (keyword_beq_simple_iff Keyword.provoke (.mechanic .provoke)).mpr rfl
        simp only [List.foldl_cons, hp, hbeq, ↓reduceIte]
        have h := ih (init + 1)
        simpa [hp] using h
      · have hbeq : (k == Keyword.provoke) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .provoke)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | false =>
      by_cases hk : k = Keyword.provoke
      · subst hk
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h := ih init
        simpa [hp] using h
      · have hbeq : (k == Keyword.provoke) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .provoke)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init

private theorem array_filter_provokeCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.provokeCount (ks.filter p) =
      if p Keyword.provoke then KeywordAbility.provokeCount ks else 0 := by
  unfold KeywordAbility.provokeCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_filter, ← Array.foldl_toList]
  exact list_countSimple_provoke_filter_eq p ks.toList 0

private theorem foldl_provokeCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.provoke then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.provoke then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.provoke) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

private theorem provokeCount_append (a b : Array KeywordAbility) :
    KeywordAbility.provokeCount (a ++ b) =
      KeywordAbility.provokeCount a + KeywordAbility.provokeCount b := by
  unfold KeywordAbility.provokeCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append,
    ← Array.foldl_toList, ← Array.foldl_toList]
  exact foldl_provokeCount_add_init b.toList _

/-! ### 1. CR 702.39a — AST, Canonical Oracle Name, Parsing, Tag Matching, Expansion & Text-Change Invariance -/

namespace MechanicKeyword

/-- CR 702.39a: Canonical Oracle text name of `MechanicKeyword.provoke`. -/
theorem provoke_oracleName : MechanicKeyword.provoke.oracleName = "provoke" := rfl

/-- CR 702.39a: `MechanicKeyword.ofName?` recognizes `"provoke"` and round-trips `oracleName`. -/
theorem provoke_ofName_oracleName :
    MechanicKeyword.ofName? MechanicKeyword.provoke.oracleName = some .provoke := rfl

/-- CR 702.39a: `MechanicKeyword.provoke` belongs to `MechanicKeyword.all`. -/
theorem provoke_mem_all : MechanicKeyword.provoke ∈ MechanicKeyword.all := by
  simp [MechanicKeyword.all]

/-- CR 702.39b: `MechanicKeyword.provoke` is cumulative (multiple instances trigger separately). -/
theorem provoke_isCumulative : MechanicKeyword.provoke.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.39a: Canonical Oracle text name of `SimpleKeyword.mechanic .provoke`. -/
theorem provoke_oracleName : (SimpleKeyword.mechanic .provoke).oracleName = "provoke" := rfl

/-- CR 702.39a: `SimpleKeyword.ofName?` parses `"provoke"`, `"Provoke"`, and `"PROVOKE"`. -/
theorem provoke_ofName_cases :
    SimpleKeyword.ofName? "provoke" = some (.mechanic .provoke) ∧
    SimpleKeyword.ofName? "Provoke" = some (.mechanic .provoke) ∧
    SimpleKeyword.ofName? "PROVOKE" = some (.mechanic .provoke) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold SimpleKeyword.ofName?
    have htr : "provoke".trimAscii.copy = "provoke" :=
      trimAscii_copy_eq_self_of_ends_non_ws "provoke" (by decide) (by decide)
    have hlow : "provoke".map Char.toLower = "provoke" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr, hlow]; rfl
  · unfold SimpleKeyword.ofName?
    have htr : "Provoke".trimAscii.copy = "Provoke" :=
      trimAscii_copy_eq_self_of_ends_non_ws "Provoke" (by decide) (by decide)
    have hlow : "Provoke".map Char.toLower = "provoke" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr, hlow]; rfl
  · unfold SimpleKeyword.ofName?
    have htr : "PROVOKE".trimAscii.copy = "PROVOKE" :=
      trimAscii_copy_eq_self_of_ends_non_ws "PROVOKE" (by decide) (by decide)
    have hlow : "PROVOKE".map Char.toLower = "provoke" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr, hlow]; rfl

/-- CR 702.39b: `SimpleKeyword.mechanic .provoke` is cumulative. -/
theorem provoke_isCumulative : (SimpleKeyword.mechanic .provoke).isCumulative = true := rfl

end SimpleKeyword

namespace KeywordAbility

/-- CR 702.39a: `KeywordAbility.ofSimpleName?` parses `"provoke"`, `"Provoke"`, and `"PROVOKE"`. -/
theorem ofSimpleName?_provoke :
    KeywordAbility.ofSimpleName? "provoke" = some Keyword.provoke ∧
    KeywordAbility.ofSimpleName? "Provoke" = some Keyword.provoke ∧
    KeywordAbility.ofSimpleName? "PROVOKE" = some Keyword.provoke := by
  refine ⟨?_, ?_, ?_⟩
  · unfold KeywordAbility.ofSimpleName?
    have htr : "provoke".trimAscii.copy = "provoke" :=
      trimAscii_copy_eq_self_of_ends_non_ws "provoke" (by decide) (by decide)
    have hlow : "provoke".map Char.toLower = "provoke" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr, hlow]; dsimp only; rw [SimpleKeyword.provoke_ofName_cases.1]; rfl
  · unfold KeywordAbility.ofSimpleName?
    have htr : "Provoke".trimAscii.copy = "Provoke" :=
      trimAscii_copy_eq_self_of_ends_non_ws "Provoke" (by decide) (by decide)
    have hlow : "Provoke".map Char.toLower = "provoke" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr, hlow]; dsimp only; rw [SimpleKeyword.provoke_ofName_cases.1]; rfl
  · unfold KeywordAbility.ofSimpleName?
    have htr : "PROVOKE".trimAscii.copy = "PROVOKE" :=
      trimAscii_copy_eq_self_of_ends_non_ws "PROVOKE" (by decide) (by decide)
    have hlow : "PROVOKE".map Char.toLower = "provoke" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr, hlow]; dsimp only; rw [SimpleKeyword.provoke_ofName_cases.1]; rfl

/-- CR 702.39a: `KeywordAbility.hasProvoke ks = true` iff `Keyword.provoke ∈ ks`. -/
theorem hasProvoke_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasProvoke ks = true ↔ Keyword.provoke ∈ ks :=
  hasSimple_iff_mem (.mechanic .provoke) ks

/-- CR 702.39a: A `KeywordAbility` matches `KeywordTag.simple (.mechanic .provoke)` iff it is
`Keyword.provoke`. -/
theorem matchesTag_provoke_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .provoke)) = true ↔ kw = Keyword.provoke := by
  cases kw with
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk <;> (simp [KeywordAbility.matchesTag, Keyword.provoke]; try rfl)
    | _ => simp [KeywordAbility.matchesTag, Keyword.provoke]; try rfl
  | _ => simp [KeywordAbility.matchesTag, Keyword.provoke]

/-- CR 702.39a: `KeywordAbility.hasTag ks (.simple (.mechanic .provoke))` equals
`KeywordAbility.hasProvoke ks`. -/
theorem hasTag_provoke_eq_hasProvoke (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .provoke)) = KeywordAbility.hasProvoke ks := by
  unfold KeywordAbility.hasTag KeywordAbility.hasProvoke KeywordAbility.hasSimple
  congr 1
  funext kw
  cases kw with
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk <;> rfl
    | _ => rfl
  | _ => rfl

/-- CR 702.39a: Exact expansion of `Keyword.provoke` into `#[provokeTrigger]` with zero other
ability/cost/instruction components. -/
theorem expand_provoke :
    KeywordAbility.expand Keyword.provoke = { triggeredAbilities := #[provokeTrigger] } := rfl

/-- CR 702.39a / 113.6 / 115.1d / 508.3a / 603.2c / 603.4 / 603.10 / 605.1b: Structural flags of
`KeywordAbility.provokeTrigger`. -/
theorem provokeTrigger_flags :
    provokeTrigger.word = .whenever ∧
    provokeTrigger.pattern = .attacks (.sameAs .this) ∧
    provokeTrigger.pattern.usesLookBack = false ∧
    provokeTrigger.pattern.isAttackTrigger = true ∧
    provokeTrigger.activeZones = #[.battlefield] ∧
    provokeTrigger.interveningIf? = none ∧
    provokeTrigger.effect.targets = TargetSpec.ofDomain provokeTargetDomain ∧
    provokeTrigger.effect.targets.slots.size = 1 ∧
    provokeTrigger.grouping = .perOccurrence ∧
    provokeTrigger.limit = .unlimited ∧
    provokeTrigger.isManaAbility = false ∧
    provokeTrigger.isManaSpentCastScry = false := by
  have hmana : provokeTrigger.isManaAbility = false := by
    simp [provokeTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- CR 612.2 / 613.1c / 702.39a: Text-changing effects leave `Keyword.provoke` unchanged. -/
theorem applyTextChanges_provoke (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.provoke = Keyword.provoke := by
  change (if tcs.isEmpty then Keyword.provoke else Keyword.provoke) = Keyword.provoke
  split <;> rfl

/-- CR 612.2 / 613.1c / 702.39a: Text-changing effects preserve `KeywordAbility.hasProvoke`. -/
theorem hasProvoke_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasProvoke (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasProvoke ks :=
  hasSimple_applyTextChanges (.mechanic .provoke) tcs ks

/-- CR 612.2 / 613.1c / 702.39b: Text-changing effects preserve exact `provokeCount`. -/
theorem provokeCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.provokeCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.provokeCount ks :=
  countSimple_applyTextChanges (.mechanic .provoke) tcs ks

/-! ### 2. CR 702.39b — Cumulative Multiplicity Across `add`, `merge`, `mergeAll` & `expandAll` -/

theorem provokeCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.provokeCount ks ↔ KeywordAbility.hasProvoke ks = true :=
  countSimple_pos_iff (.mechanic .provoke) ks

theorem provokeCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.provokeCount ks = 0 ↔ KeywordAbility.hasProvoke ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasProvoke ks with
    | false => rfl
    | true =>
      have hpos := (provokeCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple (.mechanic .provoke)

/-- CR 702.39b: Adding `Keyword.provoke` always appends a new instance. -/
theorem add_provoke (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.provoke = ks.push Keyword.provoke := rfl

/-- CR 702.39b: `KeywordAbility.add` increments `provokeCount` by 1 when adding `Keyword.provoke`
and preserves it when adding any other keyword. -/
theorem provokeCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.provokeCount (KeywordAbility.add ks k) =
      KeywordAbility.provokeCount ks + (if k == Keyword.provoke then 1 else 0) := by
  by_cases hk : k = Keyword.provoke
  · subst hk
    rw [add_provoke]
    change KeywordAbility.countSimple (ks.push Keyword.provoke) (.mechanic .provoke) = _
    rw [countSimple_push]
    rfl
  · have hbeq : (k == KeywordAbility.simple (.mechanic .provoke)) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .provoke)).mp h)
    have hbeq' : (k == Keyword.provoke) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · change KeywordAbility.countSimple (ks.push k) (.mechanic .provoke) = _
      rw [countSimple_push, hbeq]; rfl
    · rfl

/-- CR 702.39b: `KeywordAbility.merge` sums `provokeCount` additively across both arrays. -/
theorem provokeCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.provokeCount (KeywordAbility.merge a b) =
      KeywordAbility.provokeCount a + KeywordAbility.provokeCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.provokeCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.provokeCount acc +
          xs.foldl (fun n k => if k == Keyword.provoke then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), provokeCount_add]
      rw [foldl_provokeCount_add_init rest (if k == Keyword.provoke then 1 else 0)]
      cases (k == Keyword.provoke) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.provokeCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.39b: `KeywordAbility.merge` has provoke iff either input has provoke. -/
theorem merge_hasProvoke_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasProvoke (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasProvoke a = true ∨ KeywordAbility.hasProvoke b = true :=
  merge_hasSimple_iff (.mechanic .provoke) a b

/-- CR 702.39b: `KeywordAbility.provokeCount (Array.replicate k Keyword.provoke) = k`. -/
theorem provokeCount_replicate (k : Nat) :
    KeywordAbility.provokeCount (Array.replicate k Keyword.provoke) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.provoke =
        (Array.replicate n Keyword.provoke).push Keyword.provoke := by
      apply Array.ext'; simp [List.replicate_succ']
    rw [hrep]
    change KeywordAbility.countSimple ((Array.replicate n Keyword.provoke).push Keyword.provoke) (.mechanic .provoke) = n + 1
    rw [countSimple_push]
    change KeywordAbility.provokeCount (Array.replicate n Keyword.provoke) + 1 = n + 1
    rw [ih]

/-- CR 702.39b: `KeywordAbility.expandAll (Array.replicate k Keyword.provoke)` emits `k` separate
copies of `provokeTrigger`. -/
theorem expandAll_replicate_provoke (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.provoke) =
      { triggeredAbilities := Array.replicate k KeywordAbility.provokeTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.provoke)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.provokeTrigger } by
    have h := this k ExpandedKeyword.empty
    simpa [ExpandedKeyword.empty] using h
  intro n
  induction n with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    simp only [List.replicate_succ, List.foldl_cons]
    rw [ih]
    have hstep :
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.provoke) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.provokeTrigger] } := by
      simp [ExpandedKeyword.merge, expand_provoke]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

theorem hasSimpleKeyword_provoke_eq_hasProvoke (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .provoke) = KeywordAbility.hasProvoke eo.keywords := rfl

theorem hasSimpleKeyword_provoke_iff (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .provoke) = true ↔ Keyword.provoke ∈ eo.keywords :=
  KeywordAbility.hasProvoke_iff_mem eo.keywords

end EventObject

namespace Game

theorem staticLkiHasKeyword_provoke (target : GameObject) :
    staticLkiHasKeyword target (.simple (.mechanic .provoke)) =
      KeywordAbility.hasProvoke target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_provoke_eq_hasProvoke]
  cases KeywordAbility.hasProvoke target.printed.keywords <;> rfl

end Game

namespace EvalExpr

theorem viewHasKeywordWith_lki_provoke (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple (.mechanic .provoke)) =
      KeywordAbility.hasProvoke eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_provoke_eq_hasProvoke]
  cases KeywordAbility.hasProvoke eo.keywords <;> rfl

theorem viewHasKeywordWith_live_lkiSnapshot_provoke (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple (.mechanic .provoke)) =
      KeywordAbility.hasProvoke o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_provoke o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of Provoke Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants provoke. -/
theorem grantedKeyword?_ne_provoke (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.provoke := by
  cases k <;> simp [CounterKind.grantedKeyword?, Keyword.provoke]

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant provoke. -/
theorem keywordCounterAbilities_hasProvoke_false (o : GameObject) :
    KeywordAbility.hasProvoke (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .provoke)
    CounterKind.grantedKeyword?_ne_provoke o

/-- CR 122.1b: Keyword counters contribute `0` provoke instances. -/
theorem keywordCounterAbilities_provokeCount_zero (o : GameObject) :
    KeywordAbility.provokeCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .provoke)
    CounterKind.grantedKeyword?_ne_provoke o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.39a–b / 702.178b / 708.2a — Zone Scope, Trigger Bijection, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / 702.39a / 702.178b: Provoke functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_provoke (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.provoke = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.39a: `expandedKeywordTriggers` expands a single `Provoke` instance into
`#[KeywordAbility.provokeTrigger]`. -/
theorem expandedKeywordTriggers_provoke_singleton :
    expandedKeywordTriggers #[Keyword.provoke] = #[KeywordAbility.provokeTrigger] := rfl

private theorem expand_nonProvoke_isProvokeTrigger_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.provoke) :
    (KeywordAbility.expand k).triggeredAbilities.filter KeywordAbility.isProvokeTrigger = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk with
      | provoke => exact absurd rfl hnon
      | _ => rfl
    | playtest pk => cases pk <;> rfl
    | _ => rfl
  | playtest pk => cases pk <;> rfl
  | counted ck n => cases ck <;> rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

private theorem expandKwTrigStep_filter_nonProvoke_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.provoke) :
    (expandKwTrigStep #[] k).filter KeywordAbility.isProvokeTrigger = #[] := by
  have h : expandKwTrigStep #[] k = #[] ∨
      expandKwTrigStep #[] k = (KeywordAbility.expand k).triggeredAbilities := by
    unfold expandKwTrigStep
    split <;> first | exact Or.inl rfl | exact Or.inr Array.empty_append
  rcases h with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; exact expand_nonProvoke_isProvokeTrigger_empty k hnon

private theorem expandedKeywordTriggers_foldl_shift_pv (xs : List KeywordAbility)
    (acc : Array TriggeredAbility) :
    xs.foldl expandKwTrigStep acc = acc ++ xs.foldl expandKwTrigStep #[] := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (expandKwTrigStep #[] k)]
    have hstep : expandKwTrigStep acc k = acc ++ expandKwTrigStep #[] k := by
      simpa using expandKwTrigStep_append acc #[] k
    rw [hstep, Array.append_assoc]

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_pv (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b := by
  rw [expandedKeywordTriggers_eq_foldl, expandedKeywordTriggers_eq_foldl,
    expandedKeywordTriggers_eq_foldl, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  exact expandedKeywordTriggers_foldl_shift_pv b.toList _

/-- CR 702.39a–b: Across ANY keyword array `ks`, filtering `expandedKeywordTriggers ks` by
`isProvokeTrigger` yields exactly `Array.replicate (KeywordAbility.provokeCount ks)
KeywordAbility.provokeTrigger` — proving an exact multiplicity-preserving bijection with zero
spurious provoke triggers from other keywords. -/
theorem expandedKeywordTriggers_filter_isProvokeTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isProvokeTrigger =
      Array.replicate (KeywordAbility.provokeCount ks) KeywordAbility.provokeTrigger := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filter KeywordAbility.isProvokeTrigger =
        Array.replicate (KeywordAbility.provokeCount xs.toArray) KeywordAbility.provokeTrigger by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_pv, provokeCount_append]
    have hfApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filter KeywordAbility.isProvokeTrigger =
          u.filter KeywordAbility.isProvokeTrigger ++
            v.filter KeywordAbility.isProvokeTrigger := fun u v => by
      apply Array.ext'; simp
    rw [hfApp, ih]
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStep #[] k := by
      rw [expandedKeywordTriggers_eq_foldl]; rfl
    rw [hsingle]
    by_cases hpv : k = Keyword.provoke
    · subst hpv
      have h1 : expandKwTrigStep #[] Keyword.provoke = #[KeywordAbility.provokeTrigger] := rfl
      have hc1 : KeywordAbility.provokeCount #[Keyword.provoke] = 1 := rfl
      rw [h1, hc1]
      apply Array.ext'
      rw [Array.toList_append, Array.toList_filter, Array.toList_replicate, Array.toList_replicate,
        Nat.add_comm 1, List.replicate_succ]
      change List.filter KeywordAbility.isProvokeTrigger [KeywordAbility.provokeTrigger] ++ _ = _
      rw [List.filter_cons, KeywordAbility.isProvokeTrigger_provokeTrigger]
      rfl
    · have h0 := expandKwTrigStep_filter_nonProvoke_empty k hpv
      have hc0 : KeywordAbility.provokeCount #[k] = 0 := by
        apply (KeywordAbility.provokeCount_eq_zero_iff _).mpr
        apply Bool.eq_false_iff.mpr
        intro hhas
        have hmem := (KeywordAbility.hasProvoke_iff_mem #[k]).mp hhas
        simp at hmem
        exact hpv hmem.symm
      rw [h0, hc0, Nat.zero_add, Array.empty_append]

/-- CR 702.39a: If `Keyword.provoke ∈ ks`, then
`KeywordAbility.provokeTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_provoke_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.provoke ∈ ks) :
    KeywordAbility.provokeTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.provokeCount ks :=
    (KeywordAbility.provokeCount_pos_iff ks).mpr ((KeywordAbility.hasProvoke_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.provokeTrigger ∈
      Array.replicate (KeywordAbility.provokeCount ks) KeywordAbility.provokeTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isProvokeTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

theorem resolveProtectionKeywords_hasProvoke (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasProvoke (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasProvoke ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .provoke) src ks isLki

theorem resolveProtectionKeywords_provokeCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.provokeCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.provokeCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .provoke) src ks isLki

theorem baseKeywordsWithCounters_lki_hasProvoke (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasProvoke (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasProvoke o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .provoke) g o hlki

theorem baseKeywordsWithCounters_faceDown_hasProvoke_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasProvoke (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .provoke)
    CounterKind.grantedKeyword?_ne_provoke g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_hasProvoke (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasProvoke (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasProvoke (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .provoke)
    CounterKind.grantedKeyword?_ne_provoke g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_provokeCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.provokeCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.provokeCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.provokeCount_merge, resolveProtectionKeywords_provokeCount,
    keywordCounterAbilities_provokeCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.provokeCount_applyTextChanges]

theorem hasProvoke_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasProvoke o = KeywordAbility.hasProvoke o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .provoke) g o hlki

theorem mkLayer6InitState_masked_hasProvoke (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasProvoke
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .provoke) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

theorem mkLayer6InitState_faceUp_provokeCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.provokeCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.provokeCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_provokeCount]
  split
  · rfl
  · exact KeywordAbility.provokeCount_applyTextChanges oTcs bc.keywords

theorem applyLayer6Removal_all_hasProvoke (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasProvoke (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .provoke) trackKw isOnBf st

theorem applyLayer6Removal_loseIndestructible_provokeCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.provokeCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.provokeCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_provokeCount_eq]; rfl
  · rfl

theorem applyLayer6Removal_loseProvoke_hasProvoke (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.provoke ∈ ks) :
    KeywordAbility.hasProvoke (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .provoke) isOnBf ks st hmem

theorem applyLayer6Removal_loseKeywords_preserves_provoke (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.provoke ∉ ks) :
    KeywordAbility.hasProvoke (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasProvoke st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .provoke) trackKw isOnBf ks st hnot

theorem applyLayer6Removal_provokeCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.provokeCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.provokeCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .provoke) trackKw isOnBf rem st

theorem applyLayer6Entry_hasProvoke_of_addProvoke (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasProvoke e.addKw = true) :
    KeywordAbility.hasProvoke (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .provoke) mode isOnBf tsOf cur e hadd

theorem applyLayer6Entry_provokeCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.provokeCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.provokeCount cur.kw + KeywordAbility.provokeCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.provokeCount_merge cur.kw e.addKw

theorem finalizeLayer6State_provokeCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.provokeCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.provokeCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .provoke) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 702.39a–b / 613.1f: In `.full` mode, the number of `provokeTrigger` entries in the
finalized `triggers` array is at least `KeywordAbility.provokeCount fin.kw`. -/
theorem finalizeLayer6State_full_provokeTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.provokeCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isProvokeTrigger).size := by
  intro fin
  change KeywordAbility.provokeCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isProvokeTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isProvokeTrigger).size =
        (u.filter KeywordAbility.isProvokeTrigger).size +
          (v.filter KeywordAbility.isProvokeTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isProvokeTrigger =
        u.filter KeywordAbility.isProvokeTrigger ++
          v.filter KeywordAbility.isProvokeTrigger := by
      apply Array.ext'; simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isProvokeTrigger, Array.size_replicate]
  omega

theorem evalLayer6Fast_hasProvoke_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasProvoke (g.evalLayer6Fast o).kw =
      KeywordAbility.hasProvoke (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasProvoke (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_provokeCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.provokeCount (g.evalLayer6Fast o).kw =
      KeywordAbility.provokeCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.provokeCount (g.evalLayer6Fast_kw o)

theorem snapshot_hasProvoke_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasProvoke (g.snapshot o).keywords =
      KeywordAbility.hasProvoke (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasProvoke_eq_evalLayer6 g o

theorem snapshot_provokeCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.provokeCount (g.snapshot o).keywords =
      KeywordAbility.provokeCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_provokeCount_eq_evalLayer6 g o

end Game
end Mtg.Engine
