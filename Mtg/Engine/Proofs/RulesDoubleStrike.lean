import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.LayersLayer6

/-!
# CR 702.4 Double Strike Rule Proofs (`Mtg.Engine.Proofs.RulesDoubleStrike`)

Non-precompiled Tier-B kernel-checked formal proof suite for **CR 702.4 (Double strike)**
and the engine's two-combat-damage-step machinery, covering interactions with CR 101.2,
CR 113.6, CR 113.7a, CR 122.1b, CR 305.7, CR 510.1, CR 510.4, CR 612.2 / 613.1c,
CR 613.1a,f, CR 702.7a, and CR 708.2a:

- **CR 702.4a** (static ability modifying the combat damage step: AST /
  canonical name / `SimpleKeyword.ofName?` / `KeywordAbility.ofSimpleName?` /
  tag matching / strict distinctness from `SimpleKeyword.firstStrike` under
  `KeywordAbility.matchesTag` and `KeywordAbility.hasTag` (CR 702.4a / 702.7a) /
  direct empty `KeywordAbility.expand` / zero expanded triggers / Layer-3
  text-change invariance / `EventObject.hasSimpleKeyword ... .doubleStrike`
  LKI consistency)
- **CR 702.4e** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .doubleStrike ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_doubleStrike_count_le_one` /
  `currentKeywords_doubleStrike_count` whenever the base card or LKI snapshot
  has at most one printed double-strike instance)
- **CR 122.1b** (double-strike keyword counters:
  `CounterKind.doubleStrike.oracleName`,
  `CounterKind.doubleStrike.grantedKeyword?`,
  `CounterKind.grantedKeyword?_eq_doubleStrike_iff`,
  `CounterKind.doubleStrike_mem_keywordCounters`,
  `keywordCounterAbilities_hasDoubleStrike_iff`, and single-instance
  deduplication across arbitrary positive double-strike counter counts in
  `keywordCounterAbilities_doubleStrike_count`, plus distinctness from
  `CounterKind.firstStrike`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a** (battlefield-only
  zone scope, `resolveProtectionKeywords` and `baseKeywordsWithCounters`
  characterizations for LKI snapshots, face-down permanents, and face-up
  permanents, `hasDoubleStrike_lkiSnapshot`, `mkLayer6InitState` masked/count
  bounds, `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` double-strike
  semantics and `countSimple ≤ 1` preservation, `evalLayer6Fast` vs.
  `evalLayer6` agreement, and `Game.hasFirstStrike`'s helper decomposition
  `hasSimpleKeyword o .firstStrike || hasDoubleStrike o` alongside strict
  CR 702.4a / 702.7a keyword separation)
- **Combat-damage assignment selection, event-journal state & second-step
  scheduling** (`Game.combatHasFirstStrike`, `Game.creaturesAssigningCombatDamage`,
  `Game.checkCombatAssignmentBatch`, `Game.storeCombatAssignments`,
  `firstStrikeDamageDone`, `pendingRegularCombatDamage`,
  `firstStrikeAssignedThisCombat`, `Game.dealAssignedCombatDamageWith`, and
  `Game.stepTurnMachineWith`):
  - `mem_creaturesAssigningCombatDamage_secondStep_of_doubleStrike` (and its
    batch corollary `checkCombatAssignmentBatch_ok_secondStep_includes_doubleStrike`)
    directly establishes the CR 702.4b / 510.4 "currently have double strike"
    inclusion arm for the second combat damage step, and the turn-machine /
    `dealAssignedCombatDamageWith` / event-journal theorems establish how the
    engine schedules the second `.combatDamage` step before `.endOfCombat` and
    prevents a third combat damage step once `firstStrikeDamageDone = true`.
  - **Scope / timing note**: `Mtg.Engine` does not record a separate begin-of-step
    snapshot of which creatures had first strike or double strike as the first
    combat damage step began. Instead, `combatHasFirstStrike` and the first-step
    branch of `creaturesAssigningCombatDamage` inspect current `hasFirstStrike` /
    `hasDoubleStrike` while `firstStrikeDamageDone = false`, and the second-step
    branch inspects current `hasDoubleStrike` together with membership in the
    assignment journal `firstStrikeAssignedThisCombat` (reconstructed from
    `CombatEvent.damageAssigned true ...` batches). Accordingly, those theorems
    establish the engine's current-keyword and assignment-journal predicates
    rather than the CR 510.4 / 702.4b–d begin-of-step timing invariant or a
    dealt-damage premise.
-/

namespace Mtg.Engine

/-! ### Private `BEq`, Array & String Helpers for `Keyword.doubleStrike` -/

private theorem simpleKeyword_beq_doubleStrike_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.doubleStrike) = true ↔ sk = .doubleStrike := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem doubleStrike_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.doubleStrike == sk) = true ↔ sk = .doubleStrike := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_doubleStrike_iff (k : KeywordAbility) :
    (k == Keyword.doubleStrike) = true ↔ k = Keyword.doubleStrike := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.doubleStrike) = true ↔
      KeywordAbility.simple sk = .simple .doubleStrike
    rw [simpleKeyword_beq_doubleStrike_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem doubleStrike_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.doubleStrike == k) = true ↔ k = Keyword.doubleStrike := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.doubleStrike == sk) = true ↔
      KeywordAbility.simple sk = .simple .doubleStrike
    rw [doubleStrike_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_doubleStrike_symm (k : KeywordAbility) :
    (Keyword.doubleStrike == k) = (k == Keyword.doubleStrike) :=
  Bool.eq_iff_iff.mpr
    ((doubleStrike_beq_keyword_iff k).trans (keyword_beq_doubleStrike_iff k).symm)

private theorem list_countDoubleStrike_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.doubleStrike) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_doubleStrike_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .doubleStrike =
      KeywordAbility.countSimple ks .doubleStrike +
        if (k == Keyword.doubleStrike) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.doubleStrike) = true
  · simp [Keyword.doubleStrike] at hk ⊢
    simp [hk]
  · simp [Keyword.doubleStrike] at hk ⊢
    simp [hk]

private theorem hasDoubleStrike_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike ks = ks.toList.any (· == Keyword.doubleStrike) := by
  unfold KeywordAbility.hasDoubleStrike KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.doubleStrike == x) =
      (fun x : KeywordAbility => x == Keyword.doubleStrike) := by
    funext x
    exact keyword_beq_doubleStrike_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countDoubleStrike_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.doubleStrike) = false) :
    xs.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_doubleStrike_eq_zero_of_not_hasDoubleStrike
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDoubleStrike ks = false) :
    KeywordAbility.countSimple ks .doubleStrike = 0 := by
  rw [hasDoubleStrike_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDoubleStrike_eq_zero_of_any_false h

private theorem list_countDoubleStrike_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.doubleStrike) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.doubleStrike) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDoubleStrike_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.doubleStrike) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_doubleStrike_pos_of_hasDoubleStrike {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDoubleStrike ks = true) :
    0 < KeywordAbility.countSimple ks .doubleStrike := by
  rw [hasDoubleStrike_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDoubleStrike_pos_of_any_true h

private theorem list_filter_countDoubleStrike_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.doubleStrike) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDoubleStrike_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.doubleStrike) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDoubleStrike_foldl (rest.filter p) 1, list_countDoubleStrike_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_doubleStrike_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .doubleStrike ≤
      KeywordAbility.countSimple ks .doubleStrike := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countDoubleStrike_le ks.toList p

private theorem trimAscii_copy_eq_self_of_ends_non_ws_ds (s : String)
    (hhead : ∀ c, s.toList.head? = some c → c.isWhitespace = false)
    (hlast : ∀ c, s.toList.getLast? = some c → c.isWhitespace = false) :
    s.trimAscii.copy = s := by
  have hstart : s.startsWith Char.isWhitespace = false := by
    rw [String.startsWith_bool_eq_head?]
    cases hl : s.toList.head? with
    | none => rfl
    | some c => simp [hhead c hl]
  have hend : s.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    cases hl : s.toList.getLast? with
    | none => rfl
    | some c => simp [hlast c hl]
  change (s.toSlice.trimAsciiStart.trimAsciiEnd).copy = s
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice, String.dropWhile_eq_toSlice hstart,
    String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

/-! ### 1. CR 702.4a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.4a: Canonical Oracle text name of `SimpleKeyword.doubleStrike`. -/
theorem doubleStrike_oracleName : SimpleKeyword.doubleStrike.oracleName = "double strike" := rfl

/-- CR 702.4a: `SimpleKeyword.doubleStrike` belongs to `SimpleKeyword.all`. -/
theorem doubleStrike_mem_all : SimpleKeyword.doubleStrike ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.4a: `SimpleKeyword.ofName?` parses `"double strike"` to `some .doubleStrike`. -/
theorem doubleStrike_ofName? : SimpleKeyword.ofName? "double strike" = some .doubleStrike := by
  unfold SimpleKeyword.ofName?
  have htr : "double strike".trimAscii.copy = "double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws_ds "double strike" (by decide) (by decide)
  have hlow : "double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.4a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Double strike"` to
`some .doubleStrike`. -/
theorem doubleStrike_ofName?_title :
    SimpleKeyword.ofName? "Double strike" = some .doubleStrike := by
  unfold SimpleKeyword.ofName?
  have htr : "Double strike".trimAscii.copy = "Double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws_ds "Double strike" (by decide) (by decide)
  have hlow : "Double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.4e: Multiple instances of double strike on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem doubleStrike_not_cumulative : SimpleKeyword.doubleStrike.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.4a: Layer-3 text-changing effects leave `Keyword.doubleStrike`
unchanged. -/
theorem applyTextChanges_doubleStrike (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.doubleStrike = Keyword.doubleStrike := by
  change (if tcs.isEmpty then Keyword.doubleStrike else _) = Keyword.doubleStrike
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.4a: `KeywordAbility.ofSimpleName?` parses `"double strike"` to
`some Keyword.doubleStrike`. -/
theorem ofSimpleName?_doubleStrike :
    KeywordAbility.ofSimpleName? "double strike" = some Keyword.doubleStrike := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "double strike".trimAscii.copy = "double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws_ds "double strike" (by decide) (by decide)
  have hlow : "double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.doubleStrike_ofName?]
  rfl

/-- CR 702.4a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Double strike"` to
`some Keyword.doubleStrike`. -/
theorem ofSimpleName?_doubleStrike_title :
    KeywordAbility.ofSimpleName? "Double strike" = some Keyword.doubleStrike := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Double strike".trimAscii.copy = "Double strike" :=
    trimAscii_copy_eq_self_of_ends_non_ws_ds "Double strike" (by decide) (by decide)
  have hlow : "Double strike".map Char.toLower = "double strike" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.doubleStrike_ofName?]
  rfl

/-- CR 702.4a: `Keyword.doubleStrike` matches the simple keyword tag `.simple sk` if and only if
`sk = .doubleStrike`. -/
theorem matchesTag_doubleStrike_simple_iff (sk : SimpleKeyword) :
    Keyword.doubleStrike.matchesTag (.simple sk) = true ↔ sk = .doubleStrike := by
  change (SimpleKeyword.doubleStrike == sk) = true ↔ sk = .doubleStrike
  exact doubleStrike_beq_simpleKeyword_iff sk

/-- CR 702.4a: `Keyword.doubleStrike` never matches any parameterized keyword tag. -/
theorem matchesTag_doubleStrike_param (pt : ParamKeywordTag) :
    Keyword.doubleStrike.matchesTag (.param pt) = false := rfl

/-- CR 702.4a / 702.7a: Double strike and first strike are distinct keyword abilities—double strike
does not match `.simple .firstStrike` under `KeywordAbility.matchesTag` (CR 702.4b grants
first-step combat-damage assignment without granting the first strike keyword ability). -/
theorem matchesTag_doubleStrike_firstStrike :
    Keyword.doubleStrike.matchesTag (.simple .firstStrike) = false := rfl

/-- CR 702.4a / 702.7a: First strike does not match `.simple .doubleStrike` under
`KeywordAbility.matchesTag`. -/
theorem matchesTag_firstStrike_doubleStrike :
    Keyword.firstStrike.matchesTag (.simple .doubleStrike) = false := rfl

/-- CR 702.4a / 702.7a: A keyword array containing only `Keyword.doubleStrike` does not satisfy
`KeywordAbility.hasTag ... (.simple .firstStrike)`. -/
theorem hasTag_firstStrike_singleton_doubleStrike :
    KeywordAbility.hasTag #[Keyword.doubleStrike] (.simple .firstStrike) = false := by
  simp [KeywordAbility.hasTag, Keyword.doubleStrike, KeywordAbility.matchesTag]
  rfl

/-- CR 702.4a: `KeywordAbility.hasTag ks (.simple .doubleStrike)` agrees with
`KeywordAbility.hasDoubleStrike ks`. -/
theorem hasTag_doubleStrike_eq_hasDoubleStrike (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple .doubleStrike) = KeywordAbility.hasDoubleStrike ks := by
  unfold KeywordAbility.hasTag
  rw [hasDoubleStrike_eq_any_list, ← Array.any_toList]
  have hfun : (fun k : KeywordAbility => k.matchesTag (.simple .doubleStrike)) =
      (fun k : KeywordAbility => k == Keyword.doubleStrike) := by
    funext k
    cases k with
    | simple sk => rfl
    | _ => rfl
  exact congrArg (List.any ks.toList) hfun

/-- CR 702.4a: Double strike is a static ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_doubleStrike_empty :
    KeywordAbility.expand Keyword.doubleStrike = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.4a: Layer-3 text-changing effects neither add nor remove double strike
from any keyword array. -/
theorem hasDoubleStrike_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasDoubleStrike ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.doubleStrike) =
        (k == Keyword.doubleStrike) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.doubleStrike) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasDoubleStrike
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasDoubleStrike ks
  split
  · rfl
  · rw [hasDoubleStrike_eq_any_list, hasDoubleStrike_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.doubleStrike) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.doubleStrike) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.4a: Layer-3 text-changing effects preserve the exact number of
double-strike instances in any keyword array. -/
theorem countSimple_applyTextChanges_doubleStrike (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .doubleStrike =
      KeywordAbility.countSimple ks .doubleStrike := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.doubleStrike) =
        (k == Keyword.doubleStrike) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.doubleStrike) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .doubleStrike =
    KeywordAbility.countSimple ks .doubleStrike
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.doubleStrike) = true
          then n + 1 else n) =
        (if (k == Keyword.doubleStrike) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.doubleStrike) = true
            then n + 1 else n) =
        (fun n k => if (k == Keyword.doubleStrike) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.4e — Redundancy & Deduplication of Multiple Double Strike Instances -/

/-- CR 702.4e: Multiple instances of double strike on the same creature are redundant. -/
theorem doubleStrike_not_cumulative : Keyword.doubleStrike.isCumulative = false := rfl

/-- `KeywordAbility.hasDoubleStrike ks = true` if and only if `Keyword.doubleStrike ∈ ks`. -/
theorem hasDoubleStrike_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike ks = true ↔ Keyword.doubleStrike ∈ ks := by
  rw [hasDoubleStrike_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_doubleStrike_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.doubleStrike, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .doubleStrike` if and only if
`KeywordAbility.hasDoubleStrike ks = true`. -/
theorem countSimple_doubleStrike_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .doubleStrike ↔
      KeywordAbility.hasDoubleStrike ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasDoubleStrike ks with
    | true => rfl
    | false =>
      have hz := countSimple_doubleStrike_eq_zero_of_not_hasDoubleStrike h
      omega
  · exact countSimple_doubleStrike_pos_of_hasDoubleStrike

/-- CR 702.4e: Adding `Keyword.doubleStrike` to a keyword array that already has double strike is
a no-op. -/
theorem add_doubleStrike_of_hasDoubleStrike {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDoubleStrike ks = true) :
    KeywordAbility.add ks Keyword.doubleStrike = ks := by
  unfold add
  have hcont : ks.contains Keyword.doubleStrike = true := h
  simp [doubleStrike_not_cumulative, hcont]

/-- Adding `Keyword.doubleStrike` guarantees `hasDoubleStrike = true`. -/
theorem add_doubleStrike_hasDoubleStrike (ks : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.add ks Keyword.doubleStrike) = true := by
  by_cases h : KeywordAbility.hasDoubleStrike ks = true
  · rw [add_doubleStrike_of_hasDoubleStrike h]; exact h
  · have hfalse : ks.contains Keyword.doubleStrike = false := Bool.eq_false_iff.mpr h
    rw [hasDoubleStrike_iff_mem]
    unfold add
    simp only [doubleStrike_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasDoubleStrike = true` iff `ks` already had double strike or
`k = Keyword.doubleStrike`. -/
theorem add_hasDoubleStrike_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasDoubleStrike ks = true ∨ k = Keyword.doubleStrike := by
  rw [hasDoubleStrike_iff_mem, hasDoubleStrike_iff_mem]
  unfold add
  split
  · rw [Array.mem_push]
    exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
  · rename_i hnot
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hnot
    have hcont : ks.contains k = true := by
      cases hc : ks.contains k with
      | true => rfl
      | false => exact absurd hc hnot.2
    constructor
    · intro hm; exact Or.inl hm
    · rintro (hm | rfl)
      · exact hm
      · exact (hasDoubleStrike_iff_mem ks).mp hcont

/-- CR 702.4e: Merging two double-strike instances deduplicates to a single instance. -/
theorem merge_doubleStrike_dup :
    KeywordAbility.merge #[Keyword.doubleStrike] #[Keyword.doubleStrike] =
      #[Keyword.doubleStrike] := by
  have hds : KeywordAbility.hasDoubleStrike #[Keyword.doubleStrike] = true :=
    (hasDoubleStrike_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_doubleStrike_of_hasDoubleStrike hds]

/-- CR 702.4e: Merging `#[Keyword.doubleStrike]` into an array that already has double strike is
a no-op. -/
theorem merge_doubleStrike_of_hasDoubleStrike {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDoubleStrike ks = true) :
    KeywordAbility.merge ks #[Keyword.doubleStrike] = ks := by
  unfold merge
  simp [add_doubleStrike_of_hasDoubleStrike h]

private theorem foldl_add_hasDoubleStrike_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (xs.foldl add a) = true ↔
      KeywordAbility.hasDoubleStrike a = true ∨ Keyword.doubleStrike ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasDoubleStrike_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has double strike iff either input array has double strike. -/
theorem merge_hasDoubleStrike_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasDoubleStrike a = true ∨ KeywordAbility.hasDoubleStrike b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasDoubleStrike_iff, Array.mem_toList_iff,
    ← hasDoubleStrike_iff_mem]

/-- CR 702.4e: Adding `Keyword.doubleStrike` to an array with at most one double-strike instance
produces exactly one double-strike instance (never two). -/
theorem countSimple_add_doubleStrike_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.doubleStrike) .doubleStrike = 1 := by
  by_cases h : KeywordAbility.hasDoubleStrike ks = true
  · rw [add_doubleStrike_of_hasDoubleStrike h]
    have hpos := countSimple_doubleStrike_pos_of_hasDoubleStrike h
    omega
  · have hfalse : KeywordAbility.hasDoubleStrike ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_doubleStrike_eq_zero_of_not_hasDoubleStrike hfalse
    have hcont : ks.contains Keyword.doubleStrike = false := hfalse
    unfold add
    simp only [doubleStrike_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_doubleStrike_push, hz]
    have hbeq : (Keyword.doubleStrike == Keyword.doubleStrike) = true := rfl
    simp [hbeq]

/-- CR 702.4e: Adding any keyword `k` to an array with at most one double-strike instance
preserves `countSimple ... .doubleStrike ≤ 1`. -/
theorem countSimple_add_doubleStrike_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .doubleStrike ≤ 1 := by
  by_cases hk : (k == Keyword.doubleStrike) = true
  · have heq : k = Keyword.doubleStrike := (keyword_beq_doubleStrike_iff k).mp hk
    subst heq
    rw [countSimple_add_doubleStrike_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_doubleStrike_push]
      have hkF : (k == Keyword.doubleStrike) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.4e: Merging any keyword array `b` (even containing repeated double-strike entries) into
an array `a` with at most one double-strike instance never exceeds one double-strike instance. -/
theorem countSimple_merge_doubleStrike_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .doubleStrike ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_doubleStrike_le_one a k hle)

private theorem foldl_merge_hasDoubleStrike_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike (xss.foldl merge acc) = true ↔
      KeywordAbility.hasDoubleStrike acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasDoubleStrike ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasDoubleStrike_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hds⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hds⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hds⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hds)
      · exact Or.inr ⟨ys, hys, hds⟩

/-- `KeywordAbility.mergeAll kss` has double strike iff some input array in `kss` has double
strike. -/
theorem mergeAll_hasDoubleStrike_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasDoubleStrike (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasDoubleStrike ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasDoubleStrike_iff]
  have hempty : KeywordAbility.hasDoubleStrike #[] = false := by
    simp [KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.4e: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.doubleStrike` instance, regardless of how many double-strike entries appear across
`kss`. -/
theorem countSimple_mergeAll_doubleStrike_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .doubleStrike ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .doubleStrike ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .doubleStrike ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_doubleStrike_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.4a / 113.7a: `EventObject.hasSimpleKeyword o .doubleStrike` agrees with
`KeywordAbility.hasDoubleStrike` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_doubleStrike_eq_hasDoubleStrike (o : EventObject) :
    o.hasSimpleKeyword .doubleStrike = KeywordAbility.hasDoubleStrike o.keywords := rfl

/-- CR 702.4a / 113.7a: `EventObject.hasSimpleKeyword o .doubleStrike = true` if and only if
`Keyword.doubleStrike ∈ o.keywords`. -/
theorem hasSimpleKeyword_doubleStrike_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .doubleStrike = true ↔ Keyword.doubleStrike ∈ o.keywords :=
  KeywordAbility.hasDoubleStrike_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Double Strike Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.4a: Canonical Oracle name of `CounterKind.doubleStrike`. -/
theorem doubleStrike_oracleName : CounterKind.doubleStrike.oracleName = "double strike" := rfl

/-- CR 122.1b / 702.4a: A double-strike counter grants `Keyword.doubleStrike`. -/
theorem doubleStrike_grantedKeyword? :
    CounterKind.doubleStrike.grantedKeyword? = some Keyword.doubleStrike := rfl

/-- CR 122.1b / 702.4a / 702.7a: Only `CounterKind.doubleStrike` grants `Keyword.doubleStrike`
among all counter kinds (in particular, `CounterKind.firstStrike` does not grant double strike). -/
theorem grantedKeyword?_eq_doubleStrike_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.doubleStrike ↔ k = .doubleStrike := by
  cases k <;> simp [grantedKeyword?, Keyword.doubleStrike]

/-- CR 122.1b / 702.4a / 702.7a: A double-strike counter does not grant `Keyword.firstStrike`. -/
theorem doubleStrike_grantedKeyword?_ne_firstStrike :
    CounterKind.doubleStrike.grantedKeyword? ≠ some Keyword.firstStrike := by
  intro h
  cases h

/-- CR 122.1b: `(.doubleStrike, Keyword.doubleStrike)` is present in
`CounterKind.keywordCounters`. -/
theorem doubleStrike_mem_keywordCounters :
    (CounterKind.doubleStrike, Keyword.doubleStrike) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.doubleStrike]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_ds {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasDoubleStrike (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.doubleStrike ↔ p.1 = .doubleStrike) :
    KeywordAbility.hasDoubleStrike
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasDoubleStrike acc = true ∨
        ((.doubleStrike, Keyword.doubleStrike) ∈ entries ∧
          0 < o.status.counterCount .doubleStrike) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.doubleStrike ↔ q.1 = .doubleStrike :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.doubleStrike ↔ k = .doubleStrike := huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasDoubleStrike_iff]
      by_cases hk : k = .doubleStrike
      · subst hk
        have hkw : kw = Keyword.doubleStrike := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasDoubleStrike #[Keyword.doubleStrike] = true :=
          (KeywordAbility.hasDoubleStrike_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.doubleStrike_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.doubleStrike := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.doubleStrike, Keyword.doubleStrike) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoDs : KeywordAbility.hasDoubleStrike
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hds
          rw [KeywordAbility.hasDoubleStrike_iff_mem] at hds
          split at hds
          · exact hkw (Array.eq_of_mem_replicate hds).symm
          · rw [← Array.mem_toList_iff] at hds
            simp only [List.mem_singleton] at hds
            exact hkw hds.symm
        simp only [hnoDs, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .doubleStrike
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .doubleStrike) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.doubleStrike, Keyword.doubleStrike) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.4a: `keywordCounterAbilities o` grants `Keyword.doubleStrike` if and only if
`o` has at least one double-strike counter. -/
theorem keywordCounterAbilities_hasDoubleStrike_iff (o : GameObject) :
    KeywordAbility.hasDoubleStrike (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .doubleStrike := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .doubleStrike = 0 :=
      counterBag_count_eq_zero_of_isEmpty_ds hemp .doubleStrike
    simp [KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList,
        p.2 = Keyword.doubleStrike ↔ p.1 = .doubleStrike := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.doubleStrike])
    rw [foldl_keywordCounters_hasDoubleStrike o CounterKind.keywordCounters.toList #[] huniq]
    have hmem : (CounterKind.doubleStrike, Keyword.doubleStrike) ∈
        CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.doubleStrike_mem_keywordCounters
    simp [KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.4e: Regardless of how many double-strike counters are on `o`,
`keywordCounterAbilities o` contains `1` double-strike instance when `o` has at least one
double-strike counter and `0` otherwise. -/
theorem keywordCounterAbilities_doubleStrike_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .doubleStrike =
      if 0 < o.status.counterCount .doubleStrike then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .doubleStrike ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .doubleStrike ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .doubleStrike ≤ 1 by
        exact this CounterKind.keywordCounters.toList #[] (by decide)
      intro entries
      induction entries with
      | nil => intro acc hacc; exact hacc
      | cons p rest ih =>
        intro acc hacc
        rcases p with ⟨k, kw⟩
        simp only [List.foldl_cons]
        apply ih
        split
        · exact KeywordAbility.countSimple_merge_doubleStrike_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .doubleStrike
  · simp only [hpos, ↓reduceIte]
    have hds : KeywordAbility.hasDoubleStrike (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasDoubleStrike_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .doubleStrike :=
      (KeywordAbility.countSimple_doubleStrike_pos_iff _).mpr hds
    omega
  · simp only [hpos, ↓reduceIte]
    have hds : KeywordAbility.hasDoubleStrike (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr (fun h => hpos ((keywordCounterAbilities_hasDoubleStrike_iff o).mp h))
    exact countSimple_doubleStrike_eq_zero_of_not_hasDoubleStrike hds

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.4a: Double strike functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_doubleStrike (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.doubleStrike = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.4a: Any multiplicity of `Keyword.doubleStrike` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_doubleStrike_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.doubleStrike) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepDoubleStrike (src : GameObject) (cmdId? : Option ColorSet)
    (dropUnchosen : Bool) (acc : Array KeywordAbility) (k : KeywordAbility) :
    Array KeywordAbility :=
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

private theorem hasDoubleStrike_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDoubleStrike (a.push k) =
      (KeywordAbility.hasDoubleStrike a || (k == Keyword.doubleStrike)) := by
  rw [hasDoubleStrike_eq_any_list, hasDoubleStrike_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepDoubleStrike_hasDoubleStrike (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasDoubleStrike
        (resolveProtStepDoubleStrike src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasDoubleStrike acc || (k == Keyword.doubleStrike)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasDoubleStrike
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasDoubleStrike a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasDoubleStrike_push]
        change (KeywordAbility.hasDoubleStrike a || false) = KeywordAbility.hasDoubleStrike a
        exact Bool.or_false _
  unfold resolveProtStepDoubleStrike
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.doubleStrike) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasDoubleStrike_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasDoubleStrike_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasDoubleStrike_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasDoubleStrike_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.doubleStrike) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasDoubleStrike_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasDoubleStrike_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasDoubleStrike_push]; exact Bool.or_false _
  | _ => exact hasDoubleStrike_push acc _

private theorem resolveProtectionKeywords_foldl_hasDoubleStrike (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasDoubleStrike
        (ks.foldl (resolveProtStepDoubleStrike src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasDoubleStrike acc || ks.any (· == Keyword.doubleStrike)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepDoubleStrike_hasDoubleStrike, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.doubleStrike`. -/
theorem resolveProtectionKeywords_hasDoubleStrike (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasDoubleStrike (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasDoubleStrike ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDoubleStrike src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasDoubleStrike, hasDoubleStrike_eq_any_list ks]
  have hempty : KeywordAbility.hasDoubleStrike #[] = false := by
    simp [KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepDoubleStrike_countSimple_doubleStrike (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
        (resolveProtStepDoubleStrike src cmdId? dropUnchosen acc k) .doubleStrike =
      KeywordAbility.countSimple acc .doubleStrike +
        if (k == Keyword.doubleStrike) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .doubleStrike =
        KeywordAbility.countSimple a .doubleStrike := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_doubleStrike_push]
        change KeywordAbility.countSimple a .doubleStrike + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepDoubleStrike
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.doubleStrike) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.doubleStrike) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_doubleStrike_push]; exact Nat.add_zero _
  | _ => exact countSimple_doubleStrike_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_doubleStrike (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepDoubleStrike src cmdId? dropUnchosen) acc) .doubleStrike =
      KeywordAbility.countSimple acc .doubleStrike +
        ks.foldl (fun n k => if k == Keyword.doubleStrike then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepDoubleStrike_countSimple_doubleStrike]
    by_cases hk : (k == Keyword.doubleStrike) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDoubleStrike_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.doubleStrike`. -/
theorem resolveProtectionKeywords_countSimple_doubleStrike (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .doubleStrike =
      KeywordAbility.countSimple ks .doubleStrike := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDoubleStrike src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_doubleStrike]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.4a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded double-strike status. -/
theorem baseKeywordsWithCounters_lki_hasDoubleStrike (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasDoubleStrike (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDoubleStrike o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasDoubleStrike o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.4a: A face-down masked non-LKI object has no printed double strike
in `baseKeywordsWithCounters`; it has double strike there iff it has a double-strike counter. -/
theorem baseKeywordsWithCounters_faceDown_hasDoubleStrike_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasDoubleStrike (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .doubleStrike := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasDoubleStrike_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.4a: A face-up non-LKI object has double strike in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has double strike or it has a
double-strike counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasDoubleStrike_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasDoubleStrike (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasDoubleStrike (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .doubleStrike := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasDoubleStrike_iff, resolveProtectionKeywords_hasDoubleStrike,
    keywordCounterAbilities_hasDoubleStrike_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasDoubleStrike_applyTextChanges]

/-- CR 113.7a / 702.4a: On an LKI snapshot, `Game.hasDoubleStrike` evaluates directly to
`KeywordAbility.hasDoubleStrike o.printed.keywords`. -/
theorem hasDoubleStrike_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasDoubleStrike o = KeywordAbility.hasDoubleStrike o.printed.keywords := by
  unfold hasDoubleStrike hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasDoubleStrike o o.printed.keywords false

/-- CR 613.1f / 702.4a: `"loses all abilities"` (`AbilityRemoval.all`) removes double strike. -/
theorem applyLayer6Removal_all_hasDoubleStrike (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasDoubleStrike (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.4a: `"loses indestructible"` leaves double strike untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasDoubleStrike (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasDoubleStrike
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasDoubleStrike st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDoubleStrike_iff_mem, KeywordAbility.hasDoubleStrike_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f: `"loses [keywords]"` (`AbilityRemoval.loseKeywords`) removes `Keyword.doubleStrike`
from a `Layer6State` when `Keyword.doubleStrike ∈ ks` (with `trackKw = true`). -/
theorem applyLayer6Removal_loseDoubleStrike_hasDoubleStrike (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.doubleStrike ∈ ks) :
    KeywordAbility.hasDoubleStrike
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hds
  rw [KeywordAbility.hasDoubleStrike_iff_mem, Array.mem_filter] at hds
  rcases hds with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.doubleStrike (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.4a / 702.7a: `"loses [keywords]"` leaves `Keyword.doubleStrike` untouched in
a `Layer6State` when `Keyword.doubleStrike ∉ ks` (in particular, `"loses first strike"` does not
remove double strike because they are distinct keyword abilities). -/
theorem applyLayer6Removal_loseKeywords_preserves_doubleStrike (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.doubleStrike ∉ ks) :
    KeywordAbility.hasDoubleStrike
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasDoubleStrike st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDoubleStrike_iff_mem, KeywordAbility.hasDoubleStrike_iff_mem,
      Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk =>
        have hsk : sk = .doubleStrike := (simpleKeyword_beq_doubleStrike_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.4e: Layer-6 ability removals never increase the count of double-strike
instances. -/
theorem applyLayer6Removal_countSimple_doubleStrike_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .doubleStrike ≤
      KeywordAbility.countSimple st.kw .doubleStrike := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_doubleStrike_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_doubleStrike_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .doubleStrike ≤ _
    exact Nat.zero_le _

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains `Keyword.doubleStrike` adds double strike
to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasDoubleStrike_of_addDoubleStrike (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasDoubleStrike e.addKw = true) :
    KeywordAbility.hasDoubleStrike (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDoubleStrike_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDoubleStrike_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDoubleStrike_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.4e: Applying any Layer-6 entry preserves the single-instance double-strike
bound `countSimple ... .doubleStrike ≤ 1`. -/
theorem applyLayer6Entry_countSimple_doubleStrike_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .doubleStrike ≤
      1 := by
  have hbase : KeywordAbility.countSimple
      (applyLayer6Removal trackKw isOnBf e.rem cur).kw .doubleStrike ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_doubleStrike_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_doubleStrike_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_doubleStrike_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_doubleStrike_le_one _ _ hbase

/-- CR 613.1f / 702.4a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasDoubleStrike`. -/
theorem evalLayer6Fast_hasDoubleStrike_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasDoubleStrike (g.evalLayer6Fast o).kw =
      KeywordAbility.hasDoubleStrike (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasDoubleStrike (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed double strike. -/
theorem mkLayer6InitState_masked_hasDoubleStrike (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDoubleStrike
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasDoubleStrike, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.4e: `mkLayer6InitState` produces at most as many double-strike instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_doubleStrike_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .doubleStrike ≤
      KeywordAbility.countSimple bc.keywords .doubleStrike := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_doubleStrike]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_doubleStrike]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.4e: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of double-strike instances. -/
theorem finalizeLayer6State_countSimple_doubleStrike_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      .doubleStrike ≤
      KeywordAbility.countSimple st.kw .doubleStrike := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_doubleStrike_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_doubleStrike_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_doubleStrike_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.4e: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .doubleStrike ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_doubleStrike_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .doubleStrike ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .doubleStrike ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_doubleStrike_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.4e: `runLayer6Entries` preserves `countSimple ... .doubleStrike ≤ 1` whenever
`initState` has at most one double-strike instance and `finalize` does not increase double-strike
count. -/
theorem runLayer6Entries_countSimple_doubleStrike_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .doubleStrike ≤
      KeywordAbility.countSimple s.kw .doubleStrike)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .doubleStrike ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .doubleStrike ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_doubleStrike_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_doubleStrike_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.4e: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
double-strike instance on any object whose base card (or LKI snapshot) has at most one printed
double-strike instance (`hle`), regardless of double-strike counters, Auras, Equipment, static
abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_doubleStrike_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .doubleStrike ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
          (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .doubleStrike ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_doubleStrike]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc :
          (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
            g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_doubleStrike_le_one
      · intro s
        exact finalizeLayer6State_countSimple_doubleStrike_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_doubleStrike_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.4e / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.doubleStrike`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed double-strike instance
(`hle`). -/
theorem evalLayer6Fast_doubleStrike_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .doubleStrike ≤ 1 :=
  evalLayer6Aux_countSimple_doubleStrike_le_one g false .full 2 o hle

/-- CR 702.4e / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.doubleStrike`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed double-strike instance
(`hle`). -/
theorem evalLayer6_doubleStrike_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .doubleStrike ≤ 1 :=
  evalLayer6Aux_countSimple_doubleStrike_le_one g true .full 2 o hle

/-- CR 702.4e / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.doubleStrike`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed double-strike instance
(`hle`). -/
theorem currentKeywords_doubleStrike_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .doubleStrike ≤ 1 :=
  evalLayer6Aux_countSimple_doubleStrike_le_one g false .keywords 2 o hle

/-- CR 702.4e / 613.1f: Exact double-strike instance count in `Game.currentKeywords g o` (`1` if
`g.hasDoubleStrike o = true` and `0` if `g.hasDoubleStrike o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed double-strike instance (`hle`). -/
theorem currentKeywords_doubleStrike_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .doubleStrike ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .doubleStrike =
      if g.hasDoubleStrike o then 1 else 0 := by
  have hbound := currentKeywords_doubleStrike_count_le_one g o hle
  cases hds : g.hasDoubleStrike o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .doubleStrike :=
      (KeywordAbility.countSimple_doubleStrike_pos_iff _).mpr hds
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_doubleStrike_eq_zero_of_not_hasDoubleStrike hds

/-- Engine helper relation (`Layers/Layer56.lean`): `Game.hasFirstStrike` is a combat-step helper
returning `hasSimple kw .firstStrike || hasSimple kw .doubleStrike`; accordingly any object with
`g.hasDoubleStrike o = true` also satisfies `g.hasFirstStrike o = true`, while strict CR 702.4a /
702.7a keyword identity queries (`KeywordAbility.hasTag ... (.simple .firstStrike)` /
`g.hasSimpleKeyword o .firstStrike`) remain independent of `Keyword.doubleStrike`. -/
theorem hasFirstStrike_of_hasDoubleStrike (g : Game) (o : GameObject)
    (hds : g.hasDoubleStrike o = true) :
    g.hasFirstStrike o = true := by
  unfold hasFirstStrike
  unfold hasDoubleStrike hasSimpleKeyword at hds
  simp [hds]

/-- Engine helper decomposition (`Layers/Layer56.lean`): `Game.hasFirstStrike` decomposes into
strict `hasSimpleKeyword o .firstStrike` or `hasDoubleStrike o`. -/
theorem hasFirstStrike_eq_simple_or_doubleStrike (g : Game) (o : GameObject) :
    g.hasFirstStrike o = (g.hasSimpleKeyword o .firstStrike || g.hasDoubleStrike o) := rfl

/-! ### 5. Combat Detection & Assignment Selection (Current-Keyword & Assignment-Journal Predicates)

Note on timing scope relative to CR 510.4 and CR 702.4b–d:
CR 510.4 and CR 702.4b fix both assigning sets when the first combat damage step begins (only
creatures with first strike or double strike as that step begins assign in the first step;
remaining attackers and blockers that had neither as that step began, plus remaining attackers and
blockers that currently have double strike, assign in the second step). `Mtg.Engine` does not
snapshot a separate begin-of-step set; instead, `combatHasFirstStrike` and the first-step branch of
`creaturesAssigningCombatDamage` check current `hasFirstStrike` / `hasDoubleStrike` while
`firstStrikeDamageDone = false`, and the second-step branch combines current `hasDoubleStrike` with
assignment-journal membership in `firstStrikeAssignedThisCombat`. Among the theorems below,
`mem_creaturesAssigningCombatDamage_secondStep_of_doubleStrike` directly establishes the CR 702.4b
/ 510.4 "currently have double strike" arm; the remaining theorems establish the exact
current-keyword and assignment-journal predicates implemented by the engine and do not establish
begin-of-step snapshotting or dealt-damage history. -/

/-- `Game.combatHasFirstStrike` holds if and only if at least one attacking or blocking creature on
the battlefield currently satisfies `g.hasFirstStrike` or `g.hasDoubleStrike` (current-keyword
query; does not establish the CR 510.4 / 702.4b begin-of-step timing test). -/
theorem combatHasFirstStrike_iff (g : Game) :
    g.combatHasFirstStrike = true ↔
      ∃ o ∈ g.battlefield,
        g.isCreature o = true ∧
          (g.hasFirstStrike o = true ∨ g.hasDoubleStrike o = true) ∧
          (o.status.attacking = true ∨ o.status.blocking.isEmpty = false) := by
  unfold combatHasFirstStrike
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨o, hmem, hcond⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
    exact ⟨o, Array.mem_toList_iff.mp hmem, hcond.1.1, hcond.1.2, hcond.2⟩
  · rintro ⟨o, hmem, hcr, hfsds, hcomb⟩
    refine ⟨o, Array.mem_toList_iff.mpr hmem, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    exact ⟨⟨hcr, hfsds⟩, hcomb⟩

/-- An attacking creature on the battlefield that currently has `g.hasDoubleStrike o = true` makes
`Game.combatHasFirstStrike = true`. -/
theorem combatHasFirstStrike_of_attacking_doubleStrike (g : Game) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hatk : o.status.attacking = true) (hds : g.hasDoubleStrike o = true) :
    g.combatHasFirstStrike = true :=
  (combatHasFirstStrike_iff g).mpr ⟨o, hbf, hcr, Or.inr hds, Or.inl hatk⟩

/-- A blocking creature on the battlefield that currently has `g.hasDoubleStrike o = true` makes
`Game.combatHasFirstStrike = true`. -/
theorem combatHasFirstStrike_of_blocking_doubleStrike (g : Game) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hblk : o.status.blocking.isEmpty = false) (hds : g.hasDoubleStrike o = true) :
    g.combatHasFirstStrike = true :=
  (combatHasFirstStrike_iff g).mpr ⟨o, hbf, hcr, Or.inr hds, Or.inr hblk⟩

/-- When no attacking or blocking creature on the battlefield currently satisfies `hasFirstStrike`
or `hasDoubleStrike`, `Game.combatHasFirstStrike = false` (non-combat creatures with double strike
do not make it `true`). -/
theorem combatHasFirstStrike_false_of_none_in_combat (g : Game)
    (hnone : ∀ o ∈ g.battlefield,
      g.isCreature o = true →
      (o.status.attacking = true ∨ o.status.blocking.isEmpty = false) →
      g.hasFirstStrike o = false ∧ g.hasDoubleStrike o = false) :
    g.combatHasFirstStrike = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  rcases (combatHasFirstStrike_iff g).mp htrue with ⟨o, hbf, hcr, hfsds, hcomb⟩
  rcases hnone o hbf hcr hcomb with ⟨hnoFs, hnoDs⟩
  rcases hfsds with hfs | hds
  · exact Bool.noConfusion (hnoFs.symm.trans hfs)
  · exact Bool.noConfusion (hnoDs.symm.trans hds)

/-- When `g.combatHasFirstStrike = false` and `g.firstStrikeAssignedThisCombat.isEmpty = true`,
`Game.creaturesAssigningCombatDamage` returns every attacking (or blocking) creature on the
battlefield. -/
theorem creaturesAssigningCombatDamage_normal_eq (g : Game) (forAttackers : Bool)
    (hnoFs : g.combatHasFirstStrike = false)
    (hnoPrev : g.firstStrikeAssignedThisCombat.isEmpty = true) :
    g.creaturesAssigningCombatDamage forAttackers =
      if forAttackers then
        g.battlefield.filter (fun o => g.isCreature o && o.status.attacking)
      else
        g.battlefield.filter (fun o => g.isCreature o && !o.status.blocking.isEmpty) := by
  unfold creaturesAssigningCombatDamage
  simp [hnoFs, hnoPrev]

/-- While `g.combatHasFirstStrike = true` and `g.firstStrikeDamageDone = false`,
`Game.creaturesAssigningCombatDamage` filters attacking (or blocking) creatures by current
`g.hasFirstStrike o || g.hasDoubleStrike o` (a current-keyword query rather than a CR 510.4 /
702.4b begin-of-step snapshot). -/
theorem creaturesAssigningCombatDamage_firstStep_eq (g : Game) (forAttackers : Bool)
    (hfs : g.combatHasFirstStrike = true) (hnotDone : g.firstStrikeDamageDone = false) :
    g.creaturesAssigningCombatDamage forAttackers =
      (if forAttackers then
        g.battlefield.filter (fun o => g.isCreature o && o.status.attacking)
      else
        g.battlefield.filter (fun o => g.isCreature o && !o.status.blocking.isEmpty)).filter
        (fun o => g.hasFirstStrike o || g.hasDoubleStrike o) := by
  unfold creaturesAssigningCombatDamage
  simp [hfs, hnotDone]

/-- Membership characterization of `Game.creaturesAssigningCombatDamage` while
`g.combatHasFirstStrike = true` and `g.firstStrikeDamageDone = false`: an object is included if and
only if it is an attacking (or blocking) creature on the battlefield currently satisfying
`g.hasFirstStrike` or `g.hasDoubleStrike` (current-keyword predicate, not a begin-of-step
snapshot). -/
theorem mem_creaturesAssigningCombatDamage_firstStep_iff (g : Game) (forAttackers : Bool)
    (o : GameObject)
    (hfs : g.combatHasFirstStrike = true) (hnotDone : g.firstStrikeDamageDone = false) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers ↔
      o ∈ g.battlefield ∧ g.isCreature o = true ∧
        (if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false) ∧
        (g.hasFirstStrike o = true ∨ g.hasDoubleStrike o = true) := by
  rw [creaturesAssigningCombatDamage_firstStep_eq g forAttackers hfs hnotDone]
  cases forAttackers with
  | true =>
    simp only [↓reduceIte, Array.mem_filter, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨fun ⟨⟨hbf, hcr, hatk⟩, hkw⟩ => ⟨hbf, hcr, hatk, hkw⟩,
      fun ⟨hbf, hcr, hatk, hkw⟩ => ⟨⟨hbf, hcr, hatk⟩, hkw⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_filter, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true']
    exact ⟨fun ⟨⟨hbf, hcr, hblk⟩, hkw⟩ => ⟨hbf, hcr, hblk, hkw⟩,
      fun ⟨hbf, hcr, hblk, hkw⟩ => ⟨⟨hbf, hcr, hblk⟩, hkw⟩⟩

/-- While `g.firstStrikeDamageDone = false`, an attacking creature on the battlefield that currently
has double strike (`g.hasDoubleStrike o = true`) belongs to `g.creaturesAssigningCombatDamage true`
(current-keyword predicate). -/
theorem mem_creaturesAssigningCombatDamage_firstStep_of_attacking_doubleStrike (g : Game)
    (o : GameObject) (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hatk : o.status.attacking = true) (hds : g.hasDoubleStrike o = true)
    (hnotDone : g.firstStrikeDamageDone = false) :
    o ∈ g.creaturesAssigningCombatDamage true := by
  have hfs := combatHasFirstStrike_of_attacking_doubleStrike g o hbf hcr hatk hds
  exact (mem_creaturesAssigningCombatDamage_firstStep_iff g true o hfs hnotDone).mpr
    ⟨hbf, hcr, hatk, Or.inr hds⟩

/-- While `g.firstStrikeDamageDone = false`, a blocking creature on the battlefield that currently
has double strike (`g.hasDoubleStrike o = true`) belongs to
`g.creaturesAssigningCombatDamage false` (current-keyword predicate). -/
theorem mem_creaturesAssigningCombatDamage_firstStep_of_blocking_doubleStrike (g : Game)
    (o : GameObject) (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hblk : o.status.blocking.isEmpty = false) (hds : g.hasDoubleStrike o = true)
    (hnotDone : g.firstStrikeDamageDone = false) :
    o ∈ g.creaturesAssigningCombatDamage false := by
  have hfs := combatHasFirstStrike_of_blocking_doubleStrike g o hbf hcr hblk hds
  exact (mem_creaturesAssigningCombatDamage_firstStep_iff g false o hfs hnotDone).mpr
    ⟨hbf, hcr, hblk, Or.inr hds⟩

/-- While `g.combatHasFirstStrike = true` and `g.firstStrikeDamageDone = false`, a creature with
current `g.hasFirstStrike o = false` and `g.hasDoubleStrike o = false` is excluded from
`g.creaturesAssigningCombatDamage forAttackers`. -/
theorem not_mem_creaturesAssigningCombatDamage_firstStep_of_neither (g : Game)
    (forAttackers : Bool) (o : GameObject)
    (hfs : g.combatHasFirstStrike = true) (hnotDone : g.firstStrikeDamageDone = false)
    (hnoFs : g.hasFirstStrike o = false) (hnoDs : g.hasDoubleStrike o = false) :
    o ∉ g.creaturesAssigningCombatDamage forAttackers := by
  intro hmem
  rcases (mem_creaturesAssigningCombatDamage_firstStep_iff g forAttackers o hfs hnotDone).mp hmem
    with ⟨_, _, _, hkw⟩
  rcases hkw with h1 | h2
  · exact Bool.noConfusion (hnoFs.symm.trans h1)
  · exact Bool.noConfusion (hnoDs.symm.trans h2)

/-- When `g.firstStrikeDamageDone = true`, `Game.creaturesAssigningCombatDamage` always filters the
remaining attackers (or blockers) by assignment-journal membership in
`g.firstStrikeAssignedThisCombat` combined with current `g.hasDoubleStrike`—even when
`g.combatHasFirstStrike = false`. This characterizes the engine's assignment-journal plus
current-keyword filter rather than a CR 510.4 / 702.4b begin-of-step snapshot. -/
theorem creaturesAssigningCombatDamage_secondStep_eq (g : Game) (forAttackers : Bool)
    (hdone : g.firstStrikeDamageDone = true) :
    g.creaturesAssigningCombatDamage forAttackers =
      (if forAttackers then
        g.battlefield.filter (fun o => g.isCreature o && o.status.attacking)
      else
        g.battlefield.filter (fun o => g.isCreature o && !o.status.blocking.isEmpty)).filter
        (fun o =>
          if g.firstStrikeAssignedThisCombat.any (· == o.id) then
            g.hasDoubleStrike o
          else
            true) := by
  unfold creaturesAssigningCombatDamage
  dsimp only
  by_cases hcond : (!g.combatHasFirstStrike && g.firstStrikeAssignedThisCombat.isEmpty) = true
  · simp only [hcond, ↓reduceIte]
    have hemp : g.firstStrikeAssignedThisCombat.isEmpty = true := (Bool.and_eq_true _ _).mp hcond |>.2
    have hsz : g.firstStrikeAssignedThisCombat.size = 0 := by simpa [Array.isEmpty] using hemp
    have hnil : g.firstStrikeAssignedThisCombat = #[] := Array.eq_empty_of_size_eq_zero hsz
    rw [hnil]
    have hfilt : ∀ xs : Array GameObject,
        xs.filter (fun o =>
          if (#[] : Array ObjectId).any (· == o.id) then g.hasDoubleStrike o else true) = xs := by
      intro xs
      apply Array.ext'
      rw [Array.toList_filter]
      induction xs.toList with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.filter_cons]
        have hany : (#[] : Array ObjectId).any (· == x.id) = false := by simp
        simp only [hany, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (List.cons x) ih
    exact (hfilt _).symm
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, hdone, Bool.not_true]

private theorem objectId_beq_iff (a b : ObjectId) : (a == b) = true ↔ a = b := by
  cases a with
  | mk x =>
    cases b with
    | mk y =>
      change (x == y) = true ↔ ObjectId.mk x = ObjectId.mk y
      rw [beq_iff_eq]
      exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem array_any_objectId_eq_iff (ids : Array ObjectId) (id : ObjectId) :
    ids.any (· == id) = true ↔ id ∈ ids := by
  rw [← Array.any_toList, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨x, hmem, hbeq⟩
    rw [(objectId_beq_iff x id).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨id, hmem, (objectId_beq_iff id id).mpr rfl⟩

/-- Exact membership characterization of `Game.creaturesAssigningCombatDamage` when
`g.firstStrikeDamageDone = true`: an object is included if and only if it is a remaining attacking
(or blocking) creature on the battlefield and, whenever `o.id ∈ g.firstStrikeAssignedThisCombat`,
it currently satisfies `g.hasDoubleStrike o = true`. This proves the engine's assignment-journal
plus current-keyword predicate rather than the CR 510.4 / 702.4b begin-of-step timing test. -/
theorem mem_creaturesAssigningCombatDamage_secondStep_iff (g : Game) (forAttackers : Bool)
    (o : GameObject) (hdone : g.firstStrikeDamageDone = true) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers ↔
      o ∈ g.battlefield ∧ g.isCreature o = true ∧
        (if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false) ∧
        (o.id ∈ g.firstStrikeAssignedThisCombat → g.hasDoubleStrike o = true) := by
  rw [creaturesAssigningCombatDamage_secondStep_eq g forAttackers hdone]
  have hpred : (if g.firstStrikeAssignedThisCombat.any (· == o.id) then g.hasDoubleStrike o
      else true) = true ↔ (o.id ∈ g.firstStrikeAssignedThisCombat → g.hasDoubleStrike o = true) := by
    by_cases hmem : o.id ∈ g.firstStrikeAssignedThisCombat
    · have hany : g.firstStrikeAssignedThisCombat.any (· == o.id) = true :=
        (array_any_objectId_eq_iff _ _).mpr hmem
      simp [hany, hmem]
    · have hany : g.firstStrikeAssignedThisCombat.any (· == o.id) = false :=
        Bool.eq_false_iff.mpr (fun h => hmem ((array_any_objectId_eq_iff _ _).mp h))
      simp [hany, hmem]
  cases forAttackers with
  | true =>
    simp only [↓reduceIte, Array.mem_filter, Bool.and_eq_true, hpred]
    exact ⟨fun ⟨⟨hbf, hcr, hatk⟩, hp⟩ => ⟨hbf, hcr, hatk, hp⟩,
      fun ⟨hbf, hcr, hatk, hp⟩ => ⟨⟨hbf, hcr, hatk⟩, hp⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true', hpred]
    exact ⟨fun ⟨⟨hbf, hcr, hblk⟩, hp⟩ => ⟨hbf, hcr, hblk, hp⟩,
      fun ⟨hbf, hcr, hblk, hp⟩ => ⟨⟨hbf, hcr, hblk⟩, hp⟩⟩

/-- When `g.firstStrikeDamageDone = true`, for any remaining attacking (or blocking) creature on the
battlefield whose id is recorded in `g.firstStrikeAssignedThisCombat`, membership in
`g.creaturesAssigningCombatDamage forAttackers` holds if and only if current
`g.hasDoubleStrike o = true`. This establishes the engine's assignment-journal plus current-keyword
biconditional (not CR 510.4 / 702.4b–d begin-of-step snapshotting or dealt-damage history). -/
theorem mem_creaturesAssigningCombatDamage_secondStep_of_assigned_iff (g : Game)
    (forAttackers : Bool) (o : GameObject)
    (hdone : g.firstStrikeDamageDone = true)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (hprev : o.id ∈ g.firstStrikeAssignedThisCombat) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers ↔ g.hasDoubleStrike o = true := by
  rw [mem_creaturesAssigningCombatDamage_secondStep_iff g forAttackers o hdone]
  exact ⟨fun ⟨_, _, _, hdsImp⟩ => hdsImp hprev, fun hds => ⟨hbf, hcr, hrole, fun _ => hds⟩⟩

/-- CR 702.4b / 510.4 ("currently have double strike" arm): When `g.firstStrikeDamageDone = true`,
any remaining attacking (or blocking) creature on the battlefield that currently has double strike
(`g.hasDoubleStrike o = true`) is included in `g.creaturesAssigningCombatDamage forAttackers`,
regardless of whether `o.id ∈ g.firstStrikeAssignedThisCombat`. -/
theorem mem_creaturesAssigningCombatDamage_secondStep_of_doubleStrike (g : Game)
    (forAttackers : Bool) (o : GameObject)
    (hdone : g.firstStrikeDamageDone = true)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (hds : g.hasDoubleStrike o = true) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers :=
  (mem_creaturesAssigningCombatDamage_secondStep_iff g forAttackers o hdone).mpr
    ⟨hbf, hcr, hrole, fun _ => hds⟩

/-- When `g.firstStrikeDamageDone = true`, a remaining attacking (or blocking) creature on the
battlefield that has first strike (`g.hasSimpleKeyword o .firstStrike = true`), is recorded in
`g.firstStrikeAssignedThisCombat`, and currently has double strike (`g.hasDoubleStrike o = true`)
is included in `g.creaturesAssigningCombatDamage forAttackers`. (Engine-level assignment-journal +
current-keyword counterpart related to CR 702.4d; does not establish begin-of-step timing or that
combat damage was dealt in the first step.) -/
theorem mem_creaturesAssigningCombatDamage_secondStep_of_assigned_firstStrike_and_doubleStrike
    (g : Game) (forAttackers : Bool) (o : GameObject)
    (hdone : g.firstStrikeDamageDone = true)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (_hfs : g.hasSimpleKeyword o .firstStrike = true)
    (hprev : o.id ∈ g.firstStrikeAssignedThisCombat)
    (hds : g.hasDoubleStrike o = true) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers :=
  (mem_creaturesAssigningCombatDamage_secondStep_of_assigned_iff g forAttackers o hdone hbf hcr
    hrole hprev).mpr hds

/-- When `g.firstStrikeDamageDone = true`, a creature whose id is recorded in
`g.firstStrikeAssignedThisCombat` and whose current `g.hasDoubleStrike o = false` is excluded from
`g.creaturesAssigningCombatDamage forAttackers`. (Engine-level assignment-journal + current-keyword
counterpart related to CR 702.4c; only excludes ids recorded in `CombatEvent.damageAssigned true`
and does not establish CR 510.4 / 702.4c begin-of-step timing if double strike was lost before the
assignment batch was stored.) -/
theorem not_mem_creaturesAssigningCombatDamage_secondStep_of_assigned_without_doubleStrike
    (g : Game) (forAttackers : Bool) (o : GameObject)
    (hdone : g.firstStrikeDamageDone = true)
    (hprev : o.id ∈ g.firstStrikeAssignedThisCombat)
    (hnoDs : g.hasDoubleStrike o = false) :
    o ∉ g.creaturesAssigningCombatDamage forAttackers := by
  intro hmem
  rcases (mem_creaturesAssigningCombatDamage_secondStep_iff g forAttackers o hdone).mp hmem
    with ⟨_, _, _, hdsImp⟩
  exact Bool.noConfusion (hnoDs.symm.trans (hdsImp hprev))

/-- When `g.firstStrikeDamageDone = true`, any remaining attacking (or blocking) creature on the
battlefield whose id is not recorded in `g.firstStrikeAssignedThisCombat` is included in
`g.creaturesAssigningCombatDamage forAttackers` regardless of `g.hasDoubleStrike o`. (Proves the
engine's assignment-journal exclusion test, not the CR 510.4 / 702.4b begin-of-step "had neither
first strike nor double strike as that step began" test.) -/
theorem mem_creaturesAssigningCombatDamage_secondStep_of_not_assigned (g : Game)
    (forAttackers : Bool) (o : GameObject)
    (hdone : g.firstStrikeDamageDone = true)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (hnotPrev : o.id ∉ g.firstStrikeAssignedThisCombat) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers :=
  (mem_creaturesAssigningCombatDamage_secondStep_iff g forAttackers o hdone).mpr
    ⟨hbf, hcr, hrole, fun hmem => absurd hmem hnotPrev⟩

/-! ### 6. Event-Journal State, Assignment Recording & Second Combat Damage Step Scheduling -/

private theorem range_forIn'_zero_done {β : Type} (n : Nat) (init : β)
    (f : (i : Nat) → i ∈ [:n] → β → Id (ForInStep β))
    (hpos : 0 < n) (r : β)
    (h0 : ∀ hmem : 0 ∈ [:n], f 0 hmem init = pure (.done r)) :
    forIn' [:n] init f = pure r := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  cases n with
  | zero => omega
  | succ m =>
    have hsz : ([:(m + 1)] : Std.Legacy.Range).size = m + 1 := by simp [Std.Legacy.Range.size]
    simp only [hsz, List.range'_succ, List.forIn'_cons]
    rw [h0 _]
    rfl

private theorem list_forIn'_range'_shift {β : Type} (s m : Nat) (init : β)
    (f : (i : Nat) → i ∈ List.range' (s + 1) m 1 → β → Id (ForInStep β))
    (f' : (i : Nat) → i ∈ List.range' s m 1 → β → Id (ForInStep β))
    (hshift : ∀ (j : Nat) (h1 : j + 1 ∈ List.range' (s + 1) m 1) (h2 : j ∈ List.range' s m 1)
      (b : β), f (j + 1) h1 b = f' j h2 b) :
    forIn' (List.range' (s + 1) m 1) init f = forIn' (List.range' s m 1) init f' := by
  induction m generalizing s init with
  | zero => rfl
  | succ m' ih =>
    simp only [List.range'_succ, List.forIn'_cons]
    have hs1 : s + 1 ∈ List.range' (s + 1) (m' + 1) 1 := by simp [List.range'_succ]
    have hs0 : s ∈ List.range' s (m' + 1) 1 := by simp [List.range'_succ]
    rw [hshift s hs1 hs0 init]
    cases f' s hs0 init with
    | done b => rfl
    | yield b =>
      exact ih (s + 1) b _ _ fun j h1 h2 b' =>
        hshift j (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2) b'

private theorem range_forIn'_succ_yield {β : Type} (m : Nat) (init : β)
    (f : (i : Nat) → i ∈ [:(m + 1)] → β → Id (ForInStep β))
    (f' : (i : Nat) → i ∈ [:m] → β → Id (ForInStep β))
    (h0 : ∀ hmem : 0 ∈ [:(m + 1)], f 0 hmem init = pure (.yield init))
    (hshift : ∀ (j : Nat) (h1 : j + 1 ∈ [:(m + 1)]) (h2 : j ∈ [:m]) (b : β),
      f (j + 1) h1 b = f' j h2 b) :
    forIn' [:(m + 1)] init f = forIn' [:m] init f' := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.forIn'_eq_forIn'_range']
  have hsz1 : ([:(m + 1)] : Std.Legacy.Range).size = m + 1 := by simp [Std.Legacy.Range.size]
  have hsz0 : ([:m] : Std.Legacy.Range).size = m := by simp [Std.Legacy.Range.size]
  simp only [hsz1, hsz0, List.range'_succ, List.forIn'_cons]
  rw [h0 _]
  exact list_forIn'_range'_shift 0 m init _ _ fun j _ _ b => hshift j _ _ b

/-- Event-journal base case: with an empty event journal, `Game.firstStrikeDamageDone = false`. -/
theorem firstStrikeDamageDone_empty_events (g : Game) (hemp : g.events = #[]) :
    g.firstStrikeDamageDone = false := by
  unfold firstStrikeDamageDone
  simp only [hemp, Array.size_empty, Std.Legacy.Range.forIn'_eq_forIn'_range']
  rfl

/-- Event-journal base case: with an empty event journal, `Game.pendingRegularCombatDamage = false`. -/
theorem pendingRegularCombatDamage_empty_events (g : Game) (hemp : g.events = #[]) :
    g.pendingRegularCombatDamage = false := by
  unfold pendingRegularCombatDamage
  simp only [hemp, Array.size_empty, Std.Legacy.Range.forIn'_eq_forIn'_range']
  rfl

/-- Event-journal query: while `g.firstStrikeDamageDone = false`,
`g.firstStrikeAssignedThisCombat` is empty. -/
theorem firstStrikeAssignedThisCombat_empty_of_not_done (g : Game)
    (hnotDone : g.firstStrikeDamageDone = false) :
    g.firstStrikeAssignedThisCombat = #[] := by
  unfold firstStrikeAssignedThisCombat
  simp [hnotDone]

/-- Event-journal transition: once `TurnEvent.extraStepAdded .combatDamage .afterCurrent` is
appended as the latest event in `g.events`, `Game.firstStrikeDamageDone` becomes `true`. -/
theorem firstStrikeDamageDone_of_last_extraStep (g : Game) (prev : Array GameEvent)
    (ev : GameEvent) (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.turn (.extraStepAdded .combatDamage .afterCurrent))) :
    g.firstStrikeDamageDone = true := by
  unfold firstStrikeDamageDone
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done g.events.size (none, ()) _ (by omega) (some true, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- Event-journal transition: once `TurnEvent.extraStepAdded .combatDamage .afterCurrent` is
appended as the latest event in `g.events`, `Game.pendingRegularCombatDamage` becomes `true`. -/
theorem pendingRegularCombatDamage_of_last_extraStep (g : Game) (prev : Array GameEvent)
    (ev : GameEvent) (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.turn (.extraStepAdded .combatDamage .afterCurrent))) :
    g.pendingRegularCombatDamage = true := by
  unfold pendingRegularCombatDamage
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done g.events.size (none, ()) _ (by omega) (some true, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- Event-journal transition: once `TurnEvent.stepBegan .combatDamage p` is appended as the latest
event in `g.events`, `Game.pendingRegularCombatDamage` clears to `false`. -/
theorem pendingRegularCombatDamage_false_of_last_stepBegan_combatDamage (g : Game)
    (prev : Array GameEvent) (ev : GameEvent) (p : PlayerId)
    (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.turn (.stepBegan .combatDamage p))) :
    g.pendingRegularCombatDamage = false := by
  unfold pendingRegularCombatDamage
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done g.events.size (none, ()) _ (by omega) (some false, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- Event-journal preservation: appending `TurnEvent.stepBegan st p` (in particular for
`st = .combatDamage`) preserves `Game.firstStrikeDamageDone`. -/
theorem firstStrikeDamageDone_eq_of_push_stepBegan (g g' : Game) (ev : GameEvent) (st : Step)
    (p : PlayerId) (hevs : g'.events = g.events.push ev)
    (hch : ev.change = .rules (.turn (.stepBegan st p))) :
    g'.firstStrikeDamageDone = g.firstStrikeDamageDone := by
  unfold firstStrikeDamageDone
  have hsz : g'.events.size = g.events.size + 1 := by rw [hevs, Array.size_push]
  have hrew : ∀ (n : Nat) (hn : n = g.events.size + 1)
      (f : (i : Nat) → i ∈ [:n] → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)))
      (f' : (i : Nat) → i ∈ [:g.events.size] → Option Bool × Unit →
        Id (ForInStep (Option Bool × Unit))),
      (∀ hmem : 0 ∈ [:n], f 0 hmem (none, ()) = pure (.yield (none, ()))) →
      (∀ (j : Nat) (h1 : j + 1 ∈ [:n]) (h2 : j ∈ [:g.events.size]) (b : Option Bool × Unit),
        f (j + 1) h1 b = f' j h2 b) →
      forIn' [:n] (none, ()) f = forIn' [:g.events.size] (none, ()) f' := by
    intro n hn f f' h0 hsh
    subst hn
    exact range_forIn'_succ_yield g.events.size (none, ()) f f' h0 hsh
  rw [hrew g'.events.size hsz]
  · intro _
    dsimp only
    have h0 : g'.events[g'.events.size - 1 - 0]'(by omega) = ev := by simp [hevs]
    rw [h0, hch]
  · intro j h1 h2 _
    dsimp only
    have hj : j < g.events.size := h2.upper
    have hget : g'.events[g'.events.size - 1 - (j + 1)]'(by omega) =
        g.events[g.events.size - 1 - j]'(by omega) := by
      have hidx : g'.events.size - 1 - (j + 1) = g.events.size - 1 - j := by omega
      have hlt : g.events.size - 1 - j < g.events.size := by omega
      calc g'.events[g'.events.size - 1 - (j + 1)]'(by omega)
          = g'.events[g.events.size - 1 - j]'(by omega) := by simp only [hidx]
        _ = (g.events.push ev)[g.events.size - 1 - j]'(by rw [Array.size_push]; omega) := by
            simp only [hevs]
        _ = g.events[g.events.size - 1 - j]'hlt := Array.getElem_push_lt hlt
    rw [hget]

/-- Event-journal reset: appending `TurnEvent.phaseEnded ph` as the latest event in `g.events`
resets `Game.firstStrikeDamageDone` to `false`. -/
theorem firstStrikeDamageDone_false_of_last_phaseEnded (g : Game) (prev : Array GameEvent)
    (ev : GameEvent) (ph : Phase) (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.turn (.phaseEnded ph))) :
    g.firstStrikeDamageDone = false := by
  unfold firstStrikeDamageDone
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done g.events.size (none, ()) _ (by omega) (some false, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- Event-journal reset: appending `TurnEvent.phaseEnded ph` as the latest event in `g.events`
resets `Game.pendingRegularCombatDamage` to `false`. -/
theorem pendingRegularCombatDamage_false_of_last_phaseEnded (g : Game) (prev : Array GameEvent)
    (ev : GameEvent) (ph : Phase) (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.turn (.phaseEnded ph))) :
    g.pendingRegularCombatDamage = false := by
  unfold pendingRegularCombatDamage
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done g.events.size (none, ()) _ (by omega) (some false, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- CR 510.1: Any legal combat-damage assignment batch accepted by `checkCombatAssignmentBatch`
must include an assignment entry for every creature in
`g.creaturesAssigningCombatDamage forAttackers`. -/
theorem checkCombatAssignmentBatch_ok_includes_assigning (g : Game) (forAttackers : Bool)
    (batch : Array CreatureCombatAssignment) (o : GameObject)
    (hok : checkCombatAssignmentBatch g forAttackers batch = .ok ())
    (hmem : o ∈ g.creaturesAssigningCombatDamage forAttackers) :
    ∃ a ∈ batch, a.source = o.id := by
  unfold checkCombatAssignmentBatch at hok
  dsimp only [bind, Except.bind] at hok
  split at hok
  · cases hok
  · by_cases hbad :
        (batch.size != ((g.creaturesAssigningCombatDamage forAttackers).map (·.id)).size ||
          !((g.creaturesAssigningCombatDamage forAttackers).map (·.id)).all
            (fun id => batch.any (·.source == id))) = true
    · simp only [hbad, ↓reduceIte] at hok
      cases hok
    · have hall : ((g.creaturesAssigningCombatDamage forAttackers).map (·.id)).all
          (fun id => batch.any (·.source == id)) = true := by
        cases h : ((g.creaturesAssigningCombatDamage forAttackers).map (·.id)).all
            (fun id => batch.any (·.source == id)) with
        | true => rfl
        | false =>
          exfalso
          apply hbad
          simp only [h, Bool.not_false, Bool.or_true]
      rw [← Array.all_toList, List.all_eq_true] at hall
      have hidMem : o.id ∈ ((g.creaturesAssigningCombatDamage forAttackers).map (·.id)).toList := by
        rw [Array.toList_map, List.mem_map]
        exact ⟨o, Array.mem_toList_iff.mpr hmem, rfl⟩
      have hany := hall o.id hidMem
      rw [← Array.any_toList, List.any_eq_true] at hany
      rcases hany with ⟨a, haMem, hsrc⟩
      exact ⟨a, Array.mem_toList_iff.mp haMem, (objectId_beq_iff a.source o.id).mp hsrc⟩

/-- CR 510.1 (current-keyword first-step batch): While `g.firstStrikeDamageDone = false`, any legal
combat-damage assignment batch accepted by `checkCombatAssignmentBatch` must include an assignment
entry for every attacking creature (when `forAttackers = true`) or blocking creature (when
`forAttackers = false`) on the battlefield that currently has `g.hasDoubleStrike o = true`. -/
theorem checkCombatAssignmentBatch_ok_firstStep_includes_doubleStrike (g : Game)
    (forAttackers : Bool) (batch : Array CreatureCombatAssignment) (o : GameObject)
    (hok : checkCombatAssignmentBatch g forAttackers batch = .ok ())
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (hds : g.hasDoubleStrike o = true)
    (hnotDone : g.firstStrikeDamageDone = false) :
    ∃ a ∈ batch, a.source = o.id := by
  have hmem : o ∈ g.creaturesAssigningCombatDamage forAttackers := by
    cases forAttackers with
    | true =>
      exact mem_creaturesAssigningCombatDamage_firstStep_of_attacking_doubleStrike g o hbf hcr
        hrole hds hnotDone
    | false =>
      exact mem_creaturesAssigningCombatDamage_firstStep_of_blocking_doubleStrike g o hbf hcr
        hrole hds hnotDone
  exact checkCombatAssignmentBatch_ok_includes_assigning g forAttackers batch o hok hmem

/-- CR 702.4b / 510.1 / 510.4 ("currently have double strike" arm): When
`g.firstStrikeDamageDone = true`, any legal combat-damage assignment batch accepted by
`checkCombatAssignmentBatch` must include an assignment entry for every remaining attacking (or
blocking) creature on the battlefield that currently has `g.hasDoubleStrike o = true`. -/
theorem checkCombatAssignmentBatch_ok_secondStep_includes_doubleStrike (g : Game)
    (forAttackers : Bool) (batch : Array CreatureCombatAssignment) (o : GameObject)
    (hok : checkCombatAssignmentBatch g forAttackers batch = .ok ())
    (hdone : g.firstStrikeDamageDone = true)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (hds : g.hasDoubleStrike o = true) :
    ∃ a ∈ batch, a.source = o.id :=
  checkCombatAssignmentBatch_ok_includes_assigning g forAttackers batch o hok
    (mem_creaturesAssigningCombatDamage_secondStep_of_doubleStrike g forAttackers o hdone hbf hcr
      hrole hds)

/-- Whenever `Game.storeCombatAssignments` succeeds, it records `GameEvent.combatDamageAssigned`
tagged with `firstStrike := g.combatHasFirstStrike && !g.firstStrikeDamageDone`. -/
theorem storeCombatAssignments_ok_spec (g : Game) (forAttackers : Bool)
    (listed : Array CreatureCombatAssignment) (g' : Game)
    (hok : g.storeCombatAssignments forAttackers listed = .ok g') :
    ∃ batch : Array CreatureCombatAssignment,
      g.completeCombatAssignments forAttackers listed = .ok batch ∧
      checkCombatAssignmentBatch g forAttackers batch = .ok () ∧
      g' = g.record (GameEvent.combatDamageAssigned g.turnNumber forAttackers batch
        (firstStrike := g.combatHasFirstStrike && !g.firstStrikeDamageDone)) := by
  unfold storeCombatAssignments at hok
  dsimp only [bind, Except.bind] at hok
  cases hc : g.completeCombatAssignments forAttackers listed with
  | error e => rw [hc] at hok; cases hok
  | ok batch =>
    rw [hc] at hok
    dsimp only at hok
    cases hchk : checkCombatAssignmentBatch g forAttackers batch with
    | error e => rw [hchk] at hok; cases hok
    | ok u =>
      cases u
      rw [hchk] at hok
      dsimp only at hok
      injection hok with hg'
      exact ⟨batch, rfl, hchk, hg'.symm⟩

/-- While `g.firstStrikeDamageDone = false`, if an attacking or blocking creature on the battlefield
currently has `g.hasDoubleStrike o = true`, `Game.storeCombatAssignments` records the assignment
batch with `firstStrike := true`. -/
theorem storeCombatAssignments_ok_firstStep_of_doubleStrike (g : Game) (forAttackers : Bool)
    (listed : Array CreatureCombatAssignment) (g' : Game) (o : GameObject)
    (hok : g.storeCombatAssignments forAttackers listed = .ok g')
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hcomb : o.status.attacking = true ∨ o.status.blocking.isEmpty = false)
    (hds : g.hasDoubleStrike o = true)
    (hnotDone : g.firstStrikeDamageDone = false) :
    ∃ batch : Array CreatureCombatAssignment,
      checkCombatAssignmentBatch g forAttackers batch = .ok () ∧
      g' = g.record (GameEvent.combatDamageAssigned g.turnNumber forAttackers batch
        (firstStrike := true)) := by
  have hfs : g.combatHasFirstStrike = true :=
    (combatHasFirstStrike_iff g).mpr ⟨o, hbf, hcr, Or.inr hds, hcomb⟩
  rcases storeCombatAssignments_ok_spec g forAttackers listed g' hok with ⟨batch, _, hchk, hg'⟩
  refine ⟨batch, hchk, ?_⟩
  simpa [hfs, hnotDone] using hg'

/-- When `g.firstStrikeDamageDone = true`, `Game.storeCombatAssignments` records the assignment
batch with `firstStrike := false`. -/
theorem storeCombatAssignments_ok_secondStep (g : Game) (forAttackers : Bool)
    (listed : Array CreatureCombatAssignment) (g' : Game)
    (hok : g.storeCombatAssignments forAttackers listed = .ok g')
    (hdone : g.firstStrikeDamageDone = true) :
    ∃ batch : Array CreatureCombatAssignment,
      checkCombatAssignmentBatch g forAttackers batch = .ok () ∧
      g' = g.record (GameEvent.combatDamageAssigned g.turnNumber forAttackers batch
        (firstStrike := false)) := by
  rcases storeCombatAssignments_ok_spec g forAttackers listed g' hok with ⟨batch, _, hchk, hg'⟩
  refine ⟨batch, hchk, ?_⟩
  simpa [hdone] using hg'

private theorem forIn_batch_preserves_mem (xs : List CreatureCombatAssignment)
    (out : Array ObjectId) (target : ObjectId) (hmem : target ∈ out) :
    target ∈ (forIn (m := Id) xs out fun a acc =>
      if !acc.contains a.source then pure (ForInStep.yield (acc.push a.source))
      else pure (ForInStep.yield acc)).run := by
  induction xs generalizing out with
  | nil => exact hmem
  | cons a rest ih =>
    simp only [List.forIn_cons]
    split
    · exact ih _ (Array.mem_push.mpr (Or.inl hmem))
    · exact ih _ hmem

private theorem forIn_batch_mem_of_mem (xs : List CreatureCombatAssignment)
    (out : Array ObjectId) (a : CreatureCombatAssignment) (ha : a ∈ xs) :
    a.source ∈ (forIn (m := Id) xs out fun a' acc =>
      if !acc.contains a'.source then pure (ForInStep.yield (acc.push a'.source))
      else pure (ForInStep.yield acc)).run := by
  induction xs generalizing out with
  | nil => cases ha
  | cons hd rest ih =>
    simp only [List.forIn_cons]
    rcases List.mem_cons.mp ha with rfl | hrest
    · by_cases hc : out.contains a.source = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hmem : a.source ∈ out := by
          rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true] at hc
          rcases hc with ⟨y, hyMem, hyBeq⟩
          rw [(objectId_beq_iff a.source y).mp hyBeq]
          exact Array.mem_toList_iff.mp hyMem
        exact forIn_batch_preserves_mem rest out a.source hmem
      · have hcF : out.contains a.source = false := Bool.eq_false_iff.mpr hc
        simp only [hcF, Bool.not_false, ↓reduceIte]
        exact forIn_batch_preserves_mem rest (out.push a.source) a.source Array.mem_push_self
    · split
      · exact ih _ hrest
      · exact ih _ hrest

private theorem list_forIn'_monotone_mem_core {α : Type} (xs : List α)
    (f : (x : α) → x ∈ xs → Option (Array ObjectId) × Array ObjectId →
      Id (ForInStep (Option (Array ObjectId) × Array ObjectId)))
    (hmono : ∀ (x : α) (hx : x ∈ xs) (acc : Array ObjectId) (target : ObjectId),
      target ∈ acc →
      match (f x hx (none, acc)).run with
      | .done (some r, _) => target ∈ r
      | .done (none, acc') => target ∈ acc'
      | .yield (none, acc') => target ∈ acc'
      | .yield (some _, _) => False)
    (init : Array ObjectId) (target : ObjectId) (hinit : target ∈ init) :
    match (forIn' (m := Id) xs (none, init) f).run with
    | (some r, _) => target ∈ r
    | (none, acc) => target ∈ acc := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons hd rest ih =>
    simp only [List.forIn'_cons]
    rw [Id.run_bind]
    have hhd := hmono hd List.mem_cons_self init target hinit
    cases hstep : (f hd List.mem_cons_self (none, init)).run with
    | done p =>
      rcases p with ⟨p1, p2⟩
      rw [hstep] at hhd
      cases p1 with
      | some r => exact hhd
      | none => exact hhd
    | yield p =>
      rcases p with ⟨p1, p2⟩
      rw [hstep] at hhd
      cases p1 with
      | some r => exact False.elim hhd
      | none =>
        exact ih (fun x hx => f x (List.mem_cons_of_mem _ hx))
          (fun x hx acc t ht => hmono x (List.mem_cons_of_mem _ hx) acc t ht) p2 hhd

private theorem list_forIn'_monotone_mem {α : Type} (xs : List α)
    (f : (x : α) → x ∈ xs → Option (Array ObjectId) × Array ObjectId →
      Id (ForInStep (Option (Array ObjectId) × Array ObjectId)))
    (k : Option (Array ObjectId) × Array ObjectId → Id (Array ObjectId))
    (hmono : ∀ (x : α) (hx : x ∈ xs) (acc : Array ObjectId) (target : ObjectId),
      target ∈ acc →
      match (f x hx (none, acc)).run with
      | .done (some r, _) => target ∈ r
      | .done (none, acc') => target ∈ acc'
      | .yield (none, acc') => target ∈ acc'
      | .yield (some _, _) => False)
    (init : Array ObjectId) (target : ObjectId) (hinit : target ∈ init)
    (hk : ∀ p : Option (Array ObjectId) × Array ObjectId,
      (match p with | (some r, _) => target ∈ r | (none, acc) => target ∈ acc) →
      target ∈ (k p).run) :
    target ∈ (forIn' (m := Id) xs (none, init) f >>= k).run := by
  rw [Id.run_bind]
  exact hk _ (list_forIn'_monotone_mem_core xs f hmono init target hinit)

/-- Event-journal propagation: when a first-strike combat-damage assignment event
(`CombatEvent.damageAssigned true forAtk batch`) is immediately followed by
`TurnEvent.extraStepAdded .combatDamage .afterCurrent` at the end of `g.events`, every creature
whose assignment appears in `batch` is recorded in `g.firstStrikeAssignedThisCombat`. -/
theorem firstStrikeAssignedThisCombat_mem_of_damageAssigned_then_extraStep (g : Game)
    (prev : Array GameEvent) (evAssign evExtra : GameEvent) (forAtk : Bool)
    (batch : Array CreatureCombatAssignment) (a : CreatureCombatAssignment)
    (hevs : g.events = (prev.push evAssign).push evExtra)
    (hassign : evAssign.change = .rules (.combat (.damageAssigned true forAtk batch)))
    (hextra : evExtra.change = .rules (.turn (.extraStepAdded .combatDamage .afterCurrent)))
    (ha : a ∈ batch) :
    a.source ∈ g.firstStrikeAssignedThisCombat := by
  have hdone : g.firstStrikeDamageDone = true :=
    firstStrikeDamageDone_of_last_extraStep g (prev.push evAssign) evExtra hevs hextra
  unfold firstStrikeAssignedThisCombat
  simp only [hdone, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsz : g.events.size = prev.size + 2 := by rw [hevs, Array.size_push, Array.size_push]
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have hrsize : ([:g.events.size] : Std.Legacy.Range).size = prev.size + 2 := by
    simp [Std.Legacy.Range.size, hsz]
  simp only [hrsize, List.range'_succ, List.forIn'_cons]
  have h0 : g.events[g.events.size - 1 - 0]'(by omega) = evExtra := by
    have hidx : g.events.size - 1 - 0 = (prev.push evAssign).size := by simp [hsz]
    calc g.events[g.events.size - 1 - 0]'(by omega)
        = g.events[(prev.push evAssign).size]'(by rw [hevs]; simp) := by simp only [hidx]
      _ = ((prev.push evAssign).push evExtra)[(prev.push evAssign).size]'(by simp) := by
          simp only [hevs]
      _ = evExtra := Array.getElem_push_eq
  have h1 : g.events[g.events.size - 1 - 1]'(by omega) = evAssign := by
    have hidx : g.events.size - 1 - 1 = prev.size := by omega
    have hlt : prev.size < (prev.push evAssign).size := by simp
    calc g.events[g.events.size - 1 - 1]'(by omega)
        = g.events[prev.size]'(by omega) := by simp only [hidx]
      _ = ((prev.push evAssign).push evExtra)[prev.size]'(by rw [Array.size_push, Array.size_push]; omega) := by
          simp only [hevs]
      _ = (prev.push evAssign)[prev.size]'hlt := Array.getElem_push_lt hlt
      _ = evAssign := Array.getElem_push_eq
  simp only [h0, hextra, h1, hassign, bind_assoc, pure_bind]
  rw [Id.run_bind]
  have hbatchMem :
      a.source ∈ (forIn (m := Id) batch #[] fun a' acc =>
        if !acc.contains a'.source then pure (ForInStep.yield (acc.push a'.source))
        else pure (ForInStep.yield acc)).run := by
    rw [← Array.forIn_toList]
    exact forIn_batch_mem_of_mem batch.toList #[] a (Array.mem_toList_iff.mpr ha)
  refine list_forIn'_monotone_mem _ _ _ ?_ _ a.source hbatchMem ?_
  · intro x hx acc target ht
    dsimp only [bind, pure, Id.run]
    split
    · next heq =>
      split at heq <;> cases heq
      all_goals exact ht
    · next heq =>
      split at heq <;> cases heq
    · next heq =>
      split at heq <;> cases heq
      · rw [← Array.forIn_toList]
        exact forIn_batch_preserves_mem _ acc target ht
      · exact ht
    · next heq =>
      split at heq <;> cases heq
  · intro ⟨p1, p2⟩ hp
    cases p1 with
    | some r => exact hp
    | none => exact hp

/-- In `Game.dealAssignedCombatDamageWith`, once `g.firstStrikeDamageDone = true`, the
first-strike step flag `fs` evaluates to `false`. -/
theorem dealAssignedCombatDamageWith_secondStep_flag_false (g : Game)
    (hdone : g.firstStrikeDamageDone = true) :
    ((g.combatHasFirstStrike || g.hasFirstStrikeAssignmentInCurrentStep) &&
      !g.firstStrikeDamageDone) = false := by
  simp [hdone]

/-- Two-step scheduling (supporting CR 702.4b / 510.4): an outer call to
`Game.dealAssignedCombatDamageWith` with `g.currentBatch = none`, `g.firstStrikeDamageDone = false`,
and `g.combatHasFirstStrike = true ∨ g.hasFirstStrikeAssignmentInCurrentStep = true` schedules the
second combat damage step—either chaining `.addExtraCombatDamageStep` when paused for a replacement
choice or SBA, or directly recording `GameEvent.extraStepAdded ... .combatDamage .afterCurrent`
before draining. -/
theorem dealAssignedCombatDamageWith_firstStep_schedules_extraStep (g : Game)
    (drain : TrampolineDrain) (startIdx : Nat)
    (houter : g.currentBatch = none)
    (hfs : g.combatHasFirstStrike = true ∨ g.hasFirstStrikeAssignmentInCurrentStep = true)
    (hnotDone : g.firstStrikeDamageDone = false) :
    ∃ gBody : Game,
      g.dealAssignedCombatDamageWith drain startIdx false =
        if gBody.sbaPaused ||
            (match gBody.pending with | .chooseReplacement .. => true | _ => false) then
          let gChained := gBody.chainWork .addExtraCombatDamageStep
          gChained.ensureControlOwner gChained.activePlayer
        else
          let gExtra := gBody.record (GameEvent.extraStepAdded gBody.turnNumber .combatDamage
            .afterCurrent (cause := .gameRule .stepAdvance))
          gExtra.ensureControlOwnerAndDrainIfIdleWith drain gExtra.activePlayer := by
  unfold dealAssignedCombatDamageWith
  have hfsTrue :
      ((g.combatHasFirstStrike || g.hasFirstStrikeAssignmentInCurrentStep) &&
        !g.firstStrikeDamageDone) = true := by
    rcases hfs with h1 | h2
    · simp [h1, hnotDone]
    · simp [h2, hnotDone]
  simp only [hfsTrue, houter, Option.isNone_none, Option.isSome_none, Bool.not_false, Bool.and_self,
    ↓reduceIte]
  exact ⟨_, rfl⟩

/-- Two-step bound (supporting CR 702.4b / 510.4): an outer call to
`Game.dealAssignedCombatDamageWith` once `g.firstStrikeDamageDone = true` (`g.currentBatch = none`)
never schedules an additional combat damage step—neither chaining `.addExtraCombatDamageStep` nor
recording `GameEvent.extraStepAdded ... .combatDamage .afterCurrent`. -/
theorem dealAssignedCombatDamageWith_secondStep_no_extraStep (g : Game)
    (drain : TrampolineDrain) (startIdx : Nat)
    (houter : g.currentBatch = none)
    (hdone : g.firstStrikeDamageDone = true) :
    ∃ gBody : Game,
      g.dealAssignedCombatDamageWith drain startIdx false =
        if gBody.sbaPaused ||
            (match gBody.pending with | .chooseReplacement .. => true | _ => false) then
          gBody.ensureControlOwner gBody.activePlayer
        else
          gBody.ensureControlOwnerAndDrainIfIdleWith drain gBody.activePlayer := by
  unfold dealAssignedCombatDamageWith
  simp only [hdone, Bool.not_true, Bool.and_false, houter, Option.isNone_none, Option.isSome_none,
    Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- Turn-machine scheduling (supporting CR 702.4b / 510.4): when advancing out of `.combatDamage`
with `g1.pendingRegularCombatDamage = true` (`g1 := g.emptyManaPools`, `g.over = false`),
`Game.stepTurnMachineWith g drain .advanceStep` chains `.beginStepCont .combatDamage` instead of
proceeding to `.endOfCombat`. -/
theorem stepTurnMachineWith_advanceStep_combatDamage_secondStep (g : Game)
    (drain : TrampolineDrain)
    (hnotOver0 : g.over = false)
    (hstep : g.emptyManaPools.step = .combatDamage)
    (hpend : g.emptyManaPools.pendingRegularCombatDamage = true)
    (hnotOver : (g.emptyManaPools.recordStepEnded .combatDamage).over = false) :
    g.stepTurnMachineWith drain .advanceStep =
      (g.emptyManaPools.recordStepEnded .combatDamage).chainTask
        (.driver (.turnStep (.beginStepCont .combatDamage))) := by
  unfold stepTurnMachineWith
  have hne : (Step.combatDamage == Step.declareAttackers) = false := rfl
  have heq : (Step.combatDamage == Step.combatDamage) = true := rfl
  dsimp only
  simp only [hnotOver0, hstep, Step.next?, hne, heq, hpend, hnotOver,
    Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]

/-- Turn-machine scheduling (supporting CR 702.4b / 510.4): when advancing out of `.combatDamage`
with `g1.pendingRegularCombatDamage = false`, `g1.pendingExtraSteps = #[]`, and
`g1.nextStepIsExtraCombat = false` (`g1 := g.emptyManaPools`, `g.over = false`),
`Game.stepTurnMachineWith g drain .advanceStep` proceeds to `.beginStepCont .endOfCombat`. -/
theorem stepTurnMachineWith_advanceStep_combatDamage_endOfCombat (g : Game)
    (drain : TrampolineDrain)
    (hnotOver0 : g.over = false)
    (hstep : g.emptyManaPools.step = .combatDamage)
    (hnoPend : g.emptyManaPools.pendingRegularCombatDamage = false)
    (hnoExtra : g.emptyManaPools.pendingExtraSteps = #[])
    (hnoExtraCombat : g.emptyManaPools.nextStepIsExtraCombat = false)
    (hnotOver : (g.emptyManaPools.recordStepEnded .combatDamage).over = false) :
    g.stepTurnMachineWith drain .advanceStep =
      (g.emptyManaPools.recordStepEnded .combatDamage).chainTask
        (.driver (.turnStep (.beginStepCont .endOfCombat))) := by
  unfold stepTurnMachineWith
  have hne : (Step.combatDamage == Step.declareAttackers) = false := rfl
  have hph : (Phase.combat != Phase.combat) = false := rfl
  dsimp only
  simp only [hnotOver0, hstep, Step.next?, hne, hnoPend, hnoExtra, hnoExtraCombat, Array.back?_empty,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hnotOver, Step.phase, hph]

/-- Turn-machine dispatch (CR 510.1): when `g.over = false`, entering `.beginStepBody .combatDamage`
dispatches directly to `Game.beginCombatDamageAssignmentWith` after logging the step header. -/
theorem stepTurnMachineWith_beginStepBody_combatDamage (g : Game) (drain : TrampolineDrain)
    (hnotOver : g.over = false) :
    g.stepTurnMachineWith drain (.beginStepBody .combatDamage) =
      (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.combatDamage} —").beginCombatDamageAssignmentWith
        drain := by
  unfold stepTurnMachineWith
  simp only [hnotOver, Bool.false_eq_true, ↓reduceIte]

end Game
end Mtg.Engine
