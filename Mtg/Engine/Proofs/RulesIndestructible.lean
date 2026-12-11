import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.ResolutionHelpers
import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.CombatAssignment
import Mtg.Engine.Proofs.LayersLayer6

/-!
# CR 702.12 Indestructible Rule Proofs (`Mtg.Engine.Proofs.RulesIndestructible`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.12 (Indestructible)** and its interactions with CR 101.2, CR 113.6,
CR 113.7a, CR 120.4a, CR 122.1b–c, CR 305.7, CR 608.2f, CR 612.2 / 613.1c,
CR 613.1a,f, CR 701.8a–c, CR 701.19, CR 702.2c, CR 702.19b, CR 704.3,
CR 704.5f–h, and CR 708.2a:

- **CR 702.12a** (static ability, AST / canonical name / `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?` / tag matching / direct empty
  `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance / `EventObject.hasSimpleKeyword ... .indestructible` LKI
  consistency)
- **CR 702.12c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .indestructible ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_indestructible_count_le_one` /
  `currentKeywords_indestructible_count` whenever the base card or LKI snapshot
  has at most one printed indestructible instance)
- **CR 122.1b** (indestructible keyword counters:
  `CounterKind.indestructible.oracleName`,
  `CounterKind.indestructible.grantedKeyword?`,
  `CounterKind.grantedKeyword?_eq_indestructible_iff`,
  `CounterKind.indestructible_mem_keywordCounters`,
  `keywordCounterAbilities_hasIndestructible_iff`,
  `keywordCounterAbilities_hasIndestructible_iff_indestructibleCounters`, and
  single-instance deduplication across arbitrary positive indestructible-counter
  counts in `keywordCounterAbilities_indestructible_count`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a** (battlefield-only
  zone scope, `resolveProtectionKeywords` and `baseKeywordsWithCounters`
  characterizations for LKI snapshots, face-down permanents, and face-up
  permanents, `hasIndestructible_lkiSnapshot`, `mkLayer6InitState` masked/count
  bounds, `applyLayer6Removal` including dedicated
  `AbilityRemoval.loseIndestructible` battlefield removal and non-battlefield
  no-op, `applyLayer6Entry`, `finalizeLayer6State`, `evalLayer6Loop`,
  `runLayer6Entries`, `evalLayer6Aux` indestructible semantics and
  `countSimple ≤ 1` preservation, `evalLayer6Fast` vs. `evalLayer6` agreement,
  and `untilEotLosesIndestructible` active-effect queries)
- **CR 702.12b / CR 701.8a–c / CR 701.19 / CR 122.1c / CR 608.2f / CR 704.3**
  (destroy prevention in `Game.destroyPermanent` and `Game.destroyPermanentsLoop`:
  an indestructible permanent is not destroyed—regardless of `cantBeRegenerated`,
  without consuming regeneration shields or shield counters—leaving `objects`,
  `findObject?`, `battlefield`, `players`, `stack`, `pending`, `activeEffects`,
  `tasks`, `sbaPaused`, and `wasPermanentDestroyed` unchanged while emitting
  only the engine `.logMsg` event; honors pre-batch simultaneous-destruction
  indestructible checks inside open batches)
- **CR 702.12b / CR 704.3 / CR 704.5f–h** (state-based action creature-victim
  selection in `Game.runSingleSbaPassWith`: positive-toughness indestructible
  creatures are never scheduled for CR 704.5g lethal-damage or CR 704.5h
  deathtouch-damage destruction—even when marked damage ≥ toughness or
  `deathtouchDealtSinceLastSba = true`—while non-indestructible positive-toughness
  creatures with lethal or deathtouch damage are scheduled with
  `verb := some .destroy`, and creatures with toughness ≤ 0 are still scheduled
  under CR 704.5f with `verb := some .put` regardless of indestructible)
- **CR 702.12b / CR 120.4a / CR 702.2c / CR 702.19b** (lethal-damage threshold
  and Trample lethal-remaining calculations in `Game.lethalDamageThreshold` and
  `Game.lethalRemaining` depend on toughness, marked damage, and deathtouch
  independently of `Game.hasIndestructible`).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.indestructible` -/

private theorem simpleKeyword_beq_indestructible_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.indestructible) = true ↔ sk = .indestructible := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem indestructible_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.indestructible == sk) = true ↔ sk = .indestructible := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_indestructible_iff (k : KeywordAbility) :
    (k == Keyword.indestructible) = true ↔ k = Keyword.indestructible := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.indestructible) = true ↔
      KeywordAbility.simple sk = .simple .indestructible
    rw [simpleKeyword_beq_indestructible_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem indestructible_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.indestructible == k) = true ↔ k = Keyword.indestructible := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.indestructible == sk) = true ↔
      KeywordAbility.simple sk = .simple .indestructible
    rw [indestructible_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_indestructible_symm (k : KeywordAbility) :
    (Keyword.indestructible == k) = (k == Keyword.indestructible) :=
  Bool.eq_iff_iff.mpr
    ((indestructible_beq_keyword_iff k).trans (keyword_beq_indestructible_iff k).symm)

private theorem list_countIndestructible_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.indestructible then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.indestructible then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.indestructible) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_indestructible_push (ks : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .indestructible =
      KeywordAbility.countSimple ks .indestructible +
        if (k == Keyword.indestructible) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.indestructible) = true
  · simp [Keyword.indestructible] at hk ⊢
    simp [hk]
  · simp [Keyword.indestructible] at hk ⊢
    simp [hk]

private theorem hasIndestructible_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasIndestructible ks = ks.toList.any (· == Keyword.indestructible) := by
  unfold KeywordAbility.hasIndestructible KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.indestructible == x) =
      (fun x : KeywordAbility => x == Keyword.indestructible) := by
    funext x
    exact keyword_beq_indestructible_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countIndestructible_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.indestructible) = false) :
    xs.foldl (fun n k => if k == Keyword.indestructible then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_indestructible_eq_zero_of_not_hasIndestructible
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIndestructible ks = false) :
    KeywordAbility.countSimple ks .indestructible = 0 := by
  rw [hasIndestructible_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countIndestructible_eq_zero_of_any_false h

private theorem list_countIndestructible_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.indestructible) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.indestructible then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.indestructible) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countIndestructible_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.indestructible) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_indestructible_pos_of_hasIndestructible {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIndestructible ks = true) :
    0 < KeywordAbility.countSimple ks .indestructible := by
  rw [hasIndestructible_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countIndestructible_pos_of_any_true h

private theorem list_filter_countIndestructible_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.indestructible then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.indestructible then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.indestructible) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countIndestructible_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.indestructible) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countIndestructible_foldl (rest.filter p) 1,
          list_countIndestructible_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_indestructible_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .indestructible ≤
      KeywordAbility.countSimple ks .indestructible := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countIndestructible_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_indestructible (s : String)
    (hno : ∀ c ∈ s.toList, c.isWhitespace = false) :
    s.trimAscii.copy = s := by
  have hstart : s.startsWith Char.isWhitespace = false := by
    rw [String.startsWith_bool_eq_head?]
    cases hl : s.toList with
    | nil => rfl
    | cons c rest =>
      simp [hno c (by rw [hl]; exact List.mem_cons_self)]
  have hend : s.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    cases hl : s.toList.getLast? with
    | none => rfl
    | some c =>
      simp [hno c (List.mem_of_getLast? hl)]
  change (s.toSlice.trimAsciiStart.trimAsciiEnd).copy = s
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice, String.dropWhile_eq_toSlice hstart,
    String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

/-! ### 1. CR 702.12a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.12a: Canonical Oracle text name of `SimpleKeyword.indestructible`. -/
theorem indestructible_oracleName :
    SimpleKeyword.indestructible.oracleName = "indestructible" := rfl

/-- CR 702.12a: `SimpleKeyword.indestructible` belongs to `SimpleKeyword.all`. -/
theorem indestructible_mem_all : SimpleKeyword.indestructible ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.12a: `SimpleKeyword.ofName?` parses `"indestructible"` to `some .indestructible`. -/
theorem indestructible_ofName? :
    SimpleKeyword.ofName? "indestructible" = some .indestructible := by
  unfold SimpleKeyword.ofName?
  have htr : "indestructible".trimAscii.copy = "indestructible" :=
    trimAscii_copy_eq_self_of_no_ws_indestructible "indestructible" (by decide)
  have hlow : "indestructible".map Char.toLower = "indestructible" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.12a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Indestructible"` to
`some .indestructible`. -/
theorem indestructible_ofName?_title :
    SimpleKeyword.ofName? "Indestructible" = some .indestructible := by
  unfold SimpleKeyword.ofName?
  have htr : "Indestructible".trimAscii.copy = "Indestructible" :=
    trimAscii_copy_eq_self_of_no_ws_indestructible "Indestructible" (by decide)
  have hlow : "Indestructible".map Char.toLower = "indestructible" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.12c: Multiple instances of indestructible on the same permanent are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem indestructible_not_cumulative :
    SimpleKeyword.indestructible.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.12a: Layer-3 text-changing effects leave `Keyword.indestructible`
unchanged. -/
theorem applyTextChanges_indestructible (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.indestructible = Keyword.indestructible := by
  change (if tcs.isEmpty then Keyword.indestructible else _) = Keyword.indestructible
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.12a: `KeywordAbility.ofSimpleName?` parses `"indestructible"` to
`some Keyword.indestructible`. -/
theorem ofSimpleName?_indestructible :
    KeywordAbility.ofSimpleName? "indestructible" = some Keyword.indestructible := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "indestructible".trimAscii.copy = "indestructible" :=
    trimAscii_copy_eq_self_of_no_ws_indestructible "indestructible" (by decide)
  have hlow : "indestructible".map Char.toLower = "indestructible" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.indestructible_ofName?]
  rfl

/-- CR 702.12a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Indestructible"`
to `some Keyword.indestructible`. -/
theorem ofSimpleName?_indestructible_title :
    KeywordAbility.ofSimpleName? "Indestructible" = some Keyword.indestructible := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Indestructible".trimAscii.copy = "Indestructible" :=
    trimAscii_copy_eq_self_of_no_ws_indestructible "Indestructible" (by decide)
  have hlow : "Indestructible".map Char.toLower = "indestructible" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.indestructible_ofName?]
  rfl

/-- CR 702.12a: `Keyword.indestructible` matches the simple keyword tag `.simple sk` if and only
if `sk = .indestructible`. -/
theorem matchesTag_indestructible_simple_iff (sk : SimpleKeyword) :
    Keyword.indestructible.matchesTag (.simple sk) = true ↔ sk = .indestructible := by
  change (SimpleKeyword.indestructible == sk) = true ↔ sk = .indestructible
  exact indestructible_beq_simpleKeyword_iff sk

/-- CR 702.12a: `Keyword.indestructible` never matches any parameterized keyword tag. -/
theorem matchesTag_indestructible_param (pt : ParamKeywordTag) :
    Keyword.indestructible.matchesTag (.param pt) = false := rfl

/-- CR 702.12a: Indestructible is a static ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_indestructible_empty :
    KeywordAbility.expand Keyword.indestructible = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.12a: Layer-3 text-changing effects neither add nor remove
indestructible from any keyword array. -/
theorem hasIndestructible_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasIndestructible (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasIndestructible ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.indestructible) =
        (k == Keyword.indestructible) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.indestructible) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasIndestructible
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasIndestructible ks
  split
  · rfl
  · rw [hasIndestructible_eq_any_list, hasIndestructible_eq_any_list, Array.toList_map,
      List.any_map]
    have hcomp : ((· == Keyword.indestructible) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.indestructible) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.12a: Layer-3 text-changing effects preserve the exact number of
indestructible instances in any keyword array. -/
theorem countSimple_applyTextChanges_indestructible (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .indestructible =
      KeywordAbility.countSimple ks .indestructible := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.indestructible) =
        (k == Keyword.indestructible) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.indestructible) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .indestructible =
    KeywordAbility.countSimple ks .indestructible
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.indestructible) = true then n + 1
          else n) =
        (if (k == Keyword.indestructible) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.indestructible) = true then n + 1
          else n) =
        (fun n k => if (k == Keyword.indestructible) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.12c — Redundancy & Deduplication of Multiple Indestructible Instances -/

/-- CR 702.12c: Multiple instances of indestructible on the same permanent are redundant. -/
theorem indestructible_not_cumulative : Keyword.indestructible.isCumulative = false := rfl

/-- `KeywordAbility.hasIndestructible ks = true` if and only if
`Keyword.indestructible ∈ ks`. -/
theorem hasIndestructible_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasIndestructible ks = true ↔ Keyword.indestructible ∈ ks := by
  rw [hasIndestructible_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_indestructible_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.indestructible, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .indestructible` if and only if
`KeywordAbility.hasIndestructible ks = true`. -/
theorem countSimple_indestructible_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .indestructible ↔
      KeywordAbility.hasIndestructible ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasIndestructible ks with
    | true => rfl
    | false =>
      have hz := countSimple_indestructible_eq_zero_of_not_hasIndestructible h
      omega
  · exact countSimple_indestructible_pos_of_hasIndestructible

/-- CR 702.12c: Adding `Keyword.indestructible` to a keyword array that already has
indestructible is a no-op. -/
theorem add_indestructible_of_hasIndestructible {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIndestructible ks = true) :
    KeywordAbility.add ks Keyword.indestructible = ks := by
  unfold add
  have hcont : ks.contains Keyword.indestructible = true := h
  simp [indestructible_not_cumulative, hcont]

/-- Adding `Keyword.indestructible` guarantees `hasIndestructible = true`. -/
theorem add_indestructible_hasIndestructible (ks : Array KeywordAbility) :
    KeywordAbility.hasIndestructible (KeywordAbility.add ks Keyword.indestructible) = true := by
  by_cases h : KeywordAbility.hasIndestructible ks = true
  · rw [add_indestructible_of_hasIndestructible h]; exact h
  · have hfalse : ks.contains Keyword.indestructible = false := Bool.eq_false_iff.mpr h
    rw [hasIndestructible_iff_mem]
    unfold add
    simp only [indestructible_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasIndestructible = true` iff `ks` already had
indestructible or `k = Keyword.indestructible`. -/
theorem add_hasIndestructible_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasIndestructible (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasIndestructible ks = true ∨ k = Keyword.indestructible := by
  rw [hasIndestructible_iff_mem, hasIndestructible_iff_mem]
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
      · exact (hasIndestructible_iff_mem ks).mp hcont

/-- CR 702.12c: Merging two indestructible instances deduplicates to a single instance. -/
theorem merge_indestructible_dup :
    KeywordAbility.merge #[Keyword.indestructible] #[Keyword.indestructible] =
      #[Keyword.indestructible] := by
  have hind : KeywordAbility.hasIndestructible #[Keyword.indestructible] = true :=
    (hasIndestructible_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_indestructible_of_hasIndestructible hind]

/-- CR 702.12c: Merging `#[Keyword.indestructible]` into an array that already has
indestructible is a no-op. -/
theorem merge_indestructible_of_hasIndestructible {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIndestructible ks = true) :
    KeywordAbility.merge ks #[Keyword.indestructible] = ks := by
  unfold merge
  simp [add_indestructible_of_hasIndestructible h]

private theorem foldl_add_hasIndestructible_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasIndestructible (xs.foldl add a) = true ↔
      KeywordAbility.hasIndestructible a = true ∨ Keyword.indestructible ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasIndestructible_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has indestructible iff either input array has indestructible. -/
theorem merge_hasIndestructible_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasIndestructible (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasIndestructible a = true ∨ KeywordAbility.hasIndestructible b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasIndestructible_iff, Array.mem_toList_iff,
    ← hasIndestructible_iff_mem]

/-- CR 702.12c: Adding `Keyword.indestructible` to an array with at most one indestructible
instance produces exactly one indestructible instance (never two). -/
theorem countSimple_add_indestructible_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .indestructible ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.indestructible) .indestructible =
      1 := by
  by_cases h : KeywordAbility.hasIndestructible ks = true
  · rw [add_indestructible_of_hasIndestructible h]
    have hpos := countSimple_indestructible_pos_of_hasIndestructible h
    omega
  · have hfalse : KeywordAbility.hasIndestructible ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_indestructible_eq_zero_of_not_hasIndestructible hfalse
    have hcont : ks.contains Keyword.indestructible = false := hfalse
    unfold add
    simp only [indestructible_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_indestructible_push, hz]
    have hbeq : (Keyword.indestructible == Keyword.indestructible) = true := rfl
    simp [hbeq]

/-- CR 702.12c: Adding any keyword `k` to an array with at most one indestructible instance
preserves `countSimple ... .indestructible ≤ 1`. -/
theorem countSimple_add_indestructible_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .indestructible ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .indestructible ≤ 1 := by
  by_cases hk : (k == Keyword.indestructible) = true
  · have heq : k = Keyword.indestructible := (keyword_beq_indestructible_iff k).mp hk
    subst heq
    rw [countSimple_add_indestructible_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_indestructible_push]
      have hkF : (k == Keyword.indestructible) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.12c: Merging any keyword array `b` (even containing repeated indestructible entries)
into an array `a` with at most one indestructible instance never exceeds one indestructible
instance. -/
theorem countSimple_merge_indestructible_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .indestructible ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .indestructible ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_indestructible_le_one a k hle)

private theorem foldl_merge_hasIndestructible_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasIndestructible (xss.foldl merge acc) = true ↔
      KeywordAbility.hasIndestructible acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasIndestructible ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasIndestructible_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hind⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hind⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hind⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hind)
      · exact Or.inr ⟨ys, hys, hind⟩

/-- `KeywordAbility.mergeAll kss` has indestructible iff some input array in `kss` has
indestructible. -/
theorem mergeAll_hasIndestructible_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasIndestructible (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasIndestructible ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasIndestructible_iff]
  have hempty : KeywordAbility.hasIndestructible #[] = false := by
    simp [KeywordAbility.hasIndestructible, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.12c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.indestructible` instance, regardless of how many indestructible entries appear across
`kss`. -/
theorem countSimple_mergeAll_indestructible_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .indestructible ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .indestructible ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .indestructible ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_indestructible_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.12a / 113.7a: `EventObject.hasSimpleKeyword o .indestructible` agrees with
`KeywordAbility.hasIndestructible` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_indestructible_eq_hasIndestructible (o : EventObject) :
    o.hasSimpleKeyword .indestructible = KeywordAbility.hasIndestructible o.keywords := rfl

/-- CR 702.12a / 113.7a: `EventObject.hasSimpleKeyword o .indestructible = true` if and only
if `Keyword.indestructible ∈ o.keywords`. -/
theorem hasSimpleKeyword_indestructible_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .indestructible = true ↔ Keyword.indestructible ∈ o.keywords :=
  KeywordAbility.hasIndestructible_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Indestructible Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.12a: Canonical Oracle name of `CounterKind.indestructible`. -/
theorem indestructible_oracleName :
    CounterKind.indestructible.oracleName = "indestructible" := rfl

/-- CR 122.1b / 702.12a: An indestructible counter grants `Keyword.indestructible`. -/
theorem indestructible_grantedKeyword? :
    CounterKind.indestructible.grantedKeyword? = some Keyword.indestructible := rfl

/-- CR 122.1b: Only `CounterKind.indestructible` grants `Keyword.indestructible` among all
counter kinds. -/
theorem grantedKeyword?_eq_indestructible_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.indestructible ↔ k = .indestructible := by
  cases k <;> simp [grantedKeyword?, Keyword.indestructible]

/-- CR 122.1b: `(.indestructible, Keyword.indestructible)` is present in
`CounterKind.keywordCounters`. -/
theorem indestructible_mem_keywordCounters :
    (CounterKind.indestructible, Keyword.indestructible) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.indestructible]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_indestructible {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasIndestructible (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.indestructible ↔ p.1 = .indestructible) :
    KeywordAbility.hasIndestructible
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasIndestructible acc = true ∨
        ((.indestructible, Keyword.indestructible) ∈ entries ∧
          0 < o.status.counterCount .indestructible) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.indestructible ↔ q.1 = .indestructible :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.indestructible ↔ k = .indestructible :=
      huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasIndestructible_iff]
      by_cases hk : k = .indestructible
      · subst hk
        have hkw : kw = Keyword.indestructible := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasIndestructible #[Keyword.indestructible] = true :=
          (KeywordAbility.hasIndestructible_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.indestructible_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.indestructible := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.indestructible, Keyword.indestructible) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoInd : KeywordAbility.hasIndestructible
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hind
          rw [KeywordAbility.hasIndestructible_iff_mem] at hind
          split at hind
          · exact hkw (Array.eq_of_mem_replicate hind).symm
          · rw [← Array.mem_toList_iff] at hind
            simp only [List.mem_singleton] at hind
            exact hkw hind.symm
        simp only [hnoInd, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .indestructible
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .indestructible) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.indestructible, Keyword.indestructible) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.12a: `keywordCounterAbilities o` grants `Keyword.indestructible` if and
only if `o` has at least one indestructible counter. -/
theorem keywordCounterAbilities_hasIndestructible_iff (o : GameObject) :
    KeywordAbility.hasIndestructible (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .indestructible := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .indestructible = 0 :=
      counterBag_count_eq_zero_of_isEmpty_indestructible hemp .indestructible
    simp [KeywordAbility.hasIndestructible, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList,
        p.2 = Keyword.indestructible ↔ p.1 = .indestructible := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.indestructible])
    rw [foldl_keywordCounters_hasIndestructible o CounterKind.keywordCounters.toList #[] huniq]
    have hmem :
        (CounterKind.indestructible, Keyword.indestructible) ∈
          CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.indestructible_mem_keywordCounters
    simp [KeywordAbility.hasIndestructible, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.12a: Equivalent formulation via `Status.indestructibleCounters`. -/
theorem keywordCounterAbilities_hasIndestructible_iff_indestructibleCounters (o : GameObject) :
    KeywordAbility.hasIndestructible (keywordCounterAbilities o) = true ↔
      0 < o.status.indestructibleCounters :=
  keywordCounterAbilities_hasIndestructible_iff o

/-- CR 122.1b / 702.12c: Regardless of how many indestructible counters are on `o`,
`keywordCounterAbilities o` contains `1` indestructible instance when `o` has at least one
indestructible counter and `0` otherwise. -/
theorem keywordCounterAbilities_indestructible_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .indestructible =
      if 0 < o.status.counterCount .indestructible then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .indestructible ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .indestructible ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .indestructible ≤ 1 by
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
        · exact KeywordAbility.countSimple_merge_indestructible_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .indestructible
  · simp only [hpos, ↓reduceIte]
    have hind : KeywordAbility.hasIndestructible (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasIndestructible_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .indestructible :=
      (KeywordAbility.countSimple_indestructible_pos_iff _).mpr hind
    omega
  · simp only [hpos, ↓reduceIte]
    have hind : KeywordAbility.hasIndestructible (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr
        (fun h => hpos ((keywordCounterAbilities_hasIndestructible_iff o).mp h))
    exact countSimple_indestructible_eq_zero_of_not_hasIndestructible hind

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.12a: Indestructible functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_indestructible (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.indestructible = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.12a: Any multiplicity of `Keyword.indestructible` expands to zero triggered abilities
in `expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_indestructible_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.indestructible) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepIndestructible (src : GameObject) (cmdId? : Option ColorSet)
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
    | none =>
      if dropUnchosen then acc else acc.push (.hexproof (some (.color .chosenOnSource)))
  | .hexproof (some (.subtype .chosenOnSource)) =>
    match src.status.chosenCreatureType with
    | some ty => acc.push (.hexproof (some (.subtype (.literal ty))))
    | none =>
      if dropUnchosen then acc else acc.push (.hexproof (some (.subtype .chosenOnSource)))
  | other => acc.push other

private theorem hasIndestructible_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasIndestructible (a.push k) =
      (KeywordAbility.hasIndestructible a || (k == Keyword.indestructible)) := by
  rw [hasIndestructible_eq_any_list, hasIndestructible_eq_any_list, Array.toList_push,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepIndestructible_hasIndestructible (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasIndestructible
        (resolveProtStepIndestructible src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasIndestructible acc || (k == Keyword.indestructible)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasIndestructible
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasIndestructible a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasIndestructible_push]
        change (KeywordAbility.hasIndestructible a || false) = KeywordAbility.hasIndestructible a
        exact Bool.or_false _
  unfold resolveProtStepIndestructible
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.indestructible) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasIndestructible_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasIndestructible_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasIndestructible_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasIndestructible_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.indestructible) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasIndestructible_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasIndestructible_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasIndestructible_push]; exact Bool.or_false _
  | _ => exact hasIndestructible_push acc _

private theorem resolveProtectionKeywords_foldl_hasIndestructible (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasIndestructible
        (ks.foldl (resolveProtStepIndestructible src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasIndestructible acc || ks.any (· == Keyword.indestructible)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepIndestructible_hasIndestructible, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.indestructible`. -/
theorem resolveProtectionKeywords_hasIndestructible (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasIndestructible (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasIndestructible ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepIndestructible src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasIndestructible, hasIndestructible_eq_any_list ks]
  have hempty : KeywordAbility.hasIndestructible #[] = false := by
    simp [KeywordAbility.hasIndestructible, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepIndestructible_countSimple_indestructible (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
        (resolveProtStepIndestructible src cmdId? dropUnchosen acc k) .indestructible =
      KeywordAbility.countSimple acc .indestructible +
        if (k == Keyword.indestructible) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .indestructible =
        KeywordAbility.countSimple a .indestructible := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_indestructible_push]
        change KeywordAbility.countSimple a .indestructible +
          (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepIndestructible
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.indestructible) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_indestructible_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_indestructible_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_indestructible_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_indestructible_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.indestructible) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_indestructible_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_indestructible_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_indestructible_push]; exact Nat.add_zero _
  | _ => exact countSimple_indestructible_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_indestructible (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepIndestructible src cmdId? dropUnchosen) acc) .indestructible =
      KeywordAbility.countSimple acc .indestructible +
        ks.foldl (fun n k => if k == Keyword.indestructible then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepIndestructible_countSimple_indestructible]
    by_cases hk : (k == Keyword.indestructible) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countIndestructible_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.indestructible`. -/
theorem resolveProtectionKeywords_countSimple_indestructible (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .indestructible =
      KeywordAbility.countSimple ks .indestructible := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepIndestructible src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_indestructible]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.12a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded indestructible status. -/
theorem baseKeywordsWithCounters_lki_hasIndestructible (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasIndestructible (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasIndestructible o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasIndestructible o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.12a: A face-down masked non-LKI object has no printed
indestructible in `baseKeywordsWithCounters`; it has indestructible there iff it has an
indestructible counter. -/
theorem baseKeywordsWithCounters_faceDown_hasIndestructible_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasIndestructible (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .indestructible := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasIndestructible_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.12a: A face-up non-LKI object has indestructible in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has indestructible or it
has an indestructible counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasIndestructible_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasIndestructible (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasIndestructible (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .indestructible := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasIndestructible_iff, resolveProtectionKeywords_hasIndestructible,
    keywordCounterAbilities_hasIndestructible_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasIndestructible_applyTextChanges]

/-- CR 113.7a / 702.12a: On an LKI snapshot, `Game.hasIndestructible` evaluates directly to
`KeywordAbility.hasIndestructible o.printed.keywords`. -/
theorem hasIndestructible_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasIndestructible o = KeywordAbility.hasIndestructible o.printed.keywords := by
  unfold hasIndestructible hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasIndestructible o o.printed.keywords false

/-- CR 613.1f / 702.12a: `"loses all abilities"` (`AbilityRemoval.all`) removes
indestructible. -/
theorem applyLayer6Removal_all_hasIndestructible (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasIndestructible (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasIndestructible, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.12a: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) removes
all indestructible instances on a battlefield permanent when `trackKw = true`. -/
theorem applyLayer6Removal_loseIndestructible_hasIndestructible (st : Layer6State) :
    KeywordAbility.hasIndestructible
        (applyLayer6Removal true true .loseIndestructible st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [Bool.and_self, ↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hind
  rw [KeywordAbility.hasIndestructible_iff_mem, Array.mem_filter] at hind
  exact Bool.noConfusion hind.2

/-- CR 613.1f / 702.12a: `"loses indestructible"` reduces the indestructible count to `0` on a
battlefield permanent when `trackKw = true`. -/
theorem applyLayer6Removal_loseIndestructible_countSimple_zero (st : Layer6State) :
    KeywordAbility.countSimple
        (applyLayer6Removal true true .loseIndestructible st).kw .indestructible = 0 :=
  countSimple_indestructible_eq_zero_of_not_hasIndestructible
    (applyLayer6Removal_loseIndestructible_hasIndestructible st)

/-- CR 613.1f / 702.12a: In `applyLayer6Removal`, `AbilityRemoval.loseIndestructible` leaves
`Layer6State` untouched when `isOnBf = false`. -/
theorem applyLayer6Removal_loseIndestructible_offBattlefield (trackKw : Bool)
    (st : Layer6State) :
    applyLayer6Removal trackKw false .loseIndestructible st = st := by
  simp [applyLayer6Removal]

/-- CR 613.1f / 702.12a: `"loses indestructible"` leaves `Layer6State` untouched when
`trackKw = false`. -/
theorem applyLayer6Removal_loseIndestructible_noTrackKw (isOnBf : Bool) (st : Layer6State) :
    applyLayer6Removal false isOnBf .loseIndestructible st = st := by
  simp [applyLayer6Removal]

/-- CR 613.1f / 702.12a: `"loses [keywords]"` removes indestructible when
`Keyword.indestructible ∈ ks`. -/
theorem applyLayer6Removal_loseIndestructible_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.indestructible ∈ ks) :
    KeywordAbility.hasIndestructible
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hind
  rw [KeywordAbility.hasIndestructible_iff_mem, Array.mem_filter] at hind
  rcases hind with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.indestructible (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.12a: `"loses [keywords]"` leaves indestructible untouched when
`Keyword.indestructible ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_indestructible (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.indestructible ∉ ks) :
    KeywordAbility.hasIndestructible
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasIndestructible st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasIndestructible_iff_mem, KeywordAbility.hasIndestructible_iff_mem,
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
        have hsk : sk = .indestructible := (simpleKeyword_beq_indestructible_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.12c: Layer-6 ability removals never increase the count of indestructible
instances. -/
theorem applyLayer6Removal_countSimple_indestructible_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .indestructible ≤
      KeywordAbility.countSimple st.kw .indestructible := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_indestructible_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_indestructible_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .indestructible ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.12a: Any Layer-6 entry whose `addKw` contains indestructible grants
indestructible to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full`
modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasIndestructible_of_addIndestructible (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasIndestructible e.addKw = true) :
    KeywordAbility.hasIndestructible
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasIndestructible_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasIndestructible_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasIndestructible_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.12c: Applying any Layer-6 entry preserves the single-instance
indestructible bound `countSimple ... .indestructible ≤ 1`. -/
theorem applyLayer6Entry_countSimple_indestructible_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .indestructible ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .indestructible ≤ 1 := by
  have hbase :
      KeywordAbility.countSimple
          (applyLayer6Removal trackKw isOnBf e.rem cur).kw .indestructible ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_indestructible_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_indestructible_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_indestructible_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_indestructible_le_one _ _ hbase

/-- CR 613.1f / 702.12a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasIndestructible`. -/
theorem evalLayer6Fast_hasIndestructible_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasIndestructible (g.evalLayer6Fast o).kw =
      KeywordAbility.hasIndestructible (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasIndestructible (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed indestructible. -/
theorem mkLayer6InitState_masked_hasIndestructible (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasIndestructible
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasIndestructible, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.12c: `mkLayer6InitState` produces at most as many indestructible instances
as the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_indestructible_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .indestructible ≤
      KeywordAbility.countSimple bc.keywords .indestructible := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_indestructible]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_indestructible]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.12c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of indestructible instances. -/
theorem finalizeLayer6State_countSimple_indestructible_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .indestructible ≤
      KeywordAbility.countSimple st.kw .indestructible := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_indestructible_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_indestructible_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_indestructible_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.12c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .indestructible ≤ 1` across arbitrary numbers of grants, counters,
and removals. -/
theorem evalLayer6Loop_countSimple_indestructible_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .indestructible ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .indestructible ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_indestructible_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.12c: `runLayer6Entries` preserves `countSimple ... .indestructible ≤ 1`
whenever `initState` has at most one indestructible instance and `finalize` does not increase
indestructible count. -/
theorem runLayer6Entries_countSimple_indestructible_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .indestructible ≤
      KeywordAbility.countSimple s.kw .indestructible)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .indestructible ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .indestructible ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_indestructible_le_one mode trackKw isOnBf _
            initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_indestructible_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.12c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
indestructible instance on any object whose base card (or LKI snapshot) has at most one printed
indestructible instance (`hle`), regardless of indestructible counters, Auras, Equipment,
static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_indestructible_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .indestructible ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .indestructible ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .indestructible ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_indestructible]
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
      apply runLayer6Entries_countSimple_indestructible_le_one
      · intro s
        exact finalizeLayer6State_countSimple_indestructible_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_indestructible_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.12c / 613.1f: `Game.evalLayer6Fast g o` contains at most one
`Keyword.indestructible` instance whenever `o`'s base card (or LKI snapshot) has at most one
printed indestructible instance (`hle`). -/
theorem evalLayer6Fast_indestructible_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .indestructible ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .indestructible ≤ 1 :=
  evalLayer6Aux_countSimple_indestructible_le_one g false .full 2 o hle

/-- CR 702.12c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.indestructible`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed indestructible
instance (`hle`). -/
theorem evalLayer6_indestructible_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .indestructible ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .indestructible ≤ 1 :=
  evalLayer6Aux_countSimple_indestructible_le_one g true .full 2 o hle

/-- CR 702.12c / 613.1f: `Game.currentKeywords g o` contains at most one
`Keyword.indestructible` instance whenever `o`'s base card (or LKI snapshot) has at most one
printed indestructible instance (`hle`). -/
theorem currentKeywords_indestructible_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .indestructible ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .indestructible ≤ 1 :=
  evalLayer6Aux_countSimple_indestructible_le_one g false .keywords 2 o hle

/-- CR 702.12c / 613.1f: Exact indestructible-instance count in `Game.currentKeywords g o`
(`1` if `g.hasIndestructible o = true` and `0` if `g.hasIndestructible o = false`) whenever
`o`'s base card (or LKI snapshot) has at most one printed indestructible instance (`hle`). -/
theorem currentKeywords_indestructible_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .indestructible ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .indestructible =
      if g.hasIndestructible o then 1 else 0 := by
  have hbound := currentKeywords_indestructible_count_le_one g o hle
  cases hind : g.hasIndestructible o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .indestructible :=
      (KeywordAbility.countSimple_indestructible_pos_iff _).mpr hind
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_indestructible_eq_zero_of_not_hasIndestructible hind

/-- CR 613.1f / 702.12a: With no active continuous effects, `untilEotLosesIndestructible` is
`false`. -/
theorem untilEotLosesIndestructible_false_of_empty_effects (g : Game) (o : GameObject)
    (hempty : g.activeEffects = #[]) :
    g.untilEotLosesIndestructible o = false := by
  simp [untilEotLosesIndestructible, hempty]

/-- CR 613.1f / 702.12a: An active object-scoped `.loseIndestructible` effect targeting `o.id`
makes `untilEotLosesIndestructible g o = true`. -/
theorem untilEotLosesIndestructible_of_loseIndestructible_effect (g : Game) (o : GameObject)
    (eid : EffectId) (ids : Array ObjectId) (add : AbilitySet) (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.layered (.objects ids) (.abilities add .loseIndestructible) d)
      ∈ g.activeEffects)
    (hid : ids.contains o.id = true)
    (hdur : g.durationActive d = true) :
    g.untilEotLosesIndestructible o = true := by
  unfold untilEotLosesIndestructible
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨(eid, .layered (.objects ids) (.abilities add .loseIndestructible) d),
    Array.mem_toList_iff.mpr hmem, by simp [hid, hdur]⟩

/-- CR 613.1f / 702.12a: An active object-scoped `.loseKeywords ks` effect targeting `o.id`
with `Keyword.indestructible ∈ ks` makes `untilEotLosesIndestructible g o = true`. -/
theorem untilEotLosesIndestructible_of_loseKeywords_effect (g : Game) (o : GameObject)
    (eid : EffectId) (ids : Array ObjectId) (add : AbilitySet) (ks : Array KeywordAbility)
    (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.layered (.objects ids) (.abilities add (.loseKeywords ks)) d)
      ∈ g.activeEffects)
    (hid : ids.contains o.id = true)
    (hkw : ks.contains Keyword.indestructible = true)
    (hdur : g.durationActive d = true) :
    g.untilEotLosesIndestructible o = true := by
  unfold untilEotLosesIndestructible
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨(eid, .layered (.objects ids) (.abilities add (.loseKeywords ks)) d),
    Array.mem_toList_iff.mpr hmem, by simp [hid, hkw, hdur]⟩

/-! ### 5. CR 702.12b / CR 701.8a–c / CR 701.19 / CR 122.1c — Destroy Prevention (`Game.destroyPermanent` & `Game.destroyPermanentsLoop`) -/

private theorem logMsg_eq_struct (g : Game) (msg : String) :
    g.logMsg msg =
      { g.pushEvent (GameEvent.engine g.turnNumber (.logMsg msg)) with
        log := g.log.push msg } := by
  unfold logMsg change applyEngineEvent applyChange
  rfl

private theorem logMsg_objects (g : Game) (msg : String) :
    (g.logMsg msg).objects = g.objects := by
  rw [logMsg_eq_struct]; rfl

private theorem recordEvent_battlefieldIds (ix : StateIndex) (e : GameEvent) (evIdx : Nat) :
    (ix.recordEvent e evIdx).battlefieldIds = ix.battlefieldIds := by
  have hstep :
      (match e.change with
        | .rules (.continuousEffect (.created eid _)) =>
          if eid.raw < stateIndexSlotCap then
            { ix with effectCreatedSlots := StateIndex.setSlot ix.effectCreatedSlots eid.raw (evIdx + 1) }
          else
            { ix with effectCreatedOverflow := ix.effectCreatedOverflow.insert eid evIdx }
        | _ => ix).battlefieldIds = ix.battlefieldIds := by
    cases e.change with
    | rules re =>
      cases re with
      | continuousEffect ce =>
        cases ce with
        | created eid _ =>
          dsimp only
          split <;> rfl
        | _ => rfl
      | _ => rfl
    | engine _ => rfl
  unfold StateIndex.recordEvent
  dsimp only
  split
  · exact hstep
  · split
    · split
      · exact hstep
      · exact hstep
    · exact hstep

private theorem rebuildEventsLoop_battlefieldIds (ix : StateIndex) (evs : Array GameEvent)
    (i : Nat) :
    (StateIndex.rebuildEventsLoop ix evs i).battlefieldIds = ix.battlefieldIds := by
  unfold StateIndex.rebuildEventsLoop
  split
  · rename_i hlt
    have hstep := recordEvent_battlefieldIds ix evs[i] i
    have ih := rebuildEventsLoop_battlefieldIds (ix.recordEvent evs[i] i) evs (i + 1)
    exact ih.trans hstep
  · rfl
termination_by evs.size - i

private theorem rebuildEvents_battlefieldIds (ix : StateIndex) (evs : Array GameEvent) :
    (ix.rebuildEvents evs).battlefieldIds = ix.battlefieldIds :=
  rebuildEventsLoop_battlefieldIds ix.clearEventCaches evs 0

private theorem logMsg_stateIndex_objFields (g : Game) (msg : String) :
    (g.logMsg msg).stateIndex.objCount = g.stateIndex.objCount ∧
    (g.logMsg msg).stateIndex.objSlots = g.stateIndex.objSlots ∧
    (g.logMsg msg).stateIndex.objOverflow = g.stateIndex.objOverflow ∧
    (g.logMsg msg).stateIndex.battlefieldIds = g.stateIndex.battlefieldIds := by
  rw [logMsg_eq_struct]
  dsimp only
  unfold pushEvent
  dsimp only
  split
  · have h := StateIndex.recordEvent_objFields g.stateIndex
      (GameEvent.engine g.turnNumber (.logMsg msg)) g.events.size
    exact ⟨h.1, h.2.1, h.2.2,
      recordEvent_battlefieldIds g.stateIndex
        (GameEvent.engine g.turnNumber (.logMsg msg)) g.events.size⟩
  · have h := StateIndex.rebuildEvents_objFields g.stateIndex
      (g.events.push (GameEvent.engine g.turnNumber (.logMsg msg)))
    exact ⟨h.1, h.2.1, h.2.2,
      rebuildEvents_battlefieldIds g.stateIndex
        (g.events.push (GameEvent.engine g.turnNumber (.logMsg msg)))⟩

private theorem logMsg_findObject? (g : Game) (msg : String) (id : ObjectId) :
    (g.logMsg msg).findObject? id = g.findObject? id := by
  have hix := logMsg_stateIndex_objFields g msg
  have hobjs := logMsg_objects g msg
  unfold findObject? findObjectIdx? StateIndex.findObjIdx?
  dsimp only
  rw [hobjs, hix.1, hix.2.1, hix.2.2.1]

private theorem logMsg_battlefield (g : Game) (msg : String) :
    (g.logMsg msg).battlefield = g.battlefield := by
  have hix := logMsg_stateIndex_objFields g msg
  have hobjs := logMsg_objects g msg
  unfold battlefield zoneObjects StateIndex.zoneIds?
  dsimp only
  rw [hobjs, hix.1, hix.2.2.2]
  simp only [logMsg_findObject?]

private theorem logMsg_players (g : Game) (msg : String) :
    (g.logMsg msg).players = g.players := by
  rw [logMsg_eq_struct]; rfl

private theorem logMsg_stack (g : Game) (msg : String) :
    (g.logMsg msg).stack = g.stack := by
  rw [logMsg_eq_struct]; rfl

private theorem logMsg_pending (g : Game) (msg : String) :
    (g.logMsg msg).pending = g.pending := by
  rw [logMsg_eq_struct]; rfl

private theorem logMsg_activeEffects (g : Game) (msg : String) :
    (g.logMsg msg).activeEffects = g.activeEffects := by
  rw [logMsg_eq_struct]; rfl

private theorem logMsg_tasks (g : Game) (msg : String) :
    (g.logMsg msg).tasks = g.tasks := by
  rw [logMsg_eq_struct]; rfl

private theorem logMsg_sbaPaused (g : Game) (msg : String) :
    (g.logMsg msg).sbaPaused = g.sbaPaused := by
  unfold sbaPaused
  rw [logMsg_pending]

private theorem logMsg_events (g : Game) (msg : String) :
    (g.logMsg msg).events = g.events.push (GameEvent.engine g.turnNumber (.logMsg msg)) := by
  rw [logMsg_eq_struct]; rfl

private theorem wasPermanentDestroyed_logMsg (g : Game) (msg : String) (id : ObjectId) :
    (g.logMsg msg).wasPermanentDestroyed id = g.wasPermanentDestroyed id := by
  unfold wasPermanentDestroyed
  rw [logMsg_events, Array.findSomeRev?_push]
  rfl

/-- CR 702.12b / 701.8a–b / 701.19: When no SBA replacement pause is active and no enclosing
batch is open (`g.currentBatch = none`), destroying an indestructible permanent does not
destroy it (even when `cantBeRegenerated = true`) and reduces strictly to logging the
indestructible message. -/
theorem destroyPermanent_of_indestructible (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    g.destroyPermanent o cause preBattlefield reason cantBeRegenerated =
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed" := by
  unfold destroyPermanent
  simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte]
  have hpre :
      (if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        let preG : Game :=
          { g.withObjects g.openBatch.objects with
            players := g.openBatch.players
            activeEffects := g.openBatch.effects
            stack := g.openBatch.stack }
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)) = (g, o) := by
    simp [hnoBatch]
  change (let (checkG, checkO) :=
      if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        let preG : Game :=
          { g.withObjects g.openBatch.objects with
            players := g.openBatch.players
            activeEffects := g.openBatch.effects
            stack := g.openBatch.stack }
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)
    if checkG.hasIndestructible checkO then
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
    else _) = _
  rw [hpre]
  simp only [hind, ↓reduceIte]

/-- CR 702.12b / 701.8a–b: Even inside an open batch whose `openBatch.objects` snapshot is
empty, `Game.destroyPermanent` checks `g.hasIndestructible o` and refuses to destroy an
indestructible permanent. -/
theorem destroyPermanent_of_indestructible_openBatch_empty (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hempty : g.openBatch.objects = #[])
    (hind : g.hasIndestructible o = true) :
    g.destroyPermanent o cause preBattlefield reason cantBeRegenerated =
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed" := by
  unfold destroyPermanent
  simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte]
  have hpre :
      (if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        let preG : Game :=
          { g.withObjects g.openBatch.objects with
            players := g.openBatch.players
            activeEffects := g.openBatch.effects
            stack := g.openBatch.stack }
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)) = (g, o) := by
    simp [hempty]
  change (let (checkG, checkO) :=
      if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        let preG : Game :=
          { g.withObjects g.openBatch.objects with
            players := g.openBatch.players
            activeEffects := g.openBatch.effects
            stack := g.openBatch.stack }
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)
    if checkG.hasIndestructible checkO then
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
    else _) = _
  rw [hpre]
  simp only [hind, ↓reduceIte]

/-- CR 702.12b / 608.2f / 704.3 / 701.8b: Inside an enclosing simultaneous batch, if `o.id`
existed on the battlefield in the pre-batch snapshot `preG` and had indestructible there,
`Game.destroyPermanent` does not destroy `o` (even if an earlier simultaneous destruction in
the same batch already removed an indestructible-granting permanent). -/
theorem destroyPermanent_of_preBatch_indestructible (g : Game) (o preO : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hbatch : g.currentBatch.isSome = true)
    (hne : g.openBatch.objects.isEmpty = false)
    (hfind :
      ({ g.withObjects g.openBatch.objects with
          players := g.openBatch.players
          activeEffects := g.openBatch.effects
          stack := g.openBatch.stack } : Game).findObject? o.id = some preO)
    (hbf : preO.isOnBattlefield = true)
    (hind :
      ({ g.withObjects g.openBatch.objects with
          players := g.openBatch.players
          activeEffects := g.openBatch.effects
          stack := g.openBatch.stack } : Game).hasIndestructible preO = true) :
    g.destroyPermanent o cause preBattlefield reason cantBeRegenerated =
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed" := by
  unfold destroyPermanent
  simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte]
  let preG : Game :=
    { g.withObjects g.openBatch.objects with
      players := g.openBatch.players
      activeEffects := g.openBatch.effects
      stack := g.openBatch.stack }
  have hpre :
      (if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)) = (preG, preO) := by
    have hfind' : preG.findObject? o.id = some preO := hfind
    simp only [hbatch, hne, Bool.not_false, Bool.and_self, ↓reduceIte, hfind', hbf]
  have hind' : preG.hasIndestructible preO = true := hind
  change (let (checkG, checkO) :=
      if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)
    if checkG.hasIndestructible checkO then
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
    else _) = _
  rw [hpre]
  simp only [hind', ↓reduceIte]

/-- CR 702.12b / 701.8a–b: Destroying an indestructible permanent leaves `g.objects` completely
unchanged (it remains in its zone with its counters, shield counters, regeneration shields,
damage, and attachments untouched). -/
theorem destroyPermanent_preserves_objects_of_indestructible (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).objects = g.objects := by
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact logMsg_objects g _

/-- CR 702.12b / 701.8a–b: Destroying an indestructible permanent leaves `g.findObject? id`
unchanged for every object ID (in particular, `o.id` stays on the battlefield with identical
status). -/
theorem destroyPermanent_preserves_findObject?_of_indestructible (g : Game) (o : GameObject)
    (id : ObjectId)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).findObject? id =
      g.findObject? id := by
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact logMsg_findObject? g _ id

/-- CR 702.12b / 701.8a–b: Destroying an indestructible permanent leaves `g.battlefield`
unchanged. -/
theorem destroyPermanent_preserves_battlefield_of_indestructible (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).battlefield =
      g.battlefield := by
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact logMsg_battlefield g _

/-- CR 702.12b / 701.8a–b: Destroying an indestructible permanent leaves `g.players`, `g.stack`,
`g.pending`, `g.activeEffects`, `g.tasks`, and `g.sbaPaused` unchanged (no graveyard ownership
list mutation, no replacement choice prompt, and no queued follow-up work). -/
theorem destroyPermanent_preserves_state_of_indestructible (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    let g' := g.destroyPermanent o cause preBattlefield reason cantBeRegenerated
    g'.players = g.players ∧
      g'.stack = g.stack ∧
      g'.pending = g.pending ∧
      g'.activeEffects = g.activeEffects ∧
      g'.tasks = g.tasks ∧
      g'.sbaPaused = g.sbaPaused := by
  dsimp only
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact ⟨logMsg_players g _, logMsg_stack g _, logMsg_pending g _,
    logMsg_activeEffects g _, logMsg_tasks g _, logMsg_sbaPaused g _⟩

/-- CR 702.12b / 701.8a–c / 122.1c: Destroying an indestructible permanent appends only a
single engine `.logMsg` event to `g.events`—emitting zero zone-movement,
regeneration-consumption, or shield-counter-removal rules events. -/
theorem destroyPermanent_events_of_indestructible (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).events =
      g.events.push
        (GameEvent.engine g.turnNumber
          (.logMsg s!"{g.name o} is indestructible and isn't destroyed")) := by
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact logMsg_events g _

/-- CR 702.12b / 701.8a–c: Attempting to destroy an indestructible permanent leaves
`Game.wasPermanentDestroyed` unchanged for every object ID (in particular, a permanent not
previously destroyed is still not counted as `"destroyed this way"`). -/
theorem wasPermanentDestroyed_destroyPermanent_of_indestructible (g : Game) (o : GameObject)
    (id : ObjectId)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).wasPermanentDestroyed
        id =
      g.wasPermanentDestroyed id := by
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact wasPermanentDestroyed_logMsg g _ id

/-- CR 702.12b / 701.8a–b: Running `Game.destroyPermanentsLoop` on a singleton indestructible
battlefield permanent `#[o.id]` (outside an open batch and not SBA-paused) does not destroy it,
leaving `objects`, `battlefield`, `findObject?`, `pending`, and `wasPermanentDestroyed`
unchanged. -/
theorem destroyPermanentsLoop_singleton_of_indestructible (g : Game) (o : GameObject)
    (logMsgAfter : Option String := none)
    (preBattlefield : Option (Array GameObject) := none)
    (cause : Option EventCause := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hfind : g.findObject? o.id = some o)
    (hbf : o.isOnBattlefield = true)
    (hind : g.hasIndestructible o = true) :
    let g' :=
      g.destroyPermanentsLoop #[o.id] logMsgAfter preBattlefield cause cantBeRegenerated
    g'.objects = g.objects ∧
      g'.battlefield = g.battlefield ∧
      g'.findObject? o.id = some o ∧
      g'.pending = g.pending ∧
      g'.wasPermanentDestroyed o.id = g.wasPermanentDestroyed o.id := by
  dsimp only
  have hloop :
      g.destroyPermanentsLoop #[o.id] logMsgAfter preBattlefield cause cantBeRegenerated =
        let g1 := g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
        match logMsgAfter with
        | some msg => g1.logMsg msg
        | none => g1 := by
    unfold destroyPermanentsLoop
    simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte, Array.size_singleton, Nat.lt_irrefl]
    have hdest := destroyPermanent_of_indestructible g o cause (some (preBattlefield.getD g.battlefield))
      none cantBeRegenerated hnotPaused hnoBatch hind
    have hnotPaused1 :
        (g.logMsg s!"{g.name o} is indestructible and isn't destroyed").sbaPaused = false := by
      rw [logMsg_sbaPaused, hnotPaused]
    cases logMsgAfter with
    | none =>
      simp [hfind, hbf, hdest, hnotPaused1]
    | some msg =>
      simp [hfind, hbf, hdest, hnotPaused1]
  rw [hloop]
  cases logMsgAfter with
  | none =>
    refine ⟨logMsg_objects g _, logMsg_battlefield g _, ?_, logMsg_pending g _,
      wasPermanentDestroyed_logMsg g _ o.id⟩
    rw [logMsg_findObject?, hfind]
  | some msg =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [logMsg_objects, logMsg_objects]
    · rw [logMsg_battlefield, logMsg_battlefield]
    · rw [logMsg_findObject?, logMsg_findObject?, hfind]
    · rw [logMsg_pending, logMsg_pending]
    · rw [wasPermanentDestroyed_logMsg, wasPermanentDestroyed_logMsg]

/-! ### 6. CR 702.12b / CR 704.3 / CR 704.5f–h — State-Based Action Victim Selection (`Game.runSingleSbaPassWith`) -/

/-- Exact CR 704.5f–h / CR 702.12b specification of the creature-victim move list `victims`
computed against the pre-pass battlefield state `g` inside `Game.runSingleSbaPassWith`:
1. **Soundness**: every `m ∈ victims` corresponds to a battlefield creature `o ∈ g.battlefield`
   satisfying exactly one of CR 704.5f (toughness ≤ 0, `verb = some .put`), CR 704.5g (positive
   toughness, marked damage ≥ toughness, **not indestructible**, `verb = some .destroy`), or
   CR 704.5h (positive toughness, damage < toughness, dealt deathtouch damage since last SBA,
   **not indestructible**, `verb = some .destroy`).
2. **CR 704.5f completeness (indestructible-independent)**: every battlefield creature with
   toughness ≤ 0 produces a `.zeroOrLessToughness` move with `verb = some .put`, even if
   `g.hasIndestructible o = true`.
3. **CR 704.5g completeness (non-indestructible lethal damage)**: every non-indestructible
   battlefield creature with positive toughness and marked damage ≥ toughness produces a
   `.lethalDamage` move with `verb = some .destroy`.
4. **CR 704.5h completeness (non-indestructible deathtouch damage)**: every non-indestructible
   battlefield creature with positive toughness, marked damage < toughness, and
   `g.deathtouchDealtSinceLastSba o.id = true` produces a `.deathtouchDamage` move with
   `verb = some .destroy`.
5. **CR 702.12b / 704.5g–h indestructible exemption**: no `.lethalDamage` or `.deathtouchDamage`
   move in `victims` is ever emitted for an indestructible creature (every such move's witness
   `o ∈ g.battlefield` satisfies `g.hasIndestructible o = false`), and whenever every
   battlefield object matching `oid` has positive toughness and indestructible, `oid` does not
   appear in `victims` at all. -/
structure SbaCreatureVictimsSpec (g : Game) (victims : Array SbaGraveyardMove) : Prop where
  sound : ∀ m ∈ victims,
    ∃ o ∈ g.battlefield,
      o.id = m.objectId ∧
      g.isCreature o = true ∧
      ((g.toughness o ≤ 0 ∧ m.sba = .zeroOrLessToughness ∧ m.verb = some .put) ∨
       (0 < g.toughness o ∧ o.status.damage ≥ g.toughness o ∧
         g.hasIndestructible o = false ∧
         m.sba = .lethalDamage ∧ m.verb = some .destroy) ∨
       (0 < g.toughness o ∧ ¬(o.status.damage ≥ g.toughness o) ∧
         g.deathtouchDealtSinceLastSba o.id = true ∧
         g.hasIndestructible o = false ∧
         m.sba = .deathtouchDamage ∧ m.verb = some .destroy))
  zeroToughness_included : ∀ o ∈ g.battlefield,
    g.isCreature o = true → g.toughness o ≤ 0 →
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .zeroOrLessToughness ∧ m.verb = some .put
  lethalDamage_included : ∀ o ∈ g.battlefield,
    g.isCreature o = true → 0 < g.toughness o → o.status.damage ≥ g.toughness o →
    g.hasIndestructible o = false →
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .lethalDamage ∧ m.verb = some .destroy
  deathtouchDamage_included : ∀ o ∈ g.battlefield,
    g.isCreature o = true → 0 < g.toughness o → ¬(o.status.damage ≥ g.toughness o) →
    g.deathtouchDealtSinceLastSba o.id = true → g.hasIndestructible o = false →
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .deathtouchDamage ∧ m.verb = some .destroy

/-- CR 702.12b / 704.5g–h: Every `.lethalDamage` or `.deathtouchDamage` move in a valid SBA
victim list has a non-indestructible, positive-toughness battlefield creature witness and uses
`verb = some .destroy`. -/
theorem SbaCreatureVictimsSpec.destroy_sba_requires_not_indestructible {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    {m : SbaGraveyardMove} (hm : m ∈ victims)
    (hkind : m.sba = .lethalDamage ∨ m.sba = .deathtouchDamage) :
    ∃ o ∈ g.battlefield,
      o.id = m.objectId ∧ g.isCreature o = true ∧ 0 < g.toughness o ∧
      g.hasIndestructible o = false ∧ m.verb = some .destroy := by
  rcases hspec.sound m hm with ⟨o, hbf, hid, hcr, hcase⟩
  rcases hcase with ⟨_, hz, _⟩ | ⟨ht, _, hind, _, hverb⟩ | ⟨ht, _, _, hind, _, hverb⟩
  · rcases hkind with hl | hd
    · rw [hz] at hl; exact StateBasedAction.noConfusion hl
    · rw [hz] at hd; exact StateBasedAction.noConfusion hd
  · exact ⟨o, hbf, hid, hcr, ht, hind, hverb⟩
  · exact ⟨o, hbf, hid, hcr, ht, hind, hverb⟩

/-- CR 702.12b / 704.5g–h: If every battlefield object with ID `oid` is indestructible (or not
a positive-toughness creature) with positive toughness when a creature, then `oid` is absent
from `victims` altogether—ignoring both CR 704.5g lethal damage and CR 704.5h deathtouch
damage. -/
theorem SbaCreatureVictimsSpec.indestructible_pos_toughness_not_mem {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (oid : ObjectId)
    (hall : ∀ o ∈ g.battlefield, o.id = oid →
      g.isCreature o = true → 0 < g.toughness o ∧ g.hasIndestructible o = true) :
    ∀ m ∈ victims, m.objectId ≠ oid := by
  intro m hm heq
  rcases hspec.sound m hm with ⟨o, hbf, hid, hcr, hcase⟩
  have hoid : o.id = oid := hid.trans heq
  rcases hall o hbf hoid hcr with ⟨htpos, hind⟩
  rcases hcase with ⟨htle, _, _⟩ | ⟨_, _, hnoInd, _, _⟩ | ⟨_, _, _, hnoInd, _, _⟩
  · omega
  · exact Bool.noConfusion (hnoInd.symm.trans hind)
  · exact Bool.noConfusion (hnoInd.symm.trans hind)

/-- CR 702.12b / 704.5g–h (under `Game.DistinctObjectIds`): An indestructible battlefield
creature `o` with `0 < g.toughness o` is never included in `victims`, regardless of how much
damage is marked on it (`o.status.damage ≥ g.toughness o`) and regardless of whether a source
with deathtouch dealt damage to it (`g.deathtouchDealtSinceLastSba o.id = true`). -/
theorem SbaCreatureVictimsSpec.indestructible_creature_excluded_of_distinctIds {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (hdist : DistinctObjectIds g.objects)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (htpos : 0 < g.toughness o) (hind : g.hasIndestructible o = true)
    (hbfSub : ∀ x ∈ g.battlefield, x ∈ g.objects) :
    ∀ m ∈ victims, m.objectId ≠ o.id := by
  apply hspec.indestructible_pos_toughness_not_mem o.id
  intro x hxbf hxid _
  have hxeq : x = o := by
    rcases Array.mem_iff_getElem.mp (hbfSub x hxbf) with ⟨i, hi, rfl⟩
    rcases Array.mem_iff_getElem.mp (hbfSub o hbf) with ⟨j, hj, rfl⟩
    have hij : i = j := hdist i j hi hj hxid
    subst hij
    rfl
  subst hxeq
  exact ⟨htpos, hind⟩

/-- CR 704.5f / 702.12b: An indestructible battlefield creature with toughness `≤ 0` is STILL
included in `victims` with `sba = .zeroOrLessToughness` and `verb = some .put` (not
destruction). -/
theorem SbaCreatureVictimsSpec.indestructible_zero_toughness_still_dies {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (hcr : g.isCreature o = true) (htle : g.toughness o ≤ 0)
    (_hind : g.hasIndestructible o = true) :
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .zeroOrLessToughness ∧ m.verb = some .put :=
  hspec.zeroToughness_included o hbf hcr htle

private theorem sbaCreatureVictimsSpec_filterMap (g : Game) :
    SbaCreatureVictimsSpec g
      (g.battlefield.filterMap (fun o =>
        if !g.isCreature o then none
        else
          let t := g.toughness o
          if t ≤ 0 then
            some {
              objectId := o.id
              reason := s!"{g.name o} dies (toughness {t})"
              verb := some .put
              sba := .zeroOrLessToughness
            }
          else if o.status.damage ≥ t && !g.hasIndestructible o then
            some {
              objectId := o.id
              reason := s!"{g.name o} dies from lethal damage"
              verb := some .destroy
              sba := .lethalDamage
            }
          else if g.deathtouchDealtSinceLastSba o.id && !g.hasIndestructible o then
            some {
              objectId := o.id
              reason := s!"{g.name o} dies from deathtouch"
              verb := some .destroy
              sba := .deathtouchDamage
            }
          else none)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap] at hm
    rcases hm with ⟨o, hoMem, hfo⟩
    have hoBf : o ∈ g.battlefield := Array.mem_toList_iff.mp hoMem
    cases hcr : g.isCreature o with
    | false =>
      simp [hcr] at hfo
    | true =>
      simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfo
      by_cases htle : g.toughness o ≤ 0
      · simp only [htle, ↓reduceIte, Option.some.injEq] at hfo
        subst hfo
        exact ⟨o, hoBf, rfl, hcr, Or.inl ⟨htle, rfl, rfl⟩⟩
      · have htpos : 0 < g.toughness o := by omega
        simp only [htle, ↓reduceIte] at hfo
        by_cases hdmg : o.status.damage ≥ g.toughness o
        · cases hind : g.hasIndestructible o with
          | true =>
            simp [hdmg, hind] at hfo
          | false =>
            simp only [hdmg, hind, Bool.not_false, Bool.and_true, decide_true, ↓reduceIte,
              Option.some.injEq] at hfo
            subst hfo
            exact ⟨o, hoBf, rfl, hcr, Or.inr (Or.inl ⟨htpos, hdmg, hind, rfl, rfl⟩)⟩
        · simp only [hdmg, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hfo
          cases hdt : g.deathtouchDealtSinceLastSba o.id with
          | false =>
            simp [hdt] at hfo
          | true =>
            cases hind : g.hasIndestructible o with
            | true =>
              simp [hdt, hind] at hfo
            | false =>
              simp only [hdt, hind, Bool.not_false, Bool.and_self, ↓reduceIte,
                Option.some.injEq] at hfo
              subst hfo
              exact ⟨o, hoBf, rfl, hcr, Or.inr (Or.inr ⟨htpos, hdmg, hdt, hind, rfl, rfl⟩)⟩
  · intro o hbf hcr htle
    refine ⟨{
      objectId := o.id
      reason := s!"{g.name o} dies (toughness {g.toughness o})"
      verb := some .put
      sba := .zeroOrLessToughness
    }, ?_, rfl, rfl, rfl⟩
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap]
    refine ⟨o, Array.mem_toList_iff.mpr hbf, ?_⟩
    simp [hcr, htle]
  · intro o hbf hcr htpos hdmg hind
    have hnotle : ¬(g.toughness o ≤ 0) := by omega
    refine ⟨{
      objectId := o.id
      reason := s!"{g.name o} dies from lethal damage"
      verb := some .destroy
      sba := .lethalDamage
    }, ?_, rfl, rfl, rfl⟩
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap]
    refine ⟨o, Array.mem_toList_iff.mpr hbf, ?_⟩
    simp [hcr, hnotle, hdmg, hind]
  · intro o hbf hcr htpos hnodmg hdt hind
    have hnotle : ¬(g.toughness o ≤ 0) := by omega
    refine ⟨{
      objectId := o.id
      reason := s!"{g.name o} dies from deathtouch"
      verb := some .destroy
      sba := .deathtouchDamage
    }, ?_, rfl, rfl, rfl⟩
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap]
    refine ⟨o, Array.mem_toList_iff.mpr hbf, ?_⟩
    simp [hcr, hnotle, hnodmg, hdt, hind]

/-- CR 702.12b / 704.3 / 704.5f–h: Direct assumption-guarantee theorem on
`Game.runSingleSbaPassWith` itself: if `runSweep` is replaced by any `runSweep'` that agrees
with `runSweep` whenever `victims` satisfies `SbaCreatureVictimsSpec g0 victims` and
`preBf = g0.battlefield` (for the batch-entry state `g0`), then `runSingleSbaPassWith` produces
the exact same result under `runSweep` and `runSweep'`. In particular, `runSingleSbaPassWith`
never invokes `runSweep` with a `victims` list violating `SbaCreatureVictimsSpec`. -/
theorem runSingleSbaPassWith_congr_of_victims_spec (g : Game)
    (flushLinkedExile : Game → Game)
    (runSweep runSweep' : Game → Array SbaGraveyardMove → Array GameObject →
      Array SbaGraveyardMove → Array SbaGraveyardMove → Array ObjectId →
      Array ObjectId → Array ObjectId → Array (ObjectId × ObjectId) →
      Array (ObjectId × ObjectId) → Array (PlayerId × String × Array ObjectId) →
      Bool → Game × (Bool × Bool))
    (hcongr : ∀ (g0 st : Game) victims pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed,
      SbaCreatureVictimsSpec g0 victims →
      runSweep st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed =
      runSweep' st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed) :
    g.runSingleSbaPassWith flushLinkedExile runSweep =
      g.runSingleSbaPassWith flushLinkedExile runSweep' := by
  unfold runSingleSbaPassWith
  split
  · rfl
  · dsimp only
    have hinner : ∀ (f1 f2 : Game → Game × (Bool × Bool)),
        f1 = f2 →
        (let r := g.withBatchCoreReturn none f1
         let g1 := flushLinkedExile r.1
         (g1, r.2.1 || g1.sbaPaused)) =
        (let r := g.withBatchCoreReturn none f2
         let g1 := flushLinkedExile r.1
         (g1, r.2.1 || g1.sbaPaused)) := by
      intro f1 f2 hf; subst hf; rfl
    apply hinner
    funext g0
    cases g0.pending with
    | chooseReplacement _ _ => rfl
    | _ =>
      dsimp only
      split
      · rfl
      · exact hcongr g0 _ _ _ _ _ _ _ _ _ _ _ (sbaCreatureVictimsSpec_filterMap g0)

/-! ### 7. CR 702.12b / CR 120.4a / CR 702.2c / CR 702.19b — Lethal Damage Calculation Independence -/

/-- CR 120.4a / 702.2c / 702.12b: For a non-planeswalker creature with no deathtouch damage
since the last SBA check, `Game.lethalDamageThreshold` depends strictly on remaining toughness
and whether the incoming source has deathtouch—even if the creature has indestructible
(`g.hasIndestructible o` is unconstrained). -/
theorem lethalDamageThreshold_creature_nonPW (g : Game) (o : GameObject) (deathtouch : Bool)
    (hcr : g.isCreature o = true) (hnpw : g.isPlaneswalker o = false)
    (hndt : g.deathtouchDealtSinceLastSba o.id = false) :
    g.lethalDamageThreshold o deathtouch =
      let rem := (g.toughness o - o.status.damage).toNat
      if deathtouch then Nat.min rem 1 else rem := by
  unfold lethalDamageThreshold
  simp [hcr, hnpw, hndt]

/-- CR 702.19b / 702.2c / 702.12b: For a blocking creature with remaining toughness
`max (g.toughness o - o.status.damage - damageAssignedTo already o.id) 0 > 0` and no prior
deathtouch combat damage assigned to it in `already`, `Game.lethalRemaining` returns `1` for a
deathtouch attacker and the remaining toughness otherwise—independently of whether the blocker
has indestructible (`g.hasIndestructible o` is unconstrained). -/
theorem lethalRemaining_indestructible_independent (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) (fromDeathtouch : Bool)
    (hpos : 0 < g.toughness o - o.status.damage - damageAssignedTo already o.id)
    (hnoDt :
      already.any (fun a =>
        a.toCreatures.any (fun p => p.1 == o.id && p.2 > 0) &&
          match g.findObject? a.source with
          | some src => g.hasDeathtouch src
          | none => false) = false) :
    g.lethalRemaining o already fromDeathtouch =
      if fromDeathtouch then 1
      else g.toughness o - o.status.damage - damageAssignedTo already o.id := by
  unfold lethalRemaining
  dsimp only
  have hmax : max (g.toughness o - o.status.damage - damageAssignedTo already o.id) 0 =
      g.toughness o - o.status.damage - damageAssignedTo already o.id := by
    omega
  have hne : (g.toughness o - o.status.damage - damageAssignedTo already o.id == 0) = false :=
    beq_false_of_ne (by omega)
  rw [hmax, hne]
  simp only [Bool.false_or]
  split
  · rename_i h
    exact Bool.noConfusion (hnoDt.symm.trans h)
  · rfl

end Game
end Mtg.Engine
