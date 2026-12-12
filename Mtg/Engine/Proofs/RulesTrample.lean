import Mtg.Engine.Game.Combat
import Mtg.Engine.Proofs.LayersLayer6
import Mtg.Engine.Proofs.RulesCombat

/-!
# CR 702.19 Trample Rule Proofs (`Mtg.Engine.Proofs.RulesTrample`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 702.19
(Trample)** and its interactions with CR 101.2, CR 113.6, CR 113.7a, CR 122.1b,
CR 305.7, CR 506.4c, CR 510.1a/c/d/e, CR 612.2 / 613.1c, CR 613.1a/f,
CR 702.2c, CR 702.178b, CR 708.2a, and CR 800.4e:

- **CR 702.19a** (static ability AST, canonical Oracle name, `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?`, tag matching, empty `KeywordAbility.expand`,
  zero expanded triggers, Layer-3 text-change invariance, and LKI
  `EventObject.hasTrample` / `EventObject.hasSimpleKeyword ... .trample`
  consistency)
- **CR 702.19g** (redundancy of multiple instances of trample on the same object:
  `isCumulative = false`, `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .trample ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_trample_count_le_one` / `currentKeywords_trample_count`
  whenever the base card or LKI snapshot has at most one printed trample
  instance)
- **CR 122.1b** (trample keyword counters: `CounterKind.trample.oracleName`,
  `CounterKind.trample.grantedKeyword?`,
  `CounterKind.grantedKeyword?_eq_trample_iff`,
  `CounterKind.trample_mem_keywordCounters`,
  `keywordCounterAbilities_hasTrample_iff`, and single-instance deduplication
  across arbitrary positive trample-counter counts in
  `keywordCounterAbilities_trample_count`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (battlefield-only zone scope in `keywordFunctionsInZone` for off-battlefield
  `Max speed —` self-grants, `resolveProtectionKeywords` and
  `baseKeywordsWithCounters` characterizations for LKI snapshots, face-down
  permanents, and face-up permanents, `hasTrample_lkiSnapshot`,
  `mkLayer6InitState` masked/face-up/count bounds, `applyLayer6Removal` /
  `applyLayer6Entry` / `finalizeLayer6State` / `evalLayer6Loop` /
  `runLayer6Entries` / `evalLayer6Aux` trample semantics and `countSimple ≤ 1`
  preservation, `evalLayer6Fast` vs. `evalLayer6` agreement, and
  `Game.snapshot` agreement on trample)
- **CR 702.19a / CR 510.1a,d** (attacking-only scope: trample has no effect when
  a creature is blocking — `canAssignCombatDamageToDefendingPlayer _ _ false = false`,
  `checkCombatAssignment _ _ false _` rejects any `toPlayer > 0` and depends only
  on blocking status, `toPlayer = 0`, `creaturesBlockedBy`, and `combatDamageAmount`,
  and `defaultCombatAssignment`, `combatDamageToAssign`, and
  `needsCombatDamageChoice` for `forAttackers = false` never consult `hasTrample`)
- **CR 702.19b,d,f / CR 506.4c / CR 510.1a,c,e / CR 702.2c / CR 800.4e**
  (attacking combat damage assignment:
  - `canAssignCombatDamageToDefendingPlayer`, `combatDamageToAssign`, and
    `hasLiveAttackDestination` under blocked/unblocked, trample/non-trample, and
    removed-planeswalker / departed-defender conditions
  - `lethalRemaining` and `damageAssignedTo` accounting for marked damage,
    co-assigned damage from other creatures in the same step's `batch` (CR 510.1e),
    and deathtouch (CR 702.2c)
  - `checkCombatAssignment` and `checkCombatAssignmentBatch` for blocked
    attackers with remaining blockers: assigning excess `toPlayer > 0` (without a
    CR 609.4 `creatureMayAssignDamageAsUnblocked` override) requires both
    `g.hasTrample src = true` and every blocker assigned lethal damage
    (`lethalRemaining b batch ≤ 0`); assigning `toPlayer = 0` remains legal even
    without assigning lethal damage to all blockers or when putting all excess
    damage onto blockers; and excess assignment is accepted once all blockers have
    lethal damage (CR 702.19b)
  - `checkCombatAssignment` for blocked attackers with no remaining blockers:
    trample assigns full `combatDamageAmount` to a live attack destination
    (CR 702.19d), whereas non-trample without `creatureMayAssignDamageAsUnblocked`
    assigns `0` (CR 510.1c)
  - `checkCombatAssignment` when `hasLiveAttackDestination = false` (such as an
    attacked planeswalker removed from combat under CR 506.4c / 702.19f or a
    departed player under CR 800.4e): `toPlayer` must be `0` even with trample)
- **CR 702.19b,d,f / CR 510.1a,c** (`trampleAssignStep` conservation and
  `defaultCombatAssignment` exact closed forms for single-blocker excess/shortfall,
  dead-destination fallback, blocked zero-blocker trample vs. non-trample, and
  multi-blocker validity corollary from `defaultCombatAssignment_ok`).

Note on unmodeled variants & scope: the *trample over planeswalkers* variant
keyword (**CR 702.19c**, **CR 702.19e**, and the second sentence of
**CR 702.19g**) and attacking *battles* (**CR 310**) are not modeled in
`Mtg.Engine`. For **CR 702.19a**, Section 5 proves that blocking combat damage
assignment (`forAttackers = false`) is independent of `Game.hasTrample`
(noncombat damage execution in `Damage.lean` does not consult `Game.hasTrample`
and has no assignment step). For **CR 702.19f**, the assignment-legality and
default-assignment theorems prove that `hasLiveAttackDestination = false`
(including an attacked planeswalker removed from combat or off the battlefield)
rejects any `asgn.toPlayer > 0` even with trample and sets `toPlayer = 0` in
`defaultCombatAssignment` (non-spillover routing of `toPlayer` to a live
attacked planeswalker during damage dealing is handled by private
`dealCombatStepToPlayerOrPw` in `Combat.lean` rather than proved here).
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ObjectId`, String & Array Helpers for `Keyword.trample` -/

private theorem simpleKeyword_beq_trample_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.trample) = true ↔ sk = .trample := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem trample_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.trample == sk) = true ↔ sk = .trample := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_trample_iff (k : KeywordAbility) :
    (k == Keyword.trample) = true ↔ k = Keyword.trample := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.trample) = true ↔
      KeywordAbility.simple sk = .simple .trample
    rw [simpleKeyword_beq_trample_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem trample_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.trample == k) = true ↔ k = Keyword.trample := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.trample == sk) = true ↔
      KeywordAbility.simple sk = .simple .trample
    rw [trample_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_trample_symm (k : KeywordAbility) :
    (Keyword.trample == k) = (k == Keyword.trample) :=
  Bool.eq_iff_iff.mpr
    ((trample_beq_keyword_iff k).trans (keyword_beq_trample_iff k).symm)

private theorem objectId_beq_iff_trample (a b : ObjectId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ ObjectId.mk r1 = ObjectId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem list_countTrample_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.trample then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.trample) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_trample_push (ks : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .trample =
      KeywordAbility.countSimple ks .trample +
        if (k == Keyword.trample) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.trample) = true
  · simp [Keyword.trample] at hk ⊢
    simp [hk]
  · simp [Keyword.trample] at hk ⊢
    simp [hk]

private theorem hasTrample_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasTrample ks = ks.toList.any (· == Keyword.trample) := by
  unfold KeywordAbility.hasTrample KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.trample == x) =
      (fun x : KeywordAbility => x == Keyword.trample) := by
    funext x
    exact keyword_beq_trample_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countTrample_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.trample) = false) :
    xs.foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_trample_eq_zero_of_not_hasTrample
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasTrample ks = false) :
    KeywordAbility.countSimple ks .trample = 0 := by
  rw [hasTrample_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countTrample_eq_zero_of_any_false h

private theorem list_countTrample_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.trample) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.trample) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countTrample_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.trample) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_trample_pos_of_hasTrample {ks : Array KeywordAbility}
    (h : KeywordAbility.hasTrample ks = true) :
    0 < KeywordAbility.countSimple ks .trample := by
  rw [hasTrample_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countTrample_pos_of_any_true h

private theorem list_filter_countTrample_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.trample) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countTrample_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.trample) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countTrample_foldl (rest.filter p) 1,
          list_countTrample_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_trample_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .trample ≤
      KeywordAbility.countSimple ks .trample := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countTrample_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_trample (s : String)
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

private theorem list_foldl_int_shift_tr {α : Type} (xs : List α) (f : α → Int) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init =
      init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f x), ih (0 + f x)]
    omega

private theorem list_foldl_int_nonneg_tr {α : Type} (xs : List α) (f : α → Int) (init : Int)
    (hinit : 0 ≤ init) (hf : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ xs.foldl (fun acc x => acc + f x) init := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · have := hf x List.mem_cons_self; omega
    · intro y hy; exact hf y (List.mem_cons_of_mem _ hy)

private theorem list_foldl_int_ge_of_mem_tr {α : Type} (xs : List α) (f : α → Int)
    (hf : ∀ x ∈ xs, 0 ≤ f x) {a : α} (ha : a ∈ xs) :
    f a ≤ xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [list_foldl_int_shift_tr rest f (f x)]
    rcases List.mem_cons.mp ha with rfl | hrest
    · have hrestNn := list_foldl_int_nonneg_tr rest f 0 (Int.le_refl 0)
        (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      omega
    · have hxNn := hf x List.mem_cons_self
      have hrec := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hrest
      omega

/-! ### 1. CR 702.19a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.19a: Canonical Oracle text name of `SimpleKeyword.trample`. -/
theorem trample_oracleName :
    SimpleKeyword.trample.oracleName = "trample" := rfl

/-- CR 702.19a: `SimpleKeyword.trample` belongs to `SimpleKeyword.all`. -/
theorem trample_mem_all : SimpleKeyword.trample ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.19a: `SimpleKeyword.ofName?` parses `"trample"` to `some .trample`. -/
theorem trample_ofName? :
    SimpleKeyword.ofName? "trample" = some .trample := by
  unfold SimpleKeyword.ofName?
  have htr : "trample".trimAscii.copy = "trample" :=
    trimAscii_copy_eq_self_of_no_ws_trample "trample" (by decide)
  have hlow : "trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.19a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Trample"` to
`some .trample`. -/
theorem trample_ofName?_title :
    SimpleKeyword.ofName? "Trample" = some .trample := by
  unfold SimpleKeyword.ofName?
  have htr : "Trample".trimAscii.copy = "Trample" :=
    trimAscii_copy_eq_self_of_no_ws_trample "Trample" (by decide)
  have hlow : "Trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.19g: Multiple instances of trample on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem trample_not_cumulative :
    SimpleKeyword.trample.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.19a: Layer-3 text-changing effects leave `Keyword.trample`
unchanged. -/
theorem applyTextChanges_trample (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.trample = Keyword.trample := by
  change (if tcs.isEmpty then Keyword.trample else _) = Keyword.trample
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.19a: `KeywordAbility.ofSimpleName?` parses `"trample"` to
`some Keyword.trample`. -/
theorem ofSimpleName?_trample :
    KeywordAbility.ofSimpleName? "trample" = some Keyword.trample := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "trample".trimAscii.copy = "trample" :=
    trimAscii_copy_eq_self_of_no_ws_trample "trample" (by decide)
  have hlow : "trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.trample_ofName?]
  rfl

/-- CR 702.19a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Trample"` to
`some Keyword.trample`. -/
theorem ofSimpleName?_trample_title :
    KeywordAbility.ofSimpleName? "Trample" = some Keyword.trample := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Trample".trimAscii.copy = "Trample" :=
    trimAscii_copy_eq_self_of_no_ws_trample "Trample" (by decide)
  have hlow : "Trample".map Char.toLower = "trample" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.trample_ofName?]
  rfl

/-- CR 702.19a: `Keyword.trample` matches the simple keyword tag `.simple sk` if and only if
`sk = .trample`. -/
theorem matchesTag_trample_simple_iff (sk : SimpleKeyword) :
    Keyword.trample.matchesTag (.simple sk) = true ↔ sk = .trample := by
  change (SimpleKeyword.trample == sk) = true ↔ sk = .trample
  exact trample_beq_simpleKeyword_iff sk

/-- CR 702.19a: `Keyword.trample` never matches any parameterized keyword tag. -/
theorem matchesTag_trample_param (pt : ParamKeywordTag) :
    Keyword.trample.matchesTag (.param pt) = false := rfl

/-- CR 702.19a: Trample is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_trample_empty :
    KeywordAbility.expand Keyword.trample = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.19a: Layer-3 text-changing effects neither add nor remove trample
from any keyword array. -/
theorem hasTrample_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasTrample (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasTrample ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.trample) =
        (k == Keyword.trample) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.trample) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasTrample
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasTrample ks
  split
  · rfl
  · rw [hasTrample_eq_any_list, hasTrample_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.trample) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.trample) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.19a: Layer-3 text-changing effects preserve the exact number of
trample instances in any keyword array. -/
theorem countSimple_applyTextChanges_trample (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .trample =
      KeywordAbility.countSimple ks .trample := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.trample) =
        (k == Keyword.trample) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.trample) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .trample =
    KeywordAbility.countSimple ks .trample
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.trample) = true then n + 1
          else n) =
        (if (k == Keyword.trample) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.trample) = true then n + 1
          else n) =
        (fun n k => if (k == Keyword.trample) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.19g — Redundancy & Deduplication of Multiple Trample Instances -/

/-- CR 702.19g: Multiple instances of trample on the same creature are redundant. -/
theorem trample_not_cumulative : Keyword.trample.isCumulative = false := rfl

/-- `KeywordAbility.hasTrample ks = true` if and only if `Keyword.trample ∈ ks`. -/
theorem hasTrample_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasTrample ks = true ↔ Keyword.trample ∈ ks := by
  rw [hasTrample_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_trample_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.trample, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .trample` if and only if
`KeywordAbility.hasTrample ks = true`. -/
theorem countSimple_trample_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .trample ↔
      KeywordAbility.hasTrample ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasTrample ks with
    | true => rfl
    | false =>
      have hz := countSimple_trample_eq_zero_of_not_hasTrample h
      omega
  · exact countSimple_trample_pos_of_hasTrample

/-- CR 702.19g: Adding `Keyword.trample` to a keyword array that already has trample is a
no-op. -/
theorem add_trample_of_hasTrample {ks : Array KeywordAbility}
    (h : KeywordAbility.hasTrample ks = true) :
    KeywordAbility.add ks Keyword.trample = ks := by
  unfold add
  have hcont : ks.contains Keyword.trample = true := h
  simp [trample_not_cumulative, hcont]

/-- Adding `Keyword.trample` guarantees `hasTrample = true`. -/
theorem add_trample_hasTrample (ks : Array KeywordAbility) :
    KeywordAbility.hasTrample (KeywordAbility.add ks Keyword.trample) = true := by
  by_cases h : KeywordAbility.hasTrample ks = true
  · rw [add_trample_of_hasTrample h]; exact h
  · have hfalse : ks.contains Keyword.trample = false := Bool.eq_false_iff.mpr h
    rw [hasTrample_iff_mem]
    unfold add
    simp only [trample_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasTrample = true` iff `ks` already had trample or
`k = Keyword.trample`. -/
theorem add_hasTrample_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasTrample (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasTrample ks = true ∨ k = Keyword.trample := by
  rw [hasTrample_iff_mem, hasTrample_iff_mem]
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
      · exact (hasTrample_iff_mem ks).mp hcont

/-- CR 702.19g: Merging two trample instances deduplicates to a single instance. -/
theorem merge_trample_dup :
    KeywordAbility.merge #[Keyword.trample] #[Keyword.trample] =
      #[Keyword.trample] := by
  have htr : KeywordAbility.hasTrample #[Keyword.trample] = true :=
    (hasTrample_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_trample_of_hasTrample htr]

/-- CR 702.19g: Merging `#[Keyword.trample]` into an array that already has trample is a
no-op. -/
theorem merge_trample_of_hasTrample {ks : Array KeywordAbility}
    (h : KeywordAbility.hasTrample ks = true) :
    KeywordAbility.merge ks #[Keyword.trample] = ks := by
  unfold merge
  simp [add_trample_of_hasTrample h]

private theorem foldl_add_hasTrample_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasTrample (xs.foldl add a) = true ↔
      KeywordAbility.hasTrample a = true ∨ Keyword.trample ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasTrample_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has trample iff either input array has trample. -/
theorem merge_hasTrample_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasTrample (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasTrample a = true ∨ KeywordAbility.hasTrample b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasTrample_iff, Array.mem_toList_iff,
    ← hasTrample_iff_mem]

/-- CR 702.19g: Adding `Keyword.trample` to an array with at most one trample instance
produces exactly one trample instance (never two). -/
theorem countSimple_add_trample_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .trample ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.trample) .trample = 1 := by
  by_cases h : KeywordAbility.hasTrample ks = true
  · rw [add_trample_of_hasTrample h]
    have hpos := countSimple_trample_pos_of_hasTrample h
    omega
  · have hfalse : KeywordAbility.hasTrample ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_trample_eq_zero_of_not_hasTrample hfalse
    have hcont : ks.contains Keyword.trample = false := hfalse
    unfold add
    simp only [trample_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_trample_push, hz]
    have hbeq : (Keyword.trample == Keyword.trample) = true := rfl
    simp [hbeq]

/-- CR 702.19g: Adding any keyword `k` to an array with at most one trample instance preserves
`countSimple ... .trample ≤ 1`. -/
theorem countSimple_add_trample_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .trample ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .trample ≤ 1 := by
  by_cases hk : (k == Keyword.trample) = true
  · have heq : k = Keyword.trample := (keyword_beq_trample_iff k).mp hk
    subst heq
    rw [countSimple_add_trample_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_trample_push]
      have hkF : (k == Keyword.trample) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.19g: Merging any keyword array `b` (even containing repeated trample entries) into
an array `a` with at most one trample instance never exceeds one trample instance. -/
theorem countSimple_merge_trample_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .trample ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .trample ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_trample_le_one a k hle)

private theorem foldl_merge_hasTrample_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasTrample (xss.foldl merge acc) = true ↔
      KeywordAbility.hasTrample acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasTrample ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasTrample_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, htr⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, htr⟩
    · rintro (hacc | ⟨ys, (rfl | hys), htr⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr htr)
      · exact Or.inr ⟨ys, hys, htr⟩

/-- `KeywordAbility.mergeAll kss` has trample iff some input array in `kss` has trample. -/
theorem mergeAll_hasTrample_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasTrample (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasTrample ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasTrample_iff]
  have hempty : KeywordAbility.hasTrample #[] = false := by
    simp [KeywordAbility.hasTrample, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.19g: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.trample` instance, regardless of how many trample entries appear across `kss`. -/
theorem countSimple_mergeAll_trample_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .trample ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .trample ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .trample ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_trample_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.19a / 113.7a: `EventObject.hasTrample o` agrees with
`o.hasSimpleKeyword .trample`. -/
theorem hasTrample_eq_hasSimpleKeyword (o : EventObject) :
    o.hasTrample = o.hasSimpleKeyword .trample := rfl

/-- CR 702.19a / 113.7a: `EventObject.hasSimpleKeyword o .trample` agrees with
`KeywordAbility.hasTrample` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_trample_eq_hasTrample (o : EventObject) :
    o.hasSimpleKeyword .trample = KeywordAbility.hasTrample o.keywords := rfl

/-- CR 702.19a / 113.7a: `EventObject.hasTrample o = true` if and only if
`Keyword.trample ∈ o.keywords`. -/
theorem hasTrample_iff_mem (o : EventObject) :
    o.hasTrample = true ↔ Keyword.trample ∈ o.keywords :=
  KeywordAbility.hasTrample_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Trample Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.19a: Canonical Oracle name of `CounterKind.trample`. -/
theorem trample_oracleName :
    CounterKind.trample.oracleName = "trample" := rfl

/-- CR 122.1b / 702.19a: A trample counter grants `Keyword.trample`. -/
theorem trample_grantedKeyword? :
    CounterKind.trample.grantedKeyword? = some Keyword.trample := rfl

/-- CR 122.1b: Only `CounterKind.trample` grants `Keyword.trample` among all counter
kinds. -/
theorem grantedKeyword?_eq_trample_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.trample ↔ k = .trample := by
  cases k <;> simp [grantedKeyword?, Keyword.trample]

/-- CR 122.1b: `(.trample, Keyword.trample)` is present in
`CounterKind.keywordCounters`. -/
theorem trample_mem_keywordCounters :
    (CounterKind.trample, Keyword.trample) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.trample]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_trample {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasTrample (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.trample ↔ p.1 = .trample) :
    KeywordAbility.hasTrample
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasTrample acc = true ∨
        ((.trample, Keyword.trample) ∈ entries ∧
          0 < o.status.counterCount .trample) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.trample ↔ q.1 = .trample :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.trample ↔ k = .trample :=
      huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasTrample_iff]
      by_cases hk : k = .trample
      · subst hk
        have hkw : kw = Keyword.trample := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasTrample #[Keyword.trample] = true :=
          (KeywordAbility.hasTrample_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.trample_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.trample := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.trample, Keyword.trample) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoTr : KeywordAbility.hasTrample
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro htr
          rw [KeywordAbility.hasTrample_iff_mem] at htr
          split at htr
          · exact hkw (Array.eq_of_mem_replicate htr).symm
          · rw [← Array.mem_toList_iff] at htr
            simp only [List.mem_singleton] at htr
            exact hkw htr.symm
        simp only [hnoTr, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .trample
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .trample) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.trample, Keyword.trample) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.19a: `keywordCounterAbilities o` grants `Keyword.trample` if and only if
`o` has at least one trample counter. -/
theorem keywordCounterAbilities_hasTrample_iff (o : GameObject) :
    KeywordAbility.hasTrample (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .trample := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .trample = 0 :=
      counterBag_count_eq_zero_of_isEmpty_trample hemp .trample
    simp [KeywordAbility.hasTrample, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList,
        p.2 = Keyword.trample ↔ p.1 = .trample := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.trample])
    rw [foldl_keywordCounters_hasTrample o CounterKind.keywordCounters.toList #[] huniq]
    have hmem :
        (CounterKind.trample, Keyword.trample) ∈
          CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.trample_mem_keywordCounters
    simp [KeywordAbility.hasTrample, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.19g: Regardless of how many trample counters are on `o`,
`keywordCounterAbilities o` contains `1` trample instance when `o` has at least one
trample counter and `0` otherwise. -/
theorem keywordCounterAbilities_trample_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .trample =
      if 0 < o.status.counterCount .trample then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .trample ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .trample ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .trample ≤ 1 by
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
        · exact KeywordAbility.countSimple_merge_trample_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .trample
  · simp only [hpos, ↓reduceIte]
    have htr : KeywordAbility.hasTrample (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasTrample_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .trample :=
      (KeywordAbility.countSimple_trample_pos_iff _).mpr htr
    omega
  · simp only [hpos, ↓reduceIte]
    have htr : KeywordAbility.hasTrample (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr
        (fun h => hpos ((keywordCounterAbilities_hasTrample_iff o).mp h))
    exact countSimple_trample_eq_zero_of_not_hasTrample htr

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Layer 6 -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies `Keyword.trample` as
battlefield-only for off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`). -/
theorem keywordFunctionsInZone_trample (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.trample = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.19a: Any multiplicity of `Keyword.trample` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_trample_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.trample) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepTrample (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem hasTrample_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasTrample (a.push k) =
      (KeywordAbility.hasTrample a || (k == Keyword.trample)) := by
  rw [hasTrample_eq_any_list, hasTrample_eq_any_list, Array.toList_push,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepTrample_hasTrample (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasTrample
        (resolveProtStepTrample src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasTrample acc || (k == Keyword.trample)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasTrample
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasTrample a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasTrample_push]
        change (KeywordAbility.hasTrample a || false) = KeywordAbility.hasTrample a
        exact Bool.or_false _
  unfold resolveProtStepTrample
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.trample) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasTrample_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasTrample_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasTrample_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasTrample_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.trample) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasTrample_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasTrample_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasTrample_push]; exact Bool.or_false _
  | _ => exact hasTrample_push acc _

private theorem resolveProtectionKeywords_foldl_hasTrample (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasTrample
        (ks.foldl (resolveProtStepTrample src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasTrample acc || ks.any (· == Keyword.trample)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepTrample_hasTrample, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.trample`. -/
theorem resolveProtectionKeywords_hasTrample (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasTrample (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasTrample ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepTrample src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasTrample, hasTrample_eq_any_list ks]
  have hempty : KeywordAbility.hasTrample #[] = false := by
    simp [KeywordAbility.hasTrample, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepTrample_countSimple_trample (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
        (resolveProtStepTrample src cmdId? dropUnchosen acc k) .trample =
      KeywordAbility.countSimple acc .trample +
        if (k == Keyword.trample) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .trample =
        KeywordAbility.countSimple a .trample := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_trample_push]
        change KeywordAbility.countSimple a .trample +
          (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepTrample
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.trample) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_trample_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_trample_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_trample_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_trample_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.trample) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_trample_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_trample_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_trample_push]; exact Nat.add_zero _
  | _ => exact countSimple_trample_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_trample (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepTrample src cmdId? dropUnchosen) acc) .trample =
      KeywordAbility.countSimple acc .trample +
        ks.foldl (fun n k => if k == Keyword.trample then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepTrample_countSimple_trample]
    by_cases hk : (k == Keyword.trample) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countTrample_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.trample`. -/
theorem resolveProtectionKeywords_countSimple_trample (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .trample =
      KeywordAbility.countSimple ks .trample := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepTrample src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_trample]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.19a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded trample status. -/
theorem baseKeywordsWithCounters_lki_hasTrample (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasTrample (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasTrample o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasTrample o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.19a: A face-down masked non-LKI object has no printed trample in
`baseKeywordsWithCounters`; it has trample there iff it has a trample counter. -/
theorem baseKeywordsWithCounters_faceDown_hasTrample_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasTrample (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .trample := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasTrample_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.19a: A face-up non-LKI object has trample in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has trample or it has a
trample counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasTrample_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasTrample (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasTrample (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .trample := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasTrample_iff, resolveProtectionKeywords_hasTrample,
    keywordCounterAbilities_hasTrample_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasTrample_applyTextChanges]

/-- CR 113.7a / 702.19a: On an LKI snapshot, `Game.hasTrample` evaluates directly to
`KeywordAbility.hasTrample o.printed.keywords`. -/
theorem hasTrample_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasTrample o = KeywordAbility.hasTrample o.printed.keywords := by
  unfold hasTrample hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasTrample o o.printed.keywords false

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes trample. -/
theorem applyLayer6Removal_all_hasTrample (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasTrample (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasTrample, KeywordAbility.hasSimple]

/-- CR 613.1f: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
trample unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_trample (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasTrample
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasTrample st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasTrample_iff_mem, KeywordAbility.hasTrample_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f: `"loses [keywords]"` removes trample when `Keyword.trample ∈ ks`. -/
theorem applyLayer6Removal_loseTrample_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.trample ∈ ks) :
    KeywordAbility.hasTrample
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro htr
  rw [KeywordAbility.hasTrample_iff_mem, Array.mem_filter] at htr
  rcases htr with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.trample (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f: `"loses [keywords]"` leaves trample untouched when
`Keyword.trample ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_trample (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.trample ∉ ks) :
    KeywordAbility.hasTrample
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasTrample st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasTrample_iff_mem, KeywordAbility.hasTrample_iff_mem,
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
        have hsk : sk = .trample := (simpleKeyword_beq_trample_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.19g: Layer-6 ability removals never increase the count of trample
instances. -/
theorem applyLayer6Removal_countSimple_trample_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .trample ≤
      KeywordAbility.countSimple st.kw .trample := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_trample_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_trample_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .trample ≤ _
    exact Nat.zero_le _

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains trample grants trample to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasTrample_of_addTrample (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasTrample e.addKw = true) :
    KeywordAbility.hasTrample
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasTrample_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasTrample_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasTrample_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.19g: Applying any Layer-6 entry preserves the single-instance trample
bound `countSimple ... .trample ≤ 1`. -/
theorem applyLayer6Entry_countSimple_trample_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .trample ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .trample ≤ 1 := by
  have hbase :
      KeywordAbility.countSimple
          (applyLayer6Removal trackKw isOnBf e.rem cur).kw .trample ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_trample_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_trample_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_trample_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_trample_le_one _ _ hbase

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasTrample`. -/
theorem evalLayer6Fast_hasTrample_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasTrample (g.evalLayer6Fast o).kw =
      KeywordAbility.hasTrample (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasTrample (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed trample. -/
theorem mkLayer6InitState_masked_hasTrample (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasTrample
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasTrample, KeywordAbility.hasSimple]

/-- CR 613.1a,c,f: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasTrample bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasTrample (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasTrample
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasTrample bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasTrample]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasTrample_applyTextChanges]

/-- CR 613.1f / 702.19g: `mkLayer6InitState` produces at most as many trample instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_trample_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .trample ≤
      KeywordAbility.countSimple bc.keywords .trample := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_trample]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_trample]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.19g: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of trample instances. -/
theorem finalizeLayer6State_countSimple_trample_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .trample ≤
      KeywordAbility.countSimple st.kw .trample := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_trample_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_trample_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_trample_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.19g: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .trample ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_trample_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .trample ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .trample ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_trample_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.19g: `runLayer6Entries` preserves `countSimple ... .trample ≤ 1` whenever
`initState` has at most one trample instance and `finalize` does not increase trample
count. -/
theorem runLayer6Entries_countSimple_trample_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .trample ≤
      KeywordAbility.countSimple s.kw .trample)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .trample ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .trample ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_trample_le_one mode trackKw isOnBf _
            initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_trample_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.19g: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
trample instance on any object whose base card (or LKI snapshot) has at most one printed
trample instance (`hle`), regardless of trample counters, Auras, Equipment, static
abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_trample_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .trample ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .trample ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_trample]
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
      apply runLayer6Entries_countSimple_trample_le_one
      · intro s
        exact finalizeLayer6State_countSimple_trample_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_trample_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.19g / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.trample`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed trample
instance (`hle`). -/
theorem evalLayer6Fast_trample_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .trample ≤ 1 :=
  evalLayer6Aux_countSimple_trample_le_one g false .full 2 o hle

/-- CR 702.19g / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.trample`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed trample
instance (`hle`). -/
theorem evalLayer6_trample_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .trample ≤ 1 :=
  evalLayer6Aux_countSimple_trample_le_one g true .full 2 o hle

/-- CR 702.19g / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.trample`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed trample
instance (`hle`). -/
theorem currentKeywords_trample_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .trample ≤ 1 :=
  evalLayer6Aux_countSimple_trample_le_one g false .keywords 2 o hle

/-- CR 702.19g / 613.1f: Exact trample-instance count in `Game.currentKeywords g o` (`1` if
`g.hasTrample o = true` and `0` if `g.hasTrample o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed trample instance (`hle`). -/
theorem currentKeywords_trample_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .trample ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .trample =
      if g.hasTrample o then 1 else 0 := by
  have hbound := currentKeywords_trample_count_le_one g o hle
  cases htr : g.hasTrample o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .trample :=
      (KeywordAbility.countSimple_trample_pos_iff _).mpr htr
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_trample_eq_zero_of_not_hasTrample htr

/-- CR 113.7a / 613.1f: `Game.snapshot g o` records the exact Layer-6 trample status of `o`
(`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasTrample_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasTrample = KeywordAbility.hasTrample (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on trample. -/
theorem snapshot_hasTrample_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasTrample = KeywordAbility.hasTrample (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasTrample_eq_evalLayer6 g o

/-! ### 5. CR 702.19a / CR 510.1a,d — Attacking-Only Scope (No Effect When Blocking) -/

/-- CR 702.19a / 510.1d: Blocking creatures (`forAttackers = false`) can never assign combat
damage to a defending player or planeswalker, regardless of `g.hasTrample source`. -/
theorem canAssignCombatDamageToDefendingPlayer_blocking_false (g : Game)
    (source : GameObject) :
    g.canAssignCombatDamageToDefendingPlayer source false = false := rfl

/-- CR 702.19a / 510.1d: For a blocking creature (`forAttackers = false`),
`Game.combatDamageToAssign` depends solely on `g.creaturesBlockedBy source` and
`g.combatDamageAmount source`, independently of `g.hasTrample source`. -/
theorem combatDamageToAssign_blocking_eq (g : Game) (source : GameObject) :
    g.combatDamageToAssign source false =
      if (g.creaturesBlockedBy source).isEmpty then 0 else g.combatDamageAmount source := by
  unfold combatDamageToAssign legalCombatDamageRecipients
    canAssignCombatDamageToDefendingPlayer
  simp

/-- CR 702.19a / 510.1d: A blocking creature (`forAttackers = false`) cannot assign positive
combat damage to a player or planeswalker (`0 < asgn.toPlayer`), even if `g.hasTrample src = true`. -/
theorem checkCombatAssignment_blocking_rejects_toPlayer_pos (g : Game)
    (asgn : CreatureCombatAssignment) (batch : Array CreatureCombatAssignment)
    (hpos : 0 < asgn.toPlayer) :
    g.checkCombatAssignment asgn false batch ≠ .ok () := by
  intro hok
  rw [checkCombatAssignment_ok_iff] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, hzero, _⟩
  omega

/-- CR 702.19a / 510.1a,d: Blocking combat damage validation (`forAttackers = false`) never
consults `Game.hasTrample`; an assignment is legal iff `src` is a blocking creature on the
battlefield, `asgn.toPlayer = 0`, recipients are non-negative duplicate-free entries in
`g.creaturesBlockedBy src`, and `creatureDamageTotal asgn` matches `0` (when no blocked
attackers remain) or `g.combatDamageAmount src`. -/
theorem checkCombatAssignment_blocking_iff (g : Game)
    (asgn : CreatureCombatAssignment) (batch : Array CreatureCombatAssignment) :
    g.checkCombatAssignment asgn false batch = .ok () ↔
      ∃ src,
        g.findObject? asgn.source = some src ∧
        src.isOnBattlefield = true ∧
        (∀ entry ∈ asgn.toCreatures, 0 ≤ entry.2) ∧
        (asgn.toCreatures.toList.map Prod.fst).Nodup ∧
        (∀ entry ∈ asgn.toCreatures, ∃ r ∈ g.creaturesBlockedBy src, r.id = entry.1) ∧
        src.status.blocking.isEmpty = false ∧
        asgn.toPlayer = 0 ∧
        (if (g.creaturesBlockedBy src).isEmpty then creatureDamageTotal asgn = 0
         else creatureDamageTotal asgn = g.combatDamageAmount src) := by
  rw [checkCombatAssignment_ok_iff]
  unfold CombatAssignmentValid
  simp only [Bool.false_eq_true, ↓reduceIte, legalCombatDamageRecipients]
  constructor
  · rintro ⟨src, hfind, hbf, _, hnn, hnd, hrec, hblk, htp, htot⟩
    exact ⟨src, hfind, hbf, hnn, hnd, hrec, hblk, htp, htot⟩
  · rintro ⟨src, hfind, hbf, hnn, hnd, hrec, hblk, htp, htot⟩
    exact ⟨src, hfind, hbf, by omega, hnn, hnd, hrec, hblk, htp, htot⟩

/-- CR 702.19a / 510.1d: `Game.defaultCombatAssignment` for a blocking creature
(`forAttackers = false`) assigns `toPlayer := 0` and sends all combat damage to the first
blocked attacker (or none if empty), independently of `g.hasTrample source`. -/
theorem defaultCombatAssignment_blocking_eq (g : Game) (source : GameObject)
    (already : Array CreatureCombatAssignment) :
    g.defaultCombatAssignment source false already =
      if h : 0 < (g.creaturesBlockedBy source).size then
        { source := source.id
          toCreatures := #[(((g.creaturesBlockedBy source)[0]'h).id, g.combatDamageAmount source)] }
      else
        { source := source.id } := by
  unfold defaultCombatAssignment
  simp

/-- CR 702.19a / 510.1d: `Game.needsCombatDamageChoice` for blocking creatures
(`forAttackers = false`) depends only on `creaturesAssigningCombatDamage g false`,
`combatDamageAmount`, and having at least two blocked attackers, independently of
`Game.hasTrample`. -/
theorem needsCombatDamageChoice_blocking_eq (g : Game) :
    g.needsCombatDamageChoice false =
      (g.creaturesAssigningCombatDamage false).any (fun o =>
        decide (g.combatDamageAmount o > 0) &&
          decide ((g.creaturesBlockedBy o).size ≥ 2)) := by
  unfold needsCombatDamageChoice legalCombatDamageRecipients
  simp

/-! ### 6. CR 702.19b,d,f / CR 506.4c / CR 510.1a,c,e / CR 702.2c / CR 800.4e — Attacking Assignment -/

/-- CR 702.19b,d: An attacking creature with trample and a live attack destination can assign
combat damage to the player or planeswalker it is attacking, even while blocked. -/
theorem canAssignCombatDamageToDefendingPlayer_of_trample (g : Game) (source : GameObject)
    (hlive : g.hasLiveAttackDestination source = true)
    (htr : g.hasTrample source = true) :
    g.canAssignCombatDamageToDefendingPlayer source true = true := by
  unfold canAssignCombatDamageToDefendingPlayer
  simp [hlive, htr]

/-- CR 510.1c / 702.19b,d: A blocked attacking creature without trample and without a CR 609.4
`"assign combat damage as though it weren't blocked"` override cannot assign combat damage to
the defending player or planeswalker. -/
theorem canAssignCombatDamageToDefendingPlayer_blocked_false_without_trample (g : Game)
    (source : GameObject)
    (hblk : source.status.blocked = true)
    (htr : g.hasTrample source = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked source = false) :
    g.canAssignCombatDamageToDefendingPlayer source true = false := by
  unfold canAssignCombatDamageToDefendingPlayer
  simp [hblk, htr, hbyp]

/-- CR 506.4c / 702.19f / 800.4e: Without a live attack destination (`hasLiveAttackDestination = false`),
an attacking creature cannot assign combat damage to a defending player or planeswalker, even
with trample. -/
theorem canAssignCombatDamageToDefendingPlayer_false_of_no_live_dest (g : Game)
    (source : GameObject)
    (hlive : g.hasLiveAttackDestination source = false) :
    g.canAssignCombatDamageToDefendingPlayer source true = false := by
  unfold canAssignCombatDamageToDefendingPlayer
  simp [hlive]

/-- CR 702.19d: An attacking creature with trample and a live attack destination assigns its
full `combatDamageAmount` in `Game.combatDamageToAssign` (even when blocked with no remaining
blockers). -/
theorem combatDamageToAssign_trample_blocked_no_blockers (g : Game) (source : GameObject)
    (hlive : g.hasLiveAttackDestination source = true)
    (htr : g.hasTrample source = true) :
    g.combatDamageToAssign source true = g.combatDamageAmount source := by
  unfold combatDamageToAssign
  rw [canAssignCombatDamageToDefendingPlayer_of_trample g source hlive htr]
  simp

/-- CR 510.1c: A blocked attacking creature without trample (and without
`creatureMayAssignDamageAsUnblocked`) that has no remaining blockers assigns `0` combat damage. -/
theorem combatDamageToAssign_blocked_no_blockers_without_trample (g : Game) (source : GameObject)
    (hblk : source.status.blocked = true)
    (hemp : (g.blockersOf source.id).isEmpty = true)
    (htr : g.hasTrample source = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked source = false) :
    g.combatDamageToAssign source true = 0 := by
  unfold combatDamageToAssign legalCombatDamageRecipients
  rw [canAssignCombatDamageToDefendingPlayer_blocked_false_without_trample g source hblk htr hbyp]
  simp [hemp]

/-- CR 506.4c / 702.19f / 800.4e: When an attacking creature has no remaining blockers and no
live attack destination, it assigns `0` combat damage even if it has trample. -/
theorem combatDamageToAssign_no_blockers_no_live_dest (g : Game) (source : GameObject)
    (hemp : (g.blockersOf source.id).isEmpty = true)
    (hlive : g.hasLiveAttackDestination source = false) :
    g.combatDamageToAssign source true = 0 := by
  unfold combatDamageToAssign legalCombatDamageRecipients
  rw [canAssignCombatDamageToDefendingPlayer_false_of_no_live_dest g source hlive]
  simp [hemp]

/-- CR 506.4c / 702.19f: When an attacking creature targets a planeswalker that has been removed
from combat (`removedFromCombatThisCombat pwId = true`), `hasLiveAttackDestination` is `false`. -/
theorem hasLiveAttackDestination_false_of_removed_planeswalker (g : Game) (source : GameObject)
    (pwId : ObjectId)
    (htgt : source.status.attackingTarget = some (.planeswalker pwId))
    (hrem : g.removedFromCombatThisCombat pwId = true) :
    g.hasLiveAttackDestination source = false := by
  unfold hasLiveAttackDestination
  simp [htgt, hrem]

/-- CR 506.4c / 702.19f: When an attacking creature targets a planeswalker that is no longer
on the battlefield (or absent from `g`), `hasLiveAttackDestination` is `false`. -/
theorem hasLiveAttackDestination_false_of_missing_planeswalker (g : Game) (source : GameObject)
    (pwId : ObjectId)
    (htgt : source.status.attackingTarget = some (.planeswalker pwId))
    (hnotBf : ∀ pw, g.findObject? pwId = some pw → pw.isOnBattlefield = false) :
    g.hasLiveAttackDestination source = false := by
  unfold hasLiveAttackDestination
  simp only [htgt]
  cases hf : g.findObject? pwId with
  | none => simp
  | some pw => simp [hnotBf pw hf]

/-- CR 800.4e: When an attacking creature targets a player who is no longer a living opponent of
the attacker's controller, `hasLiveAttackDestination` is `false`. -/
theorem hasLiveAttackDestination_false_of_departed_player (g : Game) (source : GameObject)
    (p : PlayerId)
    (htgt : source.status.attackingTarget = some (.player p))
    (hnotOpp : g.isLivingOpponentOf ((g.controllerOf source).getD g.activePlayer) p = false) :
    g.hasLiveAttackDestination source = false := by
  unfold hasLiveAttackDestination
  simp [htgt, hnotOpp]

/-- CR 702.19b / 510.1e: `damageAssignedTo batch id` is at least the damage assigned to `id` by
any single assignment `a ∈ batch`, provided all assignments in `batch` are non-negative. -/
theorem damageAssignedTo_ge_of_mem_batch_nonneg
    (batch : Array CreatureCombatAssignment) (id : ObjectId)
    (hnn : ∀ a ∈ batch, ∀ p ∈ a.toCreatures, 0 ≤ p.2)
    {a : CreatureCombatAssignment} (ha : a ∈ batch) :
    a.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0 ≤
      damageAssignedTo batch id := by
  unfold damageAssignedTo
  let f : CreatureCombatAssignment → Int := fun x =>
    x.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0
  have hf_nn : ∀ x ∈ batch.toList, 0 ≤ f x := by
    intro x hx
    have hx' : x ∈ batch := Array.mem_toList_iff.mp hx
    dsimp only [f]
    rw [← Array.foldl_toList]
    have hstep : ∀ (ps : List (ObjectId × Int)) (init : Int),
        0 ≤ init → (∀ p ∈ ps, 0 ≤ p.2) →
        0 ≤ ps.foldl (fun n (tid, amt) => if tid == id then n + amt else n) init := by
      intro ps
      induction ps with
      | nil => intro init hi _; exact hi
      | cons p rest ih =>
        intro init hi hp
        rcases p with ⟨tid, amt⟩
        simp only [List.foldl_cons]
        apply ih
        · split
          · have := hp (tid, amt) List.mem_cons_self; dsimp only at this; omega
          · exact hi
        · intro q hq; exact hp q (List.mem_cons_of_mem _ hq)
    exact hstep x.toCreatures.toList 0 (Int.le_refl 0)
      (fun p hp => hnn x hx' p (Array.mem_toList_iff.mp hp))
  change f a ≤ batch.foldl (fun acc x => acc + f x) 0
  rw [← Array.foldl_toList]
  exact list_foldl_int_ge_of_mem_tr batch.toList f hf_nn (Array.mem_toList_iff.mpr ha)

/-- CR 702.19b / 510.1e: For any two disjoint slices `b₁` and `b₂`, `damageAssignedTo` adds
their assigned combat damage to `id` (reflecting simultaneous lethal damage across multiple
attacking creatures in the same combat damage step). -/
theorem damageAssignedTo_append_trample (b₁ b₂ : Array CreatureCombatAssignment)
    (id : ObjectId) :
    damageAssignedTo (b₁ ++ b₂) id =
      damageAssignedTo b₁ id + damageAssignedTo b₂ id := by
  unfold damageAssignedTo
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact list_foldl_int_shift_tr b₂.toList
    (fun a => a.toCreatures.foldl (fun n p => if p.1 == id then n + p.2 else n) 0) _

/-- CR 702.19b / 510.1e: Once marked damage on `o` plus combat damage assigned to `o` across
`already` (from this creature and/or other creatures assigning in the same step) is at least
`g.toughness o`, `Game.lethalRemaining o already fromDeathtouch = 0`. -/
theorem lethalRemaining_zero_of_marked_plus_assigned (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) (fromDeathtouch : Bool := false)
    (hcov : g.toughness o ≤ o.status.damage + damageAssignedTo already o.id) :
    g.lethalRemaining o already fromDeathtouch = 0 := by
  unfold lethalRemaining
  have hmax : max (g.toughness o - o.status.damage - damageAssignedTo already o.id) 0 = 0 := by
    omega
  simp [hmax]

/-- CR 702.19b / 510.1e: Shared lethal across two disjoint assignment slices `b₁` and `b₂` in
the same combat damage step (`b₁ ++ b₂`) — once marked damage plus combined assigned damage
across `b₁` and `b₂` is at least `g.toughness o`, `Game.lethalRemaining o (b₁ ++ b₂)` is `0`. -/
theorem lethalRemaining_zero_of_shared_batch (g : Game) (o : GameObject)
    (b₁ b₂ : Array CreatureCombatAssignment) (fromDeathtouch : Bool := false)
    (hcov : g.toughness o ≤ o.status.damage + damageAssignedTo b₁ o.id + damageAssignedTo b₂ o.id) :
    g.lethalRemaining o (b₁ ++ b₂) fromDeathtouch = 0 := by
  apply lethalRemaining_zero_of_marked_plus_assigned
  rw [damageAssignedTo_append_trample]
  omega

/-- CR 702.19b / 510.1e / 702.2c: Exact characterization of `g.lethalRemaining o batch false ≤ 0`:
a blocker `o` has lethal damage assigned in `batch` iff its marked damage plus total assigned
damage in `batch` is at least `g.toughness o`, OR some assignment in `batch` from a live
deathtouch source assigns positive combat damage to `o`. -/
theorem lethalRemaining_le_zero_iff (g : Game) (o : GameObject)
    (batch : Array CreatureCombatAssignment) :
    g.lethalRemaining o batch false ≤ 0 ↔
      g.toughness o ≤ o.status.damage + damageAssignedTo batch o.id ∨
        ∃ a ∈ batch,
          (∃ p ∈ a.toCreatures, p.1 = o.id ∧ 0 < p.2) ∧
          ∃ src, g.findObject? a.source = some src ∧ g.hasDeathtouch src = true := by
  unfold lethalRemaining
  dsimp only
  let rem : Int := max (g.toughness o - o.status.damage - damageAssignedTo batch o.id) 0
  let adt : Bool := batch.any (fun a =>
    a.toCreatures.any (fun (tid, amt) => tid == o.id && decide (amt > 0)) &&
      match g.findObject? a.source with
      | some src => g.hasDeathtouch src
      | none => false)
  have hrem_zero : (rem == 0) = true ↔
      g.toughness o ≤ o.status.damage + damageAssignedTo batch o.id := by
    rw [beq_iff_eq]
    dsimp only [rem]
    omega
  have hadt_true : adt = true ↔
      ∃ a ∈ batch,
        (∃ p ∈ a.toCreatures, p.1 = o.id ∧ 0 < p.2) ∧
        ∃ src, g.findObject? a.source = some src ∧ g.hasDeathtouch src = true := by
    dsimp only [adt]
    rw [Array.any_eq_true]
    constructor
    · rintro ⟨i, hi, hpred⟩
      simp only [Bool.and_eq_true] at hpred
      rcases hpred with ⟨hcr, hsrc⟩
      rw [Array.any_eq_true] at hcr
      rcases hcr with ⟨j, hj, hp⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hpid : (batch[i].toCreatures[j]).1 = o.id := (objectId_beq_iff_trample _ _).mp hp.1
      cases hf : g.findObject? batch[i].source with
      | none => rw [hf] at hsrc; cases hsrc
      | some src =>
        rw [hf] at hsrc
        exact ⟨batch[i], Array.getElem_mem hi,
          ⟨batch[i].toCreatures[j], Array.getElem_mem hj, hpid, hp.2⟩,
          ⟨src, hf, hsrc⟩⟩
    · rintro ⟨a, ha, ⟨p, hp, hpid, hpPos⟩, ⟨src, hfind, hdt⟩⟩
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ha
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hp
      refine ⟨i, hi, ?_⟩
      simp only [Bool.and_eq_true, hfind, hdt, and_true]
      refine Array.any_eq_true.mpr ⟨j, hj, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(objectId_beq_iff_trample _ _).mpr hpid, hpPos⟩
  change (if ((rem == 0) || adt) = true then (0 : Int) else rem) ≤ 0 ↔ _
  by_cases hcond : ((rem == 0) || adt) = true
  · simp only [hcond, ↓reduceIte, Int.le_refl, true_iff]
    rcases Bool.or_eq_true_iff.mp hcond with hr | ha
    · exact Or.inl (hrem_zero.mp hr)
    · exact Or.inr (hadt_true.mp ha)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hnot : (rem == 0) = false ∧ adt = false := by
      have hfalse := Bool.eq_false_iff.mpr hcond
      exact Bool.or_eq_false_iff.mp hfalse
    have hremPos : 0 < rem := by
      have hne : rem ≠ 0 := by intro h; exact Bool.noConfusion (hnot.1.symm.trans (beq_iff_eq.mpr h))
      have hnn : 0 ≤ rem := Int.le_max_right _ 0
      omega
    constructor
    · intro hle; omega
    · rintro (hcov | hex)
      · exact Bool.noConfusion (hnot.1.symm.trans (hrem_zero.mpr hcov))
      · exact Bool.noConfusion (hnot.2.symm.trans (hadt_true.mpr hex))

/-- CR 702.19b / 510.1e: If a blocker `o` has strictly less than lethal marked+assigned damage
and no live deathtouch source in `batch` assigns positive damage to `o`, then
`0 < g.lethalRemaining o batch false`. -/
theorem lethalRemaining_pos_of_insufficient_non_deathtouch (g : Game) (o : GameObject)
    (batch : Array CreatureCombatAssignment)
    (hshort : o.status.damage + damageAssignedTo batch o.id < g.toughness o)
    (hnoDt : ∀ a ∈ batch, ∀ p ∈ a.toCreatures, p.1 = o.id → 0 < p.2 →
      ∀ src, g.findObject? a.source = some src → g.hasDeathtouch src = false) :
    0 < g.lethalRemaining o batch false := by
  by_cases hpos : 0 < g.lethalRemaining o batch false
  · exact hpos
  · exfalso
    have hle : g.lethalRemaining o batch false ≤ 0 := by omega
    rcases (lethalRemaining_le_zero_iff g o batch).mp hle with hcov | ⟨a, ha, ⟨p, hp, hpid, hpPos⟩, src, hf, hdt⟩
    · omega
    · have := hnoDt a ha p hp hpid hpPos src hf
      rw [this] at hdt
      cases hdt

/-- CR 702.19b / 506.4c / 510.1a,c,e / 800.4e (Necessity): When an attacking creature
has remaining blockers and no CR 609.4 `creatureMayAssignDamageAsUnblocked` override, any
accepted assignment with `0 < asgn.toPlayer` requires:
1. `g.hasTrample src = true`,
2. `g.hasLiveAttackDestination src = true`,
3. `creatureDamageTotal asgn + asgn.toPlayer = g.combatDamageAmount src`, and
4. every blocker `b ∈ g.blockersOf src.id` has `g.lethalRemaining b batch ≤ 0`. -/
theorem checkCombatAssignment_blocked_toPlayer_pos_requires_trample_and_lethal
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hpos : 0 < asgn.toPlayer)
    (hok : g.checkCombatAssignment asgn true batch = .ok ()) :
    g.hasTrample src = true ∧
    g.hasLiveAttackDestination src = true ∧
    creatureDamageTotal asgn + asgn.toPlayer = g.combatDamageAmount src ∧
    ∀ b ∈ g.blockersOf src.id, g.lethalRemaining b batch ≤ 0 := by
  rw [checkCombatAssignment_ok_iff] at hok
  rcases hok with ⟨src', hfind', _, _, _, _, _, hrest⟩
  rw [hfind] at hfind'
  cases Option.some.inj hfind'
  simp only [↓reduceIte, legalCombatDamageRecipients, hne, Bool.false_eq_true, hbyp] at hrest
  rcases hrest with ⟨_, htot, hplayer⟩
  have hlive : g.hasLiveAttackDestination src = true := by
    cases hl : g.hasLiveAttackDestination src with
    | true => rfl
    | false =>
      simp only [hl, Bool.not_false, ↓reduceIte] at htot
      omega
  simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htot
  rcases hplayer hpos with ⟨hfalse, _, _⟩ | ⟨htr, hlethal⟩
  · cases hfalse
  · exact ⟨htr, hlive, htot, hlethal⟩

/-- CR 702.19b / 510.1c: Without trample (and without `creatureMayAssignDamageAsUnblocked`),
an attacking creature with remaining blockers cannot assign positive combat damage to the
defending player or planeswalker (`checkCombatAssignment ≠ .ok ()`). -/
theorem checkCombatAssignment_blocked_toPlayer_pos_rejected_without_trample
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (htr : g.hasTrample src = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hpos : 0 < asgn.toPlayer) :
    g.checkCombatAssignment asgn true batch ≠ .ok () := by
  intro hok
  have hreq := checkCombatAssignment_blocked_toPlayer_pos_requires_trample_and_lethal
    g src asgn batch hfind hne hbyp hpos hok
  rw [htr] at hreq
  cases hreq.1

/-- CR 702.19b: Even when an attacking creature has trample (and no
`creatureMayAssignDamageAsUnblocked` override), assigning positive combat damage to the
defending player or planeswalker is rejected whenever any blocking creature still has positive
`lethalRemaining` in `batch`. -/
theorem checkCombatAssignment_trample_toPlayer_pos_rejected_of_nonlethal_blocker
    (g : Game) (src b : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hb : b ∈ g.blockersOf src.id)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hpos : 0 < asgn.toPlayer)
    (hnonlethal : 0 < g.lethalRemaining b batch) :
    g.checkCombatAssignment asgn true batch ≠ .ok () := by
  intro hok
  have hne : (g.blockersOf src.id).isEmpty = false := by
    obtain ⟨i, hi, _⟩ := Array.mem_iff_getElem.mp hb
    unfold Array.isEmpty
    simp only [decide_eq_false_iff_not]
    omega
  have hreq := checkCombatAssignment_blocked_toPlayer_pos_requires_trample_and_lethal
    g src asgn batch hfind hne hbyp hpos hok
  have hle := hreq.2.2.2 b hb
  omega

/-- CR 702.19b / 510.1a,c,e (Sufficiency): For a live attacking creature with trample and a
live attack destination, any non-negative duplicate-free assignment to its blockers whose total
(`creatureDamageTotal asgn + asgn.toPlayer`) equals `g.combatDamageAmount src` and that leaves
every blocker with `g.lethalRemaining b batch ≤ 0` is accepted by `Game.checkCombatAssignment`
(covering arbitrary splits of excess damage among blockers and the attacked player/planeswalker,
as well as lethal contributions from marked damage, other creatures in `batch`, or deathtouch). -/
theorem checkCombatAssignment_trample_excess_ok
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (htoPlayerNn : 0 ≤ asgn.toPlayer)
    (htoCrNn : ∀ entry ∈ asgn.toCreatures, 0 ≤ entry.2)
    (hnodup : (asgn.toCreatures.toList.map Prod.fst).Nodup)
    (hrec : ∀ entry ∈ asgn.toCreatures, ∃ r ∈ g.blockersOf src.id, r.id = entry.1)
    (htot : creatureDamageTotal asgn + asgn.toPlayer = g.combatDamageAmount src)
    (hlethal : ∀ b ∈ g.blockersOf src.id, g.lethalRemaining b batch ≤ 0) :
    g.checkCombatAssignment asgn true batch = .ok () := by
  rw [checkCombatAssignment_ok_iff]
  refine ⟨src, hfind, hbf, htoPlayerNn, htoCrNn, hnodup, ?_, ?_⟩
  · simpa only [legalCombatDamageRecipients, ↓reduceIte] using hrec
  · simp only [↓reduceIte, legalCombatDamageRecipients, hne, Bool.false_eq_true, hlive,
      Bool.not_true, hatk, true_and]
    exact ⟨htot, fun _ => Or.inr ⟨htr, hlethal⟩⟩

/-- CR 702.19b / 510.1a,c (Optionality): An attacking creature with remaining blockers (whether
or not it has trample) need not assign any damage to the defending player or planeswalker
(`asgn.toPlayer = 0`) — it may legally assign all of its combat damage to its blocking creatures
without requiring lethal damage to every blocker (or while assigning excess damage to blockers
instead of trampling over). -/
theorem checkCombatAssignment_trample_zero_toPlayer_ok
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (htoPlayerZero : asgn.toPlayer = 0)
    (htoCrNn : ∀ entry ∈ asgn.toCreatures, 0 ≤ entry.2)
    (hnodup : (asgn.toCreatures.toList.map Prod.fst).Nodup)
    (hrec : ∀ entry ∈ asgn.toCreatures, ∃ r ∈ g.blockersOf src.id, r.id = entry.1)
    (htot : creatureDamageTotal asgn = g.combatDamageAmount src) :
    g.checkCombatAssignment asgn true batch = .ok () := by
  rw [checkCombatAssignment_ok_iff]
  refine ⟨src, hfind, hbf, by omega, htoCrNn, hnodup, ?_, ?_⟩
  · simpa only [legalCombatDamageRecipients, ↓reduceIte] using hrec
  · simp only [↓reduceIte, legalCombatDamageRecipients, hne, Bool.false_eq_true, hatk, true_and]
    refine ⟨?_, fun hpos => by omega⟩
    cases hl : g.hasLiveAttackDestination src with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨htoPlayerZero, htot⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega

/-- CR 702.19f / 506.4c / 800.4e: When an attacking creature has no live attack destination
(`g.hasLiveAttackDestination src = false` — for example, an attacked planeswalker was removed
from combat or the defending player left the game), assigning positive combat damage to
`asgn.toPlayer` is rejected even when `g.hasTrample src = true` (both with remaining blockers
and with zero remaining blockers). -/
theorem checkCombatAssignment_no_live_dest_rejects_toPlayer_pos
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hlive : g.hasLiveAttackDestination src = false)
    (hpos : 0 < asgn.toPlayer) :
    g.checkCombatAssignment asgn true batch ≠ .ok () := by
  intro hok
  rw [checkCombatAssignment_ok_iff] at hok
  rcases hok with ⟨src', hfind', _, _, _, _, _, hrest⟩
  rw [hfind] at hfind'
  cases Option.some.inj hfind'
  simp only [↓reduceIte, legalCombatDamageRecipients, hlive, Bool.not_false] at hrest
  rcases hrest with ⟨_, hbranch⟩
  cases hemp : (g.blockersOf src.id).isEmpty with
  | true =>
    simp only [hemp, ↓reduceIte] at hbranch
    rcases hbranch with ⟨_, htp⟩
    split at htp <;> omega
  | false =>
    simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hbranch
    omega

/-- CR 702.19d / 510.1a,c: If an attacking creature with trample has no remaining blockers and a
live attack destination (including when `src.status.blocked = true`), assigning all of
`g.combatDamageAmount src` to `toPlayer` (with empty `toCreatures`) is accepted by
`Game.checkCombatAssignment`. -/
theorem checkCombatAssignment_trample_blocked_no_blockers_ok
    (g : Game) (src : GameObject) (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hemp : (g.blockersOf src.id).isEmpty = true) :
    g.checkCombatAssignment
      { source := src.id, toCreatures := #[], toPlayer := g.combatDamageAmount src }
      true batch = .ok () := by
  rw [checkCombatAssignment_ok_iff]
  refine ⟨src, hfind, hbf, combatDamageAmount_nonneg g src,
    fun _ h => absurd h (Array.not_mem_empty _),
    List.nodup_nil,
    fun _ h => absurd h (Array.not_mem_empty _), ?_⟩
  simp only [↓reduceIte, legalCombatDamageRecipients, hemp, hatk, htr, hlive,
    Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, true_and]
  exact ⟨rfl, Or.inl trivial⟩

/-- CR 702.19d / 510.1a,c: For an attacking creature with trample, no remaining blockers, a live
attack destination, and no `creatureMayAssignDamageAsUnblocked` override (including when
`src.status.blocked = true`), every accepted assignment assigns empty `toCreatures` and
`asgn.toPlayer = g.combatDamageAmount src` (its entire combat damage must be assigned to the
attacked player or planeswalker). -/
theorem checkCombatAssignment_trample_blocked_no_blockers_toPlayer_eq
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hemp : (g.blockersOf src.id).isEmpty = true)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hok : g.checkCombatAssignment asgn true batch = .ok ()) :
    asgn.toCreatures.size = 0 ∧ asgn.toPlayer = g.combatDamageAmount src := by
  rw [checkCombatAssignment_ok_iff] at hok
  rcases hok with ⟨src', hfind', _, _, _, _, _, hrest⟩
  rw [hfind] at hfind'
  cases Option.some.inj hfind'
  simp only [↓reduceIte, legalCombatDamageRecipients, hemp, htr, hlive, hbyp,
    Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true] at hrest
  rcases hrest with ⟨_, hsz, htp | ⟨_, hfalse, _⟩⟩
  · exact ⟨hsz, htp⟩
  · cases hfalse

/-- CR 510.1c (Contrast with CR 702.19d): For a blocked attacking creature without trample
(and without `creatureMayAssignDamageAsUnblocked`) that has no remaining blockers, every
accepted assignment assigns `0` to `toPlayer` (and any nonzero `toPlayer` is rejected). -/
theorem checkCombatAssignment_blocked_no_blockers_without_trample_toPlayer_zero
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hblk : src.status.blocked = true)
    (htr : g.hasTrample src = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hemp : (g.blockersOf src.id).isEmpty = true)
    (hok : g.checkCombatAssignment asgn true batch = .ok ()) :
    asgn.toCreatures.size = 0 ∧ asgn.toPlayer = 0 := by
  rw [checkCombatAssignment_ok_iff] at hok
  rcases hok with ⟨src', hfind', _, _, _, _, _, hrest⟩
  rw [hfind] at hfind'
  cases Option.some.inj hfind'
  simp only [↓reduceIte, legalCombatDamageRecipients, hemp, hblk, htr, hbyp,
    Bool.not_false, Bool.and_true] at hrest
  exact hrest.2

/-- CR 702.19f / 506.4c / 800.4e: When an attacking creature has no remaining blockers and no
live attack destination, assigning `{ source := src.id, toCreatures := #[], toPlayer := 0 }` is
accepted even with trample. -/
theorem checkCombatAssignment_no_blockers_no_live_dest_zero_ok
    (g : Game) (src : GameObject) (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (hlive : g.hasLiveAttackDestination src = false)
    (hemp : (g.blockersOf src.id).isEmpty = true) :
    g.checkCombatAssignment { source := src.id, toCreatures := #[], toPlayer := 0 }
      true batch = .ok () := by
  rw [checkCombatAssignment_ok_iff]
  refine ⟨src, hfind, hbf, Int.le_refl 0,
    fun _ h => absurd h (Array.not_mem_empty _),
    List.nodup_nil,
    fun _ h => absurd h (Array.not_mem_empty _), ?_⟩
  simp only [↓reduceIte, legalCombatDamageRecipients, hemp, hatk, hlive, Bool.not_false, true_and]
  exact ⟨rfl, by split <;> trivial⟩

/-- CR 510.1e: If `Game.checkCombatAssignmentBatch g forAttackers batch = .ok ()`, then every
individual assignment `a ∈ batch` passes `Game.checkCombatAssignment g a forAttackers batch`. -/
theorem checkCombatAssignmentBatch_ok_implies_mem_ok (g : Game) (forAttackers : Bool)
    (batch : Array CreatureCombatAssignment)
    (hok : g.checkCombatAssignmentBatch forAttackers batch = .ok ()) :
    ∀ a ∈ batch, g.checkCombatAssignment a forAttackers batch = .ok () := by
  unfold checkCombatAssignmentBatch at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · cases hok
  · rename_i v hloop
    cases v
    rw [← Array.forIn_toList] at hloop
    intro a ha
    have ha' : a ∈ batch.toList := Array.mem_toList_iff.mpr ha
    revert hloop
    revert ha'
    generalize batch.toList = xs
    induction xs with
    | nil => intro ha' _; cases ha'
    | cons x rest ih =>
      intro ha' hloop
      simp only [List.forIn_cons, bind, Except.bind] at hloop
      cases hx : g.checkCombatAssignment x forAttackers batch with
      | error e => rw [hx] at hloop; cases hloop
      | ok u =>
        cases u
        rw [hx] at hloop
        rcases List.mem_cons.mp ha' with rfl | hrest
        · exact hx
        · exact ih hrest hloop

/-- CR 510.1e / 702.19b: Lifting the necessity theorem to a full combat-damage assignment batch:
within any accepted attacking batch, any blocked creature with remaining blockers and no
`creatureMayAssignDamageAsUnblocked` override that assigns `0 < asgn.toPlayer` must have
trample, a live attack destination, and lethal damage assigned to every blocking creature. -/
theorem checkCombatAssignmentBatch_trample_toPlayer_pos_requires_trample_and_lethal
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hmem : asgn ∈ batch)
    (hfind : g.findObject? asgn.source = some src)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hpos : 0 < asgn.toPlayer)
    (hok : g.checkCombatAssignmentBatch true batch = .ok ()) :
    g.hasTrample src = true ∧
    g.hasLiveAttackDestination src = true ∧
    creatureDamageTotal asgn + asgn.toPlayer = g.combatDamageAmount src ∧
    ∀ b ∈ g.blockersOf src.id, g.lethalRemaining b batch ≤ 0 :=
  checkCombatAssignment_blocked_toPlayer_pos_requires_trample_and_lethal g src asgn batch
    hfind hne hbyp hpos (checkCombatAssignmentBatch_ok_implies_mem_ok g true batch hok asgn hmem)

/-! ### 7. CR 702.19b,d,f / CR 510.1a,c — Default Trample Combat Damage Assignment -/

private theorem creatureDamageTotal_push_tr (tc : Array (ObjectId × Int)) (p : ObjectId × Int) :
    (tc.push p).foldl (fun acc x => acc + x.2) 0 =
      tc.foldl (fun acc x => acc + x.2) 0 + p.2 := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- CR 702.19b: One step of `trampleAssignStep` leaves non-negative remaining damage
and conserves total assigned-plus-remaining damage (`remaining' + total' = remaining + total`). -/
theorem trampleAssignStep_conservation (g : Game) (srcId : ObjectId) (hasDt : Bool)
    (remaining : Int) (tc : Array (ObjectId × Int))
    (already : Array CreatureCombatAssignment) (b : GameObject) :
    let res := trampleAssignStep g srcId hasDt (remaining, tc, already) b
    0 ≤ res.1 ∧
    res.1 + res.2.1.foldl (fun acc x => acc + x.2) 0 =
      remaining + tc.foldl (fun acc x => acc + x.2) 0 := by
  dsimp only [trampleAssignStep]
  rw [creatureDamageTotal_push_tr]
  constructor
  · omega
  · omega

/-- CR 702.19b: For a single blocker `b`, a trample attacker with a live attack destination
produces the exact closed-form default assignment:
`toCreatures = #[(b.id, min dmg need)]` and `toPlayer = dmg - min dmg need`, where
`need = g.lethalRemaining b already (g.hasDeathtouch src)`. -/
theorem defaultCombatAssignment_trample_single_blocker (g : Game)
    (src b : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : g.blockersOf src.id = #[b])
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true) :
    let dmg := g.combatDamageAmount src
    let need := g.lethalRemaining b already (g.hasDeathtouch src)
    let amt := min dmg need
    g.defaultCombatAssignment src true already =
      { source := src.id
        toCreatures := #[(b.id, amt)]
        toPlayer := dmg - amt } := by
  unfold defaultCombatAssignment
  simp only [↓reduceIte, hblk, htr, hlive]
  have hpos1 : 0 < (#[b] : Array GameObject).size := by simp
  simp only [hpos1, ↓reduceDIte]
  have hfold :
      #[b].foldl (trampleAssignStep g src.id (g.hasDeathtouch src))
          (g.combatDamageAmount src, #[], already) =
        (g.combatDamageAmount src - min (g.combatDamageAmount src)
            (g.lethalRemaining b already (g.hasDeathtouch src)),
          #[(b.id, min (g.combatDamageAmount src)
            (g.lethalRemaining b already (g.hasDeathtouch src)))],
          already.push {
            source := src.id
            toCreatures := #[(b.id, min (g.combatDamageAmount src)
              (g.lethalRemaining b already (g.hasDeathtouch src)))] }) := by
    rw [← Array.foldl_toList]
    rfl
  simp only [hfold]

/-- CR 702.19b: Single-blocker excess-damage corollary — when the trample attacker's combat
damage is at least `need := g.lethalRemaining b already (g.hasDeathtouch src)`,
`defaultCombatAssignment` assigns `need` to `b` and `dmg - need` to the attacked player or
planeswalker. -/
theorem defaultCombatAssignment_trample_single_blocker_excess (g : Game)
    (src b : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : g.blockersOf src.id = #[b])
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hexcess : g.lethalRemaining b already (g.hasDeathtouch src) ≤ g.combatDamageAmount src) :
    let dmg := g.combatDamageAmount src
    let need := g.lethalRemaining b already (g.hasDeathtouch src)
    g.defaultCombatAssignment src true already =
      { source := src.id
        toCreatures := #[(b.id, need)]
        toPlayer := dmg - need } := by
  rw [defaultCombatAssignment_trample_single_blocker g src b already hblk htr hlive]
  have hmin : min (g.combatDamageAmount src) (g.lethalRemaining b already (g.hasDeathtouch src)) =
      g.lethalRemaining b already (g.hasDeathtouch src) := by omega
  simp [hmin]

/-- CR 702.19b: Single-blocker shortfall corollary — when the trample attacker's combat damage
does not exceed `need := g.lethalRemaining b already (g.hasDeathtouch src)`,
`defaultCombatAssignment` assigns all `dmg` to `b` and `0` to the attacked player or
planeswalker. -/
theorem defaultCombatAssignment_trample_single_blocker_short (g : Game)
    (src b : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : g.blockersOf src.id = #[b])
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hshort : g.combatDamageAmount src ≤ g.lethalRemaining b already (g.hasDeathtouch src)) :
    g.defaultCombatAssignment src true already =
      { source := src.id
        toCreatures := #[(b.id, g.combatDamageAmount src)]
        toPlayer := 0 } := by
  rw [defaultCombatAssignment_trample_single_blocker g src b already hblk htr hlive]
  have hmin : min (g.combatDamageAmount src) (g.lethalRemaining b already (g.hasDeathtouch src)) =
      g.combatDamageAmount src := by omega
  simp [hmin]

/-- CR 702.19f / 506.4c / 800.4e: For a single blocker `b` when the trample attacker has no
live attack destination (`hasLiveAttackDestination = false`), `defaultCombatAssignment` assigns
all `combatDamageAmount src` to `b` and `0` to `toPlayer`. -/
theorem defaultCombatAssignment_trample_single_blocker_no_live_dest (g : Game)
    (src b : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : g.blockersOf src.id = #[b])
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = false) :
    g.defaultCombatAssignment src true already =
      { source := src.id
        toCreatures := #[(b.id, g.combatDamageAmount src)]
        toPlayer := 0 } := by
  unfold defaultCombatAssignment
  simp only [↓reduceIte, hblk, htr, hlive, Bool.false_eq_true]
  have hpos1 : 0 < (#[b] : Array GameObject).size := by simp
  simp only [hpos1, ↓reduceDIte]
  have hfold :
      #[b].foldl (trampleAssignStep g src.id (g.hasDeathtouch src))
          (g.combatDamageAmount src, #[], already) =
        (g.combatDamageAmount src - min (g.combatDamageAmount src)
            (g.lethalRemaining b already (g.hasDeathtouch src)),
          #[(b.id, min (g.combatDamageAmount src)
            (g.lethalRemaining b already (g.hasDeathtouch src)))],
          already.push {
            source := src.id
            toCreatures := #[(b.id, min (g.combatDamageAmount src)
              (g.lethalRemaining b already (g.hasDeathtouch src)))] }) := by
    rw [← Array.foldl_toList]
    rfl
  simp only [hfold]
  have hsum :
      min (g.combatDamageAmount src) (g.lethalRemaining b already (g.hasDeathtouch src)) +
        (g.combatDamageAmount src -
          min (g.combatDamageAmount src) (g.lethalRemaining b already (g.hasDeathtouch src))) =
        g.combatDamageAmount src := by omega
  simp [hsum]

/-- CR 702.19d: When a trample attacker has no remaining blockers and a live attack destination,
`defaultCombatAssignment` assigns all `combatDamageAmount src` to `toPlayer` (even when
`src.status.blocked = true`). -/
theorem defaultCombatAssignment_trample_blocked_no_blockers (g : Game)
    (src : GameObject) (already : Array CreatureCombatAssignment)
    (hemp : g.blockersOf src.id = #[])
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true) :
    g.defaultCombatAssignment src true already =
      { source := src.id, toCreatures := #[], toPlayer := g.combatDamageAmount src } := by
  unfold defaultCombatAssignment
  simp [hemp, htr, hlive]

/-- CR 510.1c (Contrast with CR 702.19d): When a blocked attacker without trample (and without
`creatureMayAssignDamageAsUnblocked`) has no remaining blockers, `defaultCombatAssignment`
assigns `0` damage (`toCreatures = #[]`, `toPlayer = 0`). -/
theorem defaultCombatAssignment_blocked_no_blockers_without_trample (g : Game)
    (src : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : src.status.blocked = true)
    (hemp : g.blockersOf src.id = #[])
    (htr : g.hasTrample src = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false) :
    g.defaultCombatAssignment src true already =
      { source := src.id, toCreatures := #[], toPlayer := 0 } := by
  unfold defaultCombatAssignment
  simp [hblk, hemp, htr, hbyp]

/-- CR 702.19f / 506.4c / 800.4e: When an attacking creature has no remaining blockers and no
live attack destination, `defaultCombatAssignment` assigns `0` damage (`toPlayer = 0`) even
when `g.hasTrample src = true`. -/
theorem defaultCombatAssignment_no_blockers_no_live_dest (g : Game)
    (src : GameObject) (already : Array CreatureCombatAssignment)
    (hemp : g.blockersOf src.id = #[])
    (hlive : g.hasLiveAttackDestination src = false) :
    g.defaultCombatAssignment src true already =
      { source := src.id, toCreatures := #[], toPlayer := 0 } := by
  unfold defaultCombatAssignment
  simp [hemp, hlive]

/-- CR 702.19f / 506.4c / 800.4e: Whenever an attacking creature has no live attack destination
(`hasLiveAttackDestination = false`), `Game.defaultCombatAssignment` assigns `toPlayer = 0`
regardless of the number of blockers and regardless of `g.hasTrample src`. -/
theorem defaultCombatAssignment_no_live_dest_toPlayer_zero (g : Game)
    (src : GameObject) (already : Array CreatureCombatAssignment)
    (hlive : g.hasLiveAttackDestination src = false) :
    (g.defaultCombatAssignment src true already).toPlayer = 0 := by
  unfold defaultCombatAssignment
  simp only [↓reduceIte, hlive, Bool.false_eq_true, Bool.not_false, Bool.or_true]
  split
  · split <;> rfl
  · rfl

/-- CR 702.19b,d,f / 510.1a,c: For any live attacking trample creature with duplicate-free
blockers (arbitrary count, live or removed attack destination), `Game.defaultCombatAssignment`
produces an assignment accepted by `Game.checkCombatAssignment` in any non-negative batch
extending `already` with that assignment. -/
theorem defaultCombatAssignment_trample_ok (g : Game) (src : GameObject)
    (already batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (_htr : g.hasTrample src = true)
    (hnodupBlockers : ((g.blockersOf src.id).toList.map (·.id)).Nodup)
    (hbatch : ∃ tail : Array CreatureCombatAssignment,
      batch = already ++ #[g.defaultCombatAssignment src true already] ++ tail ∧
      (∀ a ∈ already, ∀ p ∈ a.toCreatures, 0 ≤ p.2) ∧
      (∀ a ∈ tail, ∀ p ∈ a.toCreatures, 0 ≤ p.2)) :
    g.checkCombatAssignment (g.defaultCombatAssignment src true already) true batch = .ok () :=
  defaultCombatAssignment_ok g src true already batch hfind hbf hatk
    (fun _ => hnodupBlockers) hbatch

end Game
end Mtg.Engine
