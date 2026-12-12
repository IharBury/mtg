import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.118 Skulk Rule Proofs (`Mtg.Engine.Proofs.RulesSkulk`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.118 (Skulk)** and its interactions with CR 107.1b, CR 113.6,
CR 113.7a, CR 122.1b, CR 208.2 / 613.1g, CR 305.7, CR 612.2 / 613.1c,
CR 613.1f, and CR 708.2a:

- **CR 702.118a** (evasion ability, AST / canonical name / `ofName?` / tag
  matching / direct empty `KeywordAbility.expand` / zero expanded triggers /
  Layer-3 text-change invariance)
- **CR 702.118c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... (.mechanic .skulk) ≤ 1` preservation, and end-to-end
  Layer-6 `currentKeywords_skulk_count_le_one` /
  `currentKeywords_skulk_count` whenever the base card or LKI snapshot has at
  most one printed skulk instance)
- **CR 122.1b** (no keyword counter grants skulk:
  `CounterKind.grantedKeyword?_ne_skulk`,
  `keywordCounterAbilities_hasSkulk_false`, and
  `keywordCounterAbilities_skulk_count_zero`)
- **CR 113.6 / 113.7a / 305.7 / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasSkulk_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` skulk semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.118b, CR 208.2 / 613.1g & CR 107.1b** (combat blocking evasion in
  `Game.canBlock`: a creature with skulk can't be blocked by creatures with
  greater evaluated power, including signed negative-power comparisons such as
  a non-negative-power creature unable to block a negative-power skulk
  attacker, necessity `canBlock_skulk_requires_creature_power_le`, exact
  conjunct characterization `canBlock_skulk_clause_iff`, asymmetry showing a
  blocker's own skulk imposes no restriction when the attacker lacks skulk, and
  sufficiency of lesser-or-equal power — including equal power — for the skulk
  conjunct).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.skulk` -/

private theorem mechanicKeyword_beq_skulk_iff (mk : MechanicKeyword) :
    (mk == MechanicKeyword.skulk) = true ↔ mk = .skulk := by
  cases mk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem skulk_beq_mechanicKeyword_iff (mk : MechanicKeyword) :
    (MechanicKeyword.skulk == mk) = true ↔ mk = .skulk := by
  cases mk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem simpleKeyword_beq_skulk_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.mechanic .skulk) = true ↔ sk = .mechanic .skulk := by
  cases sk with
  | mechanic mk =>
    change (mk == MechanicKeyword.skulk) = true ↔
      SimpleKeyword.mechanic mk = .mechanic .skulk
    rw [mechanicKeyword_beq_skulk_iff]
    exact ⟨fun h => congrArg SimpleKeyword.mechanic h, fun h => SimpleKeyword.mechanic.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem skulk_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.mechanic .skulk == sk) = true ↔ sk = .mechanic .skulk := by
  cases sk with
  | mechanic mk =>
    change (MechanicKeyword.skulk == mk) = true ↔
      SimpleKeyword.mechanic mk = .mechanic .skulk
    rw [skulk_beq_mechanicKeyword_iff]
    exact ⟨fun h => congrArg SimpleKeyword.mechanic h, fun h => SimpleKeyword.mechanic.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_skulk_iff (k : KeywordAbility) :
    (k == Keyword.skulk) = true ↔ k = Keyword.skulk := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .skulk) = true ↔
      KeywordAbility.simple sk = .simple (.mechanic .skulk)
    rw [simpleKeyword_beq_skulk_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem skulk_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.skulk == k) = true ↔ k = Keyword.skulk := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.mechanic .skulk == sk) = true ↔
      KeywordAbility.simple sk = .simple (.mechanic .skulk)
    rw [skulk_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_skulk_symm (k : KeywordAbility) :
    (Keyword.skulk == k) = (k == Keyword.skulk) :=
  Bool.eq_iff_iff.mpr ((skulk_beq_keyword_iff k).trans (keyword_beq_skulk_iff k).symm)

private theorem list_countSkulk_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.skulk then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.skulk then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.skulk) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_skulk_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) (.mechanic .skulk) =
      KeywordAbility.countSimple ks (.mechanic .skulk) +
        if (k == Keyword.skulk) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.skulk) = true
  · simp [Keyword.skulk] at hk ⊢
    simp [hk]
  · simp [Keyword.skulk] at hk ⊢
    simp [hk]

private theorem hasSkulk_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasSkulk ks = ks.toList.any (· == Keyword.skulk) := by
  unfold KeywordAbility.hasSkulk KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.skulk == x) =
      (fun x : KeywordAbility => x == Keyword.skulk) := by
    funext x
    exact keyword_beq_skulk_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countSkulk_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.skulk) = false) :
    xs.foldl (fun n k => if k == Keyword.skulk then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_skulk_eq_zero_of_not_hasSkulk {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSkulk ks = false) :
    KeywordAbility.countSimple ks (.mechanic .skulk) = 0 := by
  rw [hasSkulk_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countSkulk_eq_zero_of_any_false h

private theorem list_countSkulk_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.skulk) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.skulk then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.skulk) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countSkulk_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.skulk) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_skulk_pos_of_hasSkulk {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSkulk ks = true) :
    0 < KeywordAbility.countSimple ks (.mechanic .skulk) := by
  rw [hasSkulk_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countSkulk_pos_of_any_true h

private theorem list_filter_countSkulk_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.skulk then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.skulk then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.skulk) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countSkulk_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.skulk) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countSkulk_foldl (rest.filter p) 1, list_countSkulk_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_skulk_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) (.mechanic .skulk) ≤
      KeywordAbility.countSimple ks (.mechanic .skulk) := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countSkulk_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws (s : String)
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

/-! ### 1. CR 702.118a — Evasion Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.118a: Canonical Oracle text name of `MechanicKeyword.skulk`. -/
theorem skulk_oracleName : MechanicKeyword.skulk.oracleName = "skulk" := rfl

/-- CR 702.118a: `MechanicKeyword.skulk` belongs to `MechanicKeyword.all`. -/
theorem skulk_mem_all : MechanicKeyword.skulk ∈ MechanicKeyword.all := by
  simp [MechanicKeyword.all]

/-- CR 702.118a: `MechanicKeyword.ofName?` parses `"skulk"` to `some .skulk`. -/
theorem skulk_ofName? : MechanicKeyword.ofName? "skulk" = some .skulk := rfl

/-- CR 702.118c: Multiple instances of skulk on the same creature are redundant
(`MechanicKeyword.isCumulative = false`). -/
theorem skulk_not_cumulative : MechanicKeyword.skulk.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.118a: Canonical Oracle text name of `SimpleKeyword.mechanic .skulk`. -/
theorem skulk_oracleName :
    (SimpleKeyword.mechanic .skulk).oracleName = "skulk" := rfl

/-- CR 702.118a: `SimpleKeyword.mechanic .skulk` belongs to `SimpleKeyword.all`. -/
theorem skulk_mem_all : SimpleKeyword.mechanic .skulk ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all, MechanicKeyword.all]

/-- CR 702.118a: `SimpleKeyword.ofName?` parses `"skulk"` to `some (.mechanic .skulk)`. -/
theorem skulk_ofName? : SimpleKeyword.ofName? "skulk" = some (.mechanic .skulk) := by
  unfold SimpleKeyword.ofName?
  have htr : "skulk".trimAscii.copy = "skulk" :=
    trimAscii_copy_eq_self_of_no_ws "skulk" (by decide)
  have hlow : "skulk".map Char.toLower = "skulk" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.118a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Skulk"` to
`some (.mechanic .skulk)`. -/
theorem skulk_ofName?_title : SimpleKeyword.ofName? "Skulk" = some (.mechanic .skulk) := by
  unfold SimpleKeyword.ofName?
  have htr : "Skulk".trimAscii.copy = "Skulk" :=
    trimAscii_copy_eq_self_of_no_ws "Skulk" (by decide)
  have hlow : "Skulk".map Char.toLower = "skulk" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.118c: Multiple instances of skulk on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem skulk_not_cumulative :
    (SimpleKeyword.mechanic .skulk).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.118a: Layer-3 text-changing effects leave `Keyword.skulk`
unchanged. -/
theorem applyTextChanges_skulk (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.skulk = Keyword.skulk := by
  change (if tcs.isEmpty then Keyword.skulk else _) = Keyword.skulk
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.118a: `Keyword.skulk` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .skulk`. -/
theorem matchesTag_skulk_simple_iff (sk : SimpleKeyword) :
    Keyword.skulk.matchesTag (.simple sk) = true ↔ sk = .mechanic .skulk := by
  change (SimpleKeyword.mechanic .skulk == sk) = true ↔ sk = .mechanic .skulk
  exact skulk_beq_simpleKeyword_iff sk

/-- CR 702.118a: `Keyword.skulk` never matches any parameterized keyword tag. -/
theorem matchesTag_skulk_param (pt : ParamKeywordTag) :
    Keyword.skulk.matchesTag (.param pt) = false := rfl

/-- CR 702.118a: Skulk is a direct evasion ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_skulk_empty :
    KeywordAbility.expand Keyword.skulk = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.118a: Layer-3 text-changing effects neither add nor remove skulk from
any keyword array. -/
theorem hasSkulk_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasSkulk (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasSkulk ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.skulk) =
        (k == Keyword.skulk) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.skulk) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasSkulk
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasSkulk ks
  split
  · rfl
  · rw [hasSkulk_eq_any_list, hasSkulk_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.skulk) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.skulk) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.118a: Layer-3 text-changing effects preserve the exact number of skulk
instances in any keyword array. -/
theorem countSimple_applyTextChanges_skulk (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .skulk) =
      KeywordAbility.countSimple ks (.mechanic .skulk) := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.skulk) =
        (k == Keyword.skulk) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.skulk) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      (.mechanic .skulk) =
    KeywordAbility.countSimple ks (.mechanic .skulk)
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.skulk) = true then n + 1 else n) =
        (if (k == Keyword.skulk) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k => if (HasTextChange.applyTextChanges tcs k == Keyword.skulk) = true then n + 1 else n) =
        (fun n k => if (k == Keyword.skulk) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.118c — Redundancy & Deduplication of Multiple Skulk Instances -/

/-- CR 702.118c: Multiple instances of skulk on the same creature are redundant. -/
theorem skulk_not_cumulative : Keyword.skulk.isCumulative = false := rfl

/-- `KeywordAbility.hasSkulk ks = true` if and only if `Keyword.skulk ∈ ks`. -/
theorem hasSkulk_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasSkulk ks = true ↔ Keyword.skulk ∈ ks := by
  rw [hasSkulk_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_skulk_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.skulk, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks (.mechanic .skulk)` if and only if
`KeywordAbility.hasSkulk ks = true`. -/
theorem countSimple_skulk_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .skulk) ↔
      KeywordAbility.hasSkulk ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasSkulk ks with
    | true => rfl
    | false =>
      have hz := countSimple_skulk_eq_zero_of_not_hasSkulk h
      omega
  · exact countSimple_skulk_pos_of_hasSkulk

/-- CR 702.118c: Adding `Keyword.skulk` to a keyword array that already has skulk is a no-op. -/
theorem add_skulk_of_hasSkulk {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSkulk ks = true) :
    KeywordAbility.add ks Keyword.skulk = ks := by
  unfold add
  have hcont : ks.contains Keyword.skulk = true := h
  simp [skulk_not_cumulative, hcont]

/-- Adding `Keyword.skulk` guarantees `hasSkulk = true`. -/
theorem add_skulk_hasSkulk (ks : Array KeywordAbility) :
    KeywordAbility.hasSkulk (KeywordAbility.add ks Keyword.skulk) = true := by
  by_cases h : KeywordAbility.hasSkulk ks = true
  · rw [add_skulk_of_hasSkulk h]; exact h
  · have hfalse : ks.contains Keyword.skulk = false := Bool.eq_false_iff.mpr h
    rw [hasSkulk_iff_mem]
    unfold add
    simp only [skulk_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasSkulk = true` iff `ks` already had skulk or
`k = Keyword.skulk`. -/
theorem add_hasSkulk_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasSkulk (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasSkulk ks = true ∨ k = Keyword.skulk := by
  rw [hasSkulk_iff_mem, hasSkulk_iff_mem]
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
      · exact (hasSkulk_iff_mem ks).mp hcont

/-- CR 702.118c: Merging two skulk instances deduplicates to a single instance. -/
theorem merge_skulk_dup :
    KeywordAbility.merge #[Keyword.skulk] #[Keyword.skulk] = #[Keyword.skulk] := by
  have hskulk : KeywordAbility.hasSkulk #[Keyword.skulk] = true :=
    (hasSkulk_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_skulk_of_hasSkulk hskulk]

/-- CR 702.118c: Merging `#[Keyword.skulk]` into an array that already has skulk is a no-op. -/
theorem merge_skulk_of_hasSkulk {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSkulk ks = true) :
    KeywordAbility.merge ks #[Keyword.skulk] = ks := by
  unfold merge
  simp [add_skulk_of_hasSkulk h]

private theorem foldl_add_hasSkulk_iff (xs : List KeywordAbility) (a : Array KeywordAbility) :
    KeywordAbility.hasSkulk (xs.foldl add a) = true ↔
      KeywordAbility.hasSkulk a = true ∨ Keyword.skulk ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasSkulk_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has skulk iff either input array has skulk. -/
theorem merge_hasSkulk_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasSkulk (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasSkulk a = true ∨ KeywordAbility.hasSkulk b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasSkulk_iff, Array.mem_toList_iff,
    ← hasSkulk_iff_mem]

/-- CR 702.118c: Adding `Keyword.skulk` to an array with at most one skulk instance produces
exactly one skulk instance (never two). -/
theorem countSimple_add_skulk_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.skulk) (.mechanic .skulk) = 1 := by
  by_cases h : KeywordAbility.hasSkulk ks = true
  · rw [add_skulk_of_hasSkulk h]
    have hpos := countSimple_skulk_pos_of_hasSkulk h
    omega
  · have hfalse : KeywordAbility.hasSkulk ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_skulk_eq_zero_of_not_hasSkulk hfalse
    have hcont : ks.contains Keyword.skulk = false := hfalse
    unfold add
    simp only [skulk_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_skulk_push, hz]
    have hbeq : (Keyword.skulk == Keyword.skulk) = true := rfl
    simp [hbeq]

/-- CR 702.118c: Adding any keyword `k` to an array with at most one skulk instance preserves
`countSimple ... (.mechanic .skulk) ≤ 1`. -/
theorem countSimple_add_skulk_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .skulk) ≤ 1 := by
  by_cases hk : (k == Keyword.skulk) = true
  · have heq : k = Keyword.skulk := (keyword_beq_skulk_iff k).mp hk
    subst heq
    rw [countSimple_add_skulk_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_skulk_push]
      have hkF : (k == Keyword.skulk) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.118c: Merging any keyword array `b` (even containing repeated skulk entries) into an
array `a` with at most one skulk instance never exceeds one skulk instance. -/
theorem countSimple_merge_skulk_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .skulk) ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_skulk_le_one a k hle)

private theorem foldl_merge_hasSkulk_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasSkulk (xss.foldl merge acc) = true ↔
      KeywordAbility.hasSkulk acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasSkulk ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasSkulk_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hskulk⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hskulk⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hskulk⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hskulk)
      · exact Or.inr ⟨ys, hys, hskulk⟩

/-- `KeywordAbility.mergeAll kss` has skulk iff some input array in `kss` has skulk. -/
theorem mergeAll_hasSkulk_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasSkulk (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasSkulk ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasSkulk_iff]
  have hempty : KeywordAbility.hasSkulk #[] = false := by
    simp [KeywordAbility.hasSkulk, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.118c: `KeywordAbility.mergeAll kss` unconditionally contains at most one `Keyword.skulk`
instance, regardless of how many skulk entries appear across `kss`. -/
theorem countSimple_mergeAll_skulk_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .skulk) ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc (.mechanic .skulk) ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) (.mechanic .skulk) ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_skulk_le_one acc ks hacc)

end KeywordAbility

/-! ### 3. CR 122.1b — No Skulk Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.skulk`. -/
theorem grantedKeyword?_ne_skulk (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.skulk := by
  cases k <;> simp [grantedKeyword?, Keyword.skulk]

end CounterKind

namespace Game

private theorem foldl_keywordCounters_hasSkulk_false (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (hnone : ∀ p ∈ entries, p.2 ≠ Keyword.skulk)
    (hacc : KeywordAbility.hasSkulk acc = false) :
    KeywordAbility.hasSkulk
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = false := by
  induction entries generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 ≠ Keyword.skulk :=
      fun q hq => hnone q (List.mem_cons_of_mem _ hq)
    have hkw : kw ≠ Keyword.skulk := hnone (k, kw) List.mem_cons_self
    simp only [List.foldl_cons]
    apply ih _ hrest
    split
    · apply Bool.eq_false_iff.mpr
      intro hmem
      rw [KeywordAbility.merge_hasSkulk_iff] at hmem
      rcases hmem with haccT | hkwArr
      · exact Bool.noConfusion (hacc.symm.trans haccT)
      · rw [KeywordAbility.hasSkulk_iff_mem] at hkwArr
        split at hkwArr
        · exact hkw (Array.eq_of_mem_replicate hkwArr).symm
        · rw [← Array.mem_toList_iff] at hkwArr
          simp only [List.mem_singleton] at hkwArr
          exact hkw hkwArr.symm
    · exact hacc

/-- CR 122.1b / 702.118a: Keyword counters on `o` never grant `Keyword.skulk`. -/
theorem keywordCounterAbilities_hasSkulk_false (o : GameObject) :
    KeywordAbility.hasSkulk (keywordCounterAbilities o) = false := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.hasSkulk, KeywordAbility.hasSimple]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnone : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.skulk := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp [hgk] at hmap
        subst hmap
        intro heq
        exact CounterKind.grantedKeyword?_ne_skulk k (hgk.trans (congrArg some heq))
    exact foldl_keywordCounters_hasSkulk_false o CounterKind.keywordCounters.toList #[]
      hnone (by simp [KeywordAbility.hasSkulk, KeywordAbility.hasSimple])

/-- CR 122.1b / 702.118c: `keywordCounterAbilities o` always contains zero `Keyword.skulk`
instances. -/
theorem keywordCounterAbilities_skulk_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .skulk) = 0 :=
  countSimple_skulk_eq_zero_of_not_hasSkulk (keywordCounterAbilities_hasSkulk_false o)

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.118a / 702.178b: Skulk functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_skulk (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.skulk = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.118a: Any multiplicity of `Keyword.skulk` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_skulk_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.skulk) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepSkulk (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem hasSkulk_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasSkulk (a.push k) =
      (KeywordAbility.hasSkulk a || (k == Keyword.skulk)) := by
  rw [hasSkulk_eq_any_list, hasSkulk_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepSkulk_hasSkulk (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasSkulk (resolveProtStepSkulk src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasSkulk acc || (k == Keyword.skulk)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasSkulk
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasSkulk a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasSkulk_push]
        change (KeywordAbility.hasSkulk a || false) = KeywordAbility.hasSkulk a
        exact Bool.or_false _
  unfold resolveProtStepSkulk
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.skulk) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasSkulk_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasSkulk_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasSkulk_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasSkulk_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.skulk) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasSkulk_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasSkulk_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasSkulk_push]; exact Bool.or_false _
  | _ => exact hasSkulk_push acc _

private theorem resolveProtectionKeywords_foldl_hasSkulk (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasSkulk
      (ks.foldl (resolveProtStepSkulk src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasSkulk acc || ks.any (· == Keyword.skulk)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepSkulk_hasSkulk, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.skulk`. -/
theorem resolveProtectionKeywords_hasSkulk (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasSkulk (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasSkulk ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepSkulk src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasSkulk, hasSkulk_eq_any_list ks]
  have hempty : KeywordAbility.hasSkulk #[] = false := by
    simp [KeywordAbility.hasSkulk, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepSkulk_countSimple_skulk (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
      (resolveProtStepSkulk src cmdId? dropUnchosen acc k) (.mechanic .skulk) =
      KeywordAbility.countSimple acc (.mechanic .skulk) +
        if (k == Keyword.skulk) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        (.mechanic .skulk) =
        KeywordAbility.countSimple a (.mechanic .skulk) := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_skulk_push]
        change KeywordAbility.countSimple a (.mechanic .skulk) +
          (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepSkulk
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.skulk) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_skulk_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_skulk_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_skulk_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_skulk_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.skulk) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_skulk_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_skulk_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_skulk_push]; exact Nat.add_zero _
  | _ => exact countSimple_skulk_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_skulk (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
      (ks.foldl (resolveProtStepSkulk src cmdId? dropUnchosen) acc) (.mechanic .skulk) =
      KeywordAbility.countSimple acc (.mechanic .skulk) +
        ks.foldl (fun n k => if k == Keyword.skulk then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepSkulk_countSimple_skulk]
    by_cases hk : (k == Keyword.skulk) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countSkulk_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.skulk`. -/
theorem resolveProtectionKeywords_countSimple_skulk (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
      (.mechanic .skulk) =
      KeywordAbility.countSimple ks (.mechanic .skulk) := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepSkulk src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_skulk]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.118a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the snapshot's
recorded skulk status. -/
theorem baseKeywordsWithCounters_lki_hasSkulk (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasSkulk (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasSkulk o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasSkulk o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.118a: A face-down masked non-LKI object has no skulk in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants skulk). -/
theorem baseKeywordsWithCounters_faceDown_hasSkulk (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasSkulk (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasSkulk_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.118a: A face-up non-LKI object has skulk in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has skulk (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasSkulk (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasSkulk (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasSkulk (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasSkulk_iff, resolveProtectionKeywords_hasSkulk,
    keywordCounterAbilities_hasSkulk_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasSkulk_applyTextChanges, or_false]

/-- CR 113.7a / 702.118a: On an LKI snapshot, `Game.hasSkulk` evaluates directly to
`KeywordAbility.hasSkulk o.printed.keywords`. -/
theorem hasSkulk_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasSkulk o = KeywordAbility.hasSkulk o.printed.keywords := by
  unfold hasSkulk hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasSkulk o o.printed.keywords false

/-- CR 613.1f / 702.118a: `"loses all abilities"` (`AbilityRemoval.all`) removes skulk. -/
theorem applyLayer6Removal_all_hasSkulk (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasSkulk (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasSkulk, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.118a: `"loses indestructible"` leaves skulk untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasSkulk (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasSkulk (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasSkulk st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasSkulk_iff_mem, KeywordAbility.hasSkulk_iff_mem, Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.118a: `"loses [keywords]"` removes skulk when `Keyword.skulk ∈ ks`. -/
theorem applyLayer6Removal_loseSkulk_hasSkulk (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.skulk ∈ ks) :
    KeywordAbility.hasSkulk (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hskulk
  rw [KeywordAbility.hasSkulk_iff_mem, Array.mem_filter] at hskulk
  rcases hskulk with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.skulk (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.118a: `"loses [keywords]"` leaves skulk untouched when
`Keyword.skulk ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_skulk (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.skulk ∉ ks) :
    KeywordAbility.hasSkulk (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasSkulk st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasSkulk_iff_mem, KeywordAbility.hasSkulk_iff_mem, Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk =>
        have hsk : sk = .mechanic .skulk := (simpleKeyword_beq_skulk_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.118c: Layer-6 ability removals never increase the count of skulk instances. -/
theorem applyLayer6Removal_countSimple_skulk_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw (.mechanic .skulk) ≤
      KeywordAbility.countSimple st.kw (.mechanic .skulk) := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_skulk_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_skulk_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] (.mechanic .skulk) ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.118a: Any Layer-6 entry whose `addKw` contains skulk grants skulk to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasSkulk_of_addSkulk (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasSkulk e.addKw = true) :
    KeywordAbility.hasSkulk (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasSkulk_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasSkulk_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasSkulk_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.118c: Applying any Layer-6 entry preserves the single-instance skulk bound
`countSimple ... (.mechanic .skulk) ≤ 1`. -/
theorem applyLayer6Entry_countSimple_skulk_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw
      (.mechanic .skulk) ≤ 1 := by
  have hbase : KeywordAbility.countSimple
      (applyLayer6Removal trackKw isOnBf e.rem cur).kw (.mechanic .skulk) ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_skulk_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_skulk_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_skulk_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_skulk_le_one _ _ hbase

/-- CR 613.1f / 702.118a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasSkulk`. -/
theorem evalLayer6Fast_hasSkulk_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasSkulk (g.evalLayer6Fast o).kw =
      KeywordAbility.hasSkulk (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasSkulk (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed skulk. -/
theorem mkLayer6InitState_masked_hasSkulk (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasSkulk
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasSkulk, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.118c: `mkLayer6InitState` produces at most as many skulk instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_skulk_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw (.mechanic .skulk) ≤
      KeywordAbility.countSimple bc.keywords (.mechanic .skulk) := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_skulk]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_skulk]
        exact Nat.le_refl _

/-- CR 613.1f / 702.118c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords` filtering)
never increases the count of skulk instances. -/
theorem finalizeLayer6State_countSimple_skulk_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      (.mechanic .skulk) ≤
      KeywordAbility.countSimple st.kw (.mechanic .skulk) := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_skulk_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_skulk_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_skulk_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.118c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... (.mechanic .skulk) ≤ 1` across arbitrary numbers of grants,
counters, and removals. -/
theorem evalLayer6Loop_countSimple_skulk_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .skulk) ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_skulk_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.118c: `runLayer6Entries` preserves
`countSimple ... (.mechanic .skulk) ≤ 1` whenever `initState` has at most one skulk instance
and `finalize` does not increase skulk count. -/
theorem runLayer6Entries_countSimple_skulk_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .skulk) ≤
      KeywordAbility.countSimple s.kw (.mechanic .skulk))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .skulk) ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_skulk_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_skulk_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.118c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one skulk
instance on any object whose base card (or LKI snapshot) has at most one printed skulk instance
(`hle`), regardless of Auras, Equipment, static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_skulk_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .skulk) ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple (evalLayer6Step g needStaticsTs mode evalPeer? o).kw
        (.mechanic .skulk) ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_skulk]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc : (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
          g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_skulk_le_one
      · intro s
        exact finalizeLayer6State_countSimple_skulk_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_skulk_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.118c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.skulk`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed skulk instance
(`hle`). -/
theorem evalLayer6Fast_skulk_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw (.mechanic .skulk) ≤ 1 :=
  evalLayer6Aux_countSimple_skulk_le_one g false .full 2 o hle

/-- CR 702.118c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.skulk` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed skulk instance (`hle`). -/
theorem evalLayer6_skulk_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw (.mechanic .skulk) ≤ 1 :=
  evalLayer6Aux_countSimple_skulk_le_one g true .full 2 o hle

/-- CR 702.118c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.skulk`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed skulk instance
(`hle`). -/
theorem currentKeywords_skulk_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .skulk) ≤ 1 :=
  evalLayer6Aux_countSimple_skulk_le_one g false .keywords 2 o hle

/-- CR 702.118c / 613.1f: Exact skulk-instance count in `Game.currentKeywords g o` (`1` if
`g.hasSkulk o = true` and `0` if `g.hasSkulk o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed skulk instance (`hle`). -/
theorem currentKeywords_skulk_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .skulk) =
      if g.hasSkulk o then 1 else 0 := by
  have hbound := currentKeywords_skulk_count_le_one g o hle
  cases hskulk : g.hasSkulk o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .skulk) :=
      (KeywordAbility.countSimple_skulk_pos_iff _).mpr hskulk
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_skulk_eq_zero_of_not_hasSkulk hskulk

/-! ### 5. CR 702.118b, CR 208.2 / 613.1g & CR 107.1b — Combat Blocking Evasion (`Game.canBlock`) -/

/-- CR 208.2 / 613.1g / 702.118b: `Game.power` is definitionally `Game.snapshotPower`, so the
skulk check in `Game.canBlock` compares full Layer-7 evaluated powers. -/
theorem power_eq_snapshotPower (g : Game) (o : GameObject) :
    g.power o = g.snapshotPower o := rfl

/-- CR 702.118b: A creature with skulk can't be blocked by a creature with strictly greater
evaluated power (`g.power attacker < g.power blocker`). -/
theorem canBlock_false_of_skulk_greater_power (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasSkulk attacker = true)
    (hgt : g.power attacker < g.power blocker) :
    g.canBlock blocker attacker = false := by
  have hnotle : decide (g.snapshotPower blocker ≤ g.snapshotPower attacker) = false := by
    apply decide_eq_false
    change ¬(g.power blocker ≤ g.power attacker)
    omega
  unfold canBlock
  simp [hatk, hnotle]

/-- CR 702.118b / 107.1b: Because power is compared as a signed integer, a creature with
non-negative power (including 0 power) can't block a negative-power creature with skulk. -/
theorem canBlock_false_of_skulk_nonneg_blocker_neg_attacker (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasSkulk attacker = true)
    (hneg : g.power attacker < 0)
    (hnonneg : 0 ≤ g.power blocker) :
    g.canBlock blocker attacker = false :=
  canBlock_false_of_skulk_greater_power g blocker attacker hatk (by omega)

/-- CR 702.118b (necessity): Every legal blocker of an attacking creature with skulk has
evaluated power less than or equal to the attacker's evaluated power. -/
theorem canBlock_skulk_power_le (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasSkulk attacker = true) :
    g.power blocker ≤ g.power attacker := by
  by_cases hle : g.power blocker ≤ g.power attacker
  · exact hle
  · have hgt : g.power attacker < g.power blocker := by omega
    exact absurd
      ((canBlock_false_of_skulk_greater_power g blocker attacker hatk hgt) ▸ h)
      Bool.noConfusion

/-- CR 702.118b (full necessity): Every legal blocker of an attacking creature with skulk is a
creature whose evaluated power is at most the attacker's evaluated power. -/
theorem canBlock_skulk_requires_creature_power_le (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasSkulk attacker = true) :
    g.isCreature blocker = true ∧ g.power blocker ≤ g.power attacker := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  exact ⟨hcr, canBlock_skulk_power_le g blocker attacker h hatk⟩

/-- CR 702.118b (exact conjunct characterization): The skulk evasion conjunct in `Game.canBlock`
holds if and only if whenever `attacker` has skulk, `blocker`'s evaluated power is less than or
equal to `attacker`'s evaluated power. (This characterizes only the skulk conjunct; other blocking
legality conditions and evasions in `Game.canBlock` still apply.) -/
theorem canBlock_skulk_clause_iff (g : Game) (blocker attacker : GameObject) :
    (!g.hasSkulk attacker || decide (g.snapshotPower blocker ≤ g.snapshotPower attacker)) = true ↔
      (g.hasSkulk attacker = true → g.power blocker ≤ g.power attacker) := by
  cases g.hasSkulk attacker with
  | false =>
    simp
  | true =>
    change decide (g.power blocker ≤ g.power attacker) = true ↔
      (true = true → g.power blocker ≤ g.power attacker)
    simp

/-- CR 702.118b (asymmetry): Unlike shadow, skulk is one-directional — a blocker's own skulk
imposes no blocking restriction when `attacker` does not have skulk (the skulk conjunct in
`Game.canBlock` holds vacuously). -/
theorem canBlock_skulk_clause_of_no_attacker_skulk (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasSkulk attacker = false) :
    (!g.hasSkulk attacker || decide (g.snapshotPower blocker ≤ g.snapshotPower attacker)) = true := by
  simp [hatk]

/-- CR 702.118b: Any blocker whose evaluated power is less than or equal to the attacker's
evaluated power (including negative-power comparisons per CR 107.1b) satisfies the skulk conjunct
in `Game.canBlock`. -/
theorem canBlock_skulk_clause_of_power_le (g : Game)
    (blocker attacker : GameObject)
    (hle : g.power blocker ≤ g.power attacker) :
    (!g.hasSkulk attacker || decide (g.snapshotPower blocker ≤ g.snapshotPower attacker)) = true := by
  have hd : decide (g.snapshotPower blocker ≤ g.snapshotPower attacker) = true :=
    decide_eq_true hle
  simp [hd]

/-- CR 702.118b: A creature with power equal to the attacker's power does not have greater power
and therefore satisfies the skulk conjunct in `Game.canBlock`. -/
theorem canBlock_skulk_clause_of_equal_power (g : Game)
    (blocker attacker : GameObject)
    (heq : g.power blocker = g.power attacker) :
    (!g.hasSkulk attacker || decide (g.snapshotPower blocker ≤ g.snapshotPower attacker)) = true :=
  canBlock_skulk_clause_of_power_le g blocker attacker (Int.le_of_eq heq)

end Game
end Mtg.Engine
