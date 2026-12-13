import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.31 Horsemanship Rule Proofs (`Mtg.Engine.Proofs.RulesHorsemanship`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.31 (Horsemanship)** and its interactions with CR 101.2, CR 113.6,
CR 113.7a, CR 122.1b, CR 305.7, CR 506.3, CR 509.1b, CR 612.2 / 613.1c,
CR 613.1a,f, CR 702.178b, and CR 708.2a:

- **CR 702.31a** (evasion ability, AST / canonical name / `MechanicKeyword.ofName?`
  / `SimpleKeyword.ofName?` / `KeywordAbility.ofSimpleName?` / `KeywordTag`
  matching and `hasTag` equivalence / direct empty `KeywordAbility.expand` /
  zero expanded triggers / Layer-3 text-change invariance / `EventObject` &
  `viewHasKeywordWith` LKI consistency)
- **CR 702.31c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... (.mechanic .horsemanship) ≤ 1` preservation, and end-to-end
  Layer-6 `currentKeywords_horsemanship_count_le_one` /
  `currentKeywords_horsemanship_count` whenever the base card or LKI snapshot
  has at most one printed horsemanship instance)
- **CR 122.1b** (no keyword counter grants horsemanship:
  `CounterKind.grantedKeyword?_ne_horsemanship`,
  `keywordCounterAbilities_hasHorsemanship_false`, and
  `keywordCounterAbilities_horsemanship_count_zero`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (battlefield-only zone scope, `resolveProtectionKeywords` and
  `baseKeywordsWithCounters` characterizations for LKI snapshots, face-down
  permanents, and face-up permanents, `hasHorsemanship_lkiSnapshot`,
  `hasHorsemanship_lkiEventObjectAsGameObject`, `mkLayer6InitState`
  masked/face-up/count bounds, `applyLayer6Removal` / `applyLayer6Entry` /
  `finalizeLayer6State` / `evalLayer6Loop` / `runLayer6Entries` /
  `evalLayer6Aux` horsemanship semantics and `countSimple ≤ 1` preservation,
  `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.snapshot` consistency)
- **CR 702.31b, CR 506.3 & CR 509.1b** (combat blocking evasion in
  `Game.canBlock`: a creature with horsemanship can't be blocked by creatures
  without horsemanship, necessity `canBlock_horsemanship_requires_horsemanship`
  and `canBlock_horsemanship_requires_creature_and_horsemanship`, exact conjunct
  characterization `canBlock_horsemanship_clause_iff`, asymmetry showing a
  blocker's own horsemanship imposes no restriction when the attacker lacks
  horsemanship, and sufficiency `canBlock_horsemanship_clause_of_horsemanship_blocker`
  matching CR 702.31b sentence 2 that a creature with horsemanship can block a
  creature with or without horsemanship).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.horsemanship` -/

private theorem mechanicKeyword_beq_horsemanship_iff (mk : MechanicKeyword) :
    (mk == MechanicKeyword.horsemanship) = true ↔ mk = .horsemanship := by
  cases mk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem horsemanship_beq_mechanicKeyword_iff (mk : MechanicKeyword) :
    (MechanicKeyword.horsemanship == mk) = true ↔ mk = .horsemanship := by
  cases mk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem simpleKeyword_beq_horsemanship_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.mechanic .horsemanship) = true ↔ sk = .mechanic .horsemanship := by
  cases sk with
  | mechanic mk =>
    change (mk == MechanicKeyword.horsemanship) = true ↔
      SimpleKeyword.mechanic mk = .mechanic .horsemanship
    rw [mechanicKeyword_beq_horsemanship_iff]
    exact ⟨fun h => congrArg SimpleKeyword.mechanic h, fun h => SimpleKeyword.mechanic.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem horsemanship_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.mechanic .horsemanship == sk) = true ↔ sk = .mechanic .horsemanship := by
  cases sk with
  | mechanic mk =>
    change (MechanicKeyword.horsemanship == mk) = true ↔
      SimpleKeyword.mechanic mk = .mechanic .horsemanship
    rw [horsemanship_beq_mechanicKeyword_iff]
    exact ⟨fun h => congrArg SimpleKeyword.mechanic h, fun h => SimpleKeyword.mechanic.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_horsemanship_iff (k : KeywordAbility) :
    (k == Keyword.horsemanship) = true ↔ k = Keyword.horsemanship := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .horsemanship) = true ↔
      KeywordAbility.simple sk = .simple (.mechanic .horsemanship)
    rw [simpleKeyword_beq_horsemanship_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem horsemanship_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.horsemanship == k) = true ↔ k = Keyword.horsemanship := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.mechanic .horsemanship == sk) = true ↔
      KeywordAbility.simple sk = .simple (.mechanic .horsemanship)
    rw [horsemanship_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_horsemanship_symm (k : KeywordAbility) :
    (Keyword.horsemanship == k) = (k == Keyword.horsemanship) :=
  Bool.eq_iff_iff.mpr ((horsemanship_beq_keyword_iff k).trans (keyword_beq_horsemanship_iff k).symm)

private theorem list_countHorsemanship_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.horsemanship then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.horsemanship then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.horsemanship) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_horsemanship_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) (.mechanic .horsemanship) =
      KeywordAbility.countSimple ks (.mechanic .horsemanship) +
        if (k == Keyword.horsemanship) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.horsemanship) = true
  · simp [Keyword.horsemanship] at hk ⊢
    simp [hk]
  · simp [Keyword.horsemanship] at hk ⊢
    simp [hk]

private theorem hasHorsemanship_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship ks = ks.toList.any (· == Keyword.horsemanship) := by
  unfold KeywordAbility.hasHorsemanship KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.horsemanship == x) =
      (fun x : KeywordAbility => x == Keyword.horsemanship) := by
    funext x
    exact keyword_beq_horsemanship_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem hasHorsemanship_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasHorsemanship (a.push k) =
      (KeywordAbility.hasHorsemanship a || (k == Keyword.horsemanship)) := by
  rw [hasHorsemanship_eq_any_list, hasHorsemanship_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem list_countHorsemanship_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.horsemanship) = false) :
    xs.foldl (fun n k => if k == Keyword.horsemanship then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_horsemanship_eq_zero_of_not_hasHorsemanship {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHorsemanship ks = false) :
    KeywordAbility.countSimple ks (.mechanic .horsemanship) = 0 := by
  rw [hasHorsemanship_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countHorsemanship_eq_zero_of_any_false h

private theorem list_countHorsemanship_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.horsemanship) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.horsemanship then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.horsemanship) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countHorsemanship_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.horsemanship) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_horsemanship_pos_of_hasHorsemanship {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHorsemanship ks = true) :
    0 < KeywordAbility.countSimple ks (.mechanic .horsemanship) := by
  rw [hasHorsemanship_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countHorsemanship_pos_of_any_true h

private theorem list_filter_countHorsemanship_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.horsemanship then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.horsemanship then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.horsemanship) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countHorsemanship_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.horsemanship) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countHorsemanship_foldl (rest.filter p) 1, list_countHorsemanship_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_horsemanship_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) (.mechanic .horsemanship) ≤
      KeywordAbility.countSimple ks (.mechanic .horsemanship) := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countHorsemanship_le ks.toList p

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

/-! ### 1. CR 702.31a — Evasion Ability AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.31a: Canonical Oracle text name of `MechanicKeyword.horsemanship`. -/
theorem horsemanship_oracleName : MechanicKeyword.horsemanship.oracleName = "horsemanship" := rfl

/-- CR 702.31a: `MechanicKeyword.horsemanship` belongs to `MechanicKeyword.all`. -/
theorem horsemanship_mem_all : MechanicKeyword.horsemanship ∈ MechanicKeyword.all := by
  simp [MechanicKeyword.all]

/-- CR 702.31a: `MechanicKeyword.ofName?` parses `"horsemanship"` to `some .horsemanship`. -/
theorem horsemanship_ofName? : MechanicKeyword.ofName? "horsemanship" = some .horsemanship := rfl

/-- CR 702.31c: Multiple instances of horsemanship on the same creature are redundant
(`MechanicKeyword.isCumulative = false`). -/
theorem horsemanship_not_cumulative : MechanicKeyword.horsemanship.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.31a: Canonical Oracle text name of `SimpleKeyword.mechanic .horsemanship`. -/
theorem horsemanship_oracleName :
    (SimpleKeyword.mechanic .horsemanship).oracleName = "horsemanship" := rfl

/-- CR 702.31a: `SimpleKeyword.mechanic .horsemanship` belongs to `SimpleKeyword.all`. -/
theorem horsemanship_mem_all : SimpleKeyword.mechanic .horsemanship ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all, MechanicKeyword.all]

/-- CR 702.31a: `SimpleKeyword.ofName?` parses `"horsemanship"` to
`some (.mechanic .horsemanship)`. -/
theorem horsemanship_ofName? :
    SimpleKeyword.ofName? "horsemanship" = some (.mechanic .horsemanship) := by
  unfold SimpleKeyword.ofName?
  have htr : "horsemanship".trimAscii.copy = "horsemanship" :=
    trimAscii_copy_eq_self_of_no_ws "horsemanship" (by decide)
  have hlow : "horsemanship".map Char.toLower = "horsemanship" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.31a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Horsemanship"` to
`some (.mechanic .horsemanship)`. -/
theorem horsemanship_ofName?_title :
    SimpleKeyword.ofName? "Horsemanship" = some (.mechanic .horsemanship) := by
  unfold SimpleKeyword.ofName?
  have htr : "Horsemanship".trimAscii.copy = "Horsemanship" :=
    trimAscii_copy_eq_self_of_no_ws "Horsemanship" (by decide)
  have hlow : "Horsemanship".map Char.toLower = "horsemanship" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.31c: Multiple instances of horsemanship on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem horsemanship_not_cumulative :
    (SimpleKeyword.mechanic .horsemanship).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.31a: Layer-3 text-changing effects leave `Keyword.horsemanship`
unchanged. -/
theorem applyTextChanges_horsemanship (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.horsemanship = Keyword.horsemanship := by
  change (if tcs.isEmpty then Keyword.horsemanship else _) = Keyword.horsemanship
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.31a: `KeywordAbility.ofSimpleName?` parses `"horsemanship"` to
`some Keyword.horsemanship`. -/
theorem ofSimpleName?_horsemanship :
    KeywordAbility.ofSimpleName? "horsemanship" = some Keyword.horsemanship := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "horsemanship".trimAscii.copy = "horsemanship" :=
    trimAscii_copy_eq_self_of_no_ws "horsemanship" (by decide)
  have hlow : "horsemanship".map Char.toLower = "horsemanship" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.horsemanship_ofName?]
  rfl

/-- CR 702.31a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Horsemanship"` to
`some Keyword.horsemanship`. -/
theorem ofSimpleName?_horsemanship_title :
    KeywordAbility.ofSimpleName? "Horsemanship" = some Keyword.horsemanship := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Horsemanship".trimAscii.copy = "Horsemanship" :=
    trimAscii_copy_eq_self_of_no_ws "Horsemanship" (by decide)
  have hlow : "Horsemanship".map Char.toLower = "horsemanship" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.horsemanship_ofName?]
  rfl

/-- CR 702.31a: `Keyword.horsemanship` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .horsemanship`. -/
theorem matchesTag_horsemanship_simple_iff (sk : SimpleKeyword) :
    Keyword.horsemanship.matchesTag (.simple sk) = true ↔ sk = .mechanic .horsemanship := by
  change (SimpleKeyword.mechanic .horsemanship == sk) = true ↔ sk = .mechanic .horsemanship
  exact horsemanship_beq_simpleKeyword_iff sk

/-- CR 702.31a: `Keyword.horsemanship` never matches any parameterized keyword tag. -/
theorem matchesTag_horsemanship_param (pt : ParamKeywordTag) :
    Keyword.horsemanship.matchesTag (.param pt) = false := rfl

/-- CR 702.31a: A keyword `kw` matches the horsemanship tag `.simple (.mechanic .horsemanship)` if
and only if `kw = Keyword.horsemanship`. -/
theorem matchesTag_eq_simple_horsemanship_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .horsemanship)) = true ↔ kw = Keyword.horsemanship := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .horsemanship) = true ↔
      KeywordAbility.simple sk = Keyword.horsemanship
    rw [simpleKeyword_beq_horsemanship_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.31a: `KeywordAbility.hasTag ks (.simple (.mechanic .horsemanship))` agrees with
`KeywordAbility.hasHorsemanship ks`. -/
theorem hasTag_horsemanship_eq_hasHorsemanship (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .horsemanship)) =
      KeywordAbility.hasHorsemanship ks := by
  unfold KeywordAbility.hasTag
  rw [← Array.any_toList, hasHorsemanship_eq_any_list]
  have hfn : (fun k : KeywordAbility => k.matchesTag (.simple (.mechanic .horsemanship))) =
      (fun k : KeywordAbility => k == Keyword.horsemanship) := by
    funext k
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_horsemanship_iff k).trans (keyword_beq_horsemanship_iff k).symm)
  exact congrArg (List.any ks.toList) hfn

/-- CR 702.31a: Horsemanship is a direct evasion ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_horsemanship_empty :
    KeywordAbility.expand Keyword.horsemanship = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.31a: Layer-3 text-changing effects neither add nor remove horsemanship
from any keyword array. -/
theorem hasHorsemanship_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasHorsemanship ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.horsemanship) =
        (k == Keyword.horsemanship) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.horsemanship) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasHorsemanship
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasHorsemanship ks
  split
  · rfl
  · rw [hasHorsemanship_eq_any_list, hasHorsemanship_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.horsemanship) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.horsemanship) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.31a: Layer-3 text-changing effects preserve the exact number of
horsemanship instances in any keyword array. -/
theorem countSimple_applyTextChanges_horsemanship (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .horsemanship) =
      KeywordAbility.countSimple ks (.mechanic .horsemanship) := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.horsemanship) =
        (k == Keyword.horsemanship) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.horsemanship) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      (.mechanic .horsemanship) =
    KeywordAbility.countSimple ks (.mechanic .horsemanship)
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.horsemanship) = true then n + 1 else n) =
        (if (k == Keyword.horsemanship) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.horsemanship) = true then n + 1 else n) =
        (fun n k => if (k == Keyword.horsemanship) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.31c — Redundancy & Deduplication of Multiple Horsemanship Instances -/

/-- CR 702.31c: Multiple instances of horsemanship on the same creature are redundant. -/
theorem horsemanship_not_cumulative : Keyword.horsemanship.isCumulative = false := rfl

/-- `KeywordAbility.hasHorsemanship ks = true` if and only if `Keyword.horsemanship ∈ ks`. -/
theorem hasHorsemanship_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship ks = true ↔ Keyword.horsemanship ∈ ks := by
  rw [hasHorsemanship_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_horsemanship_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.horsemanship, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks (.mechanic .horsemanship)` if and only if
`KeywordAbility.hasHorsemanship ks = true`. -/
theorem countSimple_horsemanship_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .horsemanship) ↔
      KeywordAbility.hasHorsemanship ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasHorsemanship ks with
    | true => rfl
    | false =>
      have hz := countSimple_horsemanship_eq_zero_of_not_hasHorsemanship h
      omega
  · exact countSimple_horsemanship_pos_of_hasHorsemanship

/-- CR 702.31c: Adding `Keyword.horsemanship` to a keyword array that already has horsemanship is a
no-op. -/
theorem add_horsemanship_of_hasHorsemanship {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHorsemanship ks = true) :
    KeywordAbility.add ks Keyword.horsemanship = ks := by
  unfold add
  have hcont : ks.contains Keyword.horsemanship = true := h
  simp [horsemanship_not_cumulative, hcont]

/-- Adding `Keyword.horsemanship` guarantees `hasHorsemanship = true`. -/
theorem add_horsemanship_hasHorsemanship (ks : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship (KeywordAbility.add ks Keyword.horsemanship) = true := by
  by_cases h : KeywordAbility.hasHorsemanship ks = true
  · rw [add_horsemanship_of_hasHorsemanship h]; exact h
  · have hfalse : ks.contains Keyword.horsemanship = false := Bool.eq_false_iff.mpr h
    rw [hasHorsemanship_iff_mem]
    unfold add
    simp only [horsemanship_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- CR 702.31c: Adding `Keyword.horsemanship` twice is identical to adding it once. -/
theorem add_horsemanship_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.horsemanship) Keyword.horsemanship =
      KeywordAbility.add ks Keyword.horsemanship :=
  add_horsemanship_of_hasHorsemanship (add_horsemanship_hasHorsemanship ks)

/-- Adding any keyword `k` yields `hasHorsemanship = true` iff `ks` already had horsemanship or
`k = Keyword.horsemanship`. -/
theorem add_hasHorsemanship_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasHorsemanship (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasHorsemanship ks = true ∨ k = Keyword.horsemanship := by
  rw [hasHorsemanship_iff_mem, hasHorsemanship_iff_mem]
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
      · exact (hasHorsemanship_iff_mem ks).mp hcont

/-- CR 702.31c: Merging two horsemanship instances deduplicates to a single instance. -/
theorem merge_horsemanship_dup :
    KeywordAbility.merge #[Keyword.horsemanship] #[Keyword.horsemanship] =
      #[Keyword.horsemanship] := by
  have hhm : KeywordAbility.hasHorsemanship #[Keyword.horsemanship] = true :=
    (hasHorsemanship_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_horsemanship_of_hasHorsemanship hhm]

/-- CR 702.31c: Merging `#[Keyword.horsemanship]` into an array that already has horsemanship is a
no-op. -/
theorem merge_horsemanship_of_hasHorsemanship {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHorsemanship ks = true) :
    KeywordAbility.merge ks #[Keyword.horsemanship] = ks := by
  unfold merge
  simp [add_horsemanship_of_hasHorsemanship h]

private theorem foldl_add_hasHorsemanship_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship (xs.foldl add a) = true ↔
      KeywordAbility.hasHorsemanship a = true ∨ Keyword.horsemanship ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasHorsemanship_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has horsemanship iff either input array has horsemanship. -/
theorem merge_hasHorsemanship_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasHorsemanship a = true ∨ KeywordAbility.hasHorsemanship b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasHorsemanship_iff, Array.mem_toList_iff,
    ← hasHorsemanship_iff_mem]

/-- CR 702.31c: Adding `Keyword.horsemanship` to an array with at most one horsemanship instance
produces exactly one horsemanship instance (never two). -/
theorem countSimple_add_horsemanship_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.horsemanship)
      (.mechanic .horsemanship) = 1 := by
  by_cases h : KeywordAbility.hasHorsemanship ks = true
  · rw [add_horsemanship_of_hasHorsemanship h]
    have hpos := countSimple_horsemanship_pos_of_hasHorsemanship h
    omega
  · have hfalse : KeywordAbility.hasHorsemanship ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_horsemanship_eq_zero_of_not_hasHorsemanship hfalse
    have hcont : ks.contains Keyword.horsemanship = false := hfalse
    unfold add
    simp only [horsemanship_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_horsemanship_push, hz]
    have hbeq : (Keyword.horsemanship == Keyword.horsemanship) = true := rfl
    simp [hbeq]

/-- CR 702.31c: Adding any keyword `k` to an array with at most one horsemanship instance preserves
`countSimple ... (.mechanic .horsemanship) ≤ 1`. -/
theorem countSimple_add_horsemanship_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .horsemanship) ≤ 1 := by
  by_cases hk : (k == Keyword.horsemanship) = true
  · have heq : k = Keyword.horsemanship := (keyword_beq_horsemanship_iff k).mp hk
    subst heq
    rw [countSimple_add_horsemanship_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_horsemanship_push]
      have hkF : (k == Keyword.horsemanship) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.31c: Merging any keyword array `b` (even containing repeated horsemanship entries) into
an array `a` with at most one horsemanship instance never exceeds one horsemanship instance. -/
theorem countSimple_merge_horsemanship_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .horsemanship) ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_horsemanship_le_one a k hle)

private theorem foldl_merge_hasHorsemanship_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship (xss.foldl merge acc) = true ↔
      KeywordAbility.hasHorsemanship acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasHorsemanship ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasHorsemanship_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hhm⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hhm⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hhm⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hhm)
      · exact Or.inr ⟨ys, hys, hhm⟩

/-- `KeywordAbility.mergeAll kss` has horsemanship iff some input array in `kss` has
horsemanship. -/
theorem mergeAll_hasHorsemanship_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasHorsemanship (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasHorsemanship ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasHorsemanship_iff]
  have hempty : KeywordAbility.hasHorsemanship #[] = false := by
    simp [KeywordAbility.hasHorsemanship, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.31c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.horsemanship` instance, regardless of how many horsemanship entries appear across
`kss`. -/
theorem countSimple_mergeAll_horsemanship_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .horsemanship) ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc (.mechanic .horsemanship) ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) (.mechanic .horsemanship) ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_horsemanship_le_one acc ks hacc)

end KeywordAbility

/-! ### 3. CR 113.7a — LKI `EventObject` Consistency & `viewHasKeywordWith` -/

namespace EventObject

/-- CR 113.7a / 702.31a: `EventObject.hasSimpleKeyword o (.mechanic .horsemanship)` agrees with
`KeywordAbility.hasHorsemanship o.keywords`. -/
theorem hasSimpleKeyword_horsemanship_eq_hasHorsemanship (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .horsemanship) = KeywordAbility.hasHorsemanship o.keywords := rfl

/-- CR 113.7a / 702.31a: `o.hasSimpleKeyword (.mechanic .horsemanship) = true` iff
`Keyword.horsemanship ∈ o.keywords`. -/
theorem hasSimpleKeyword_horsemanship_iff_mem (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .horsemanship) = true ↔ Keyword.horsemanship ∈ o.keywords :=
  KeywordAbility.hasHorsemanship_iff_mem o.keywords

/-- CR 113.7a / 702.31a: Reconstructing a `CardDef` from an `EventObject` with `printed = none`
preserves horsemanship (neither changeling merging nor toxic injection adds or removes
horsemanship). -/
theorem hasSimpleKeyword_horsemanship_toCardDef_none (o : EventObject) (hpr : o.printed = none) :
    o.toCardDef.hasSimpleKeyword (.mechanic .horsemanship) =
      o.hasSimpleKeyword (.mechanic .horsemanship) := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasHorsemanship (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasHorsemanship kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasHorsemanship_push]
      change (KeywordAbility.hasHorsemanship kws || false) = KeywordAbility.hasHorsemanship kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasHorsemanship
      (if o.changeling = true then KeywordAbility.merge o.keywords #[Keyword.changeling]
       else o.keywords) = KeywordAbility.hasHorsemanship o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasHorsemanship_iff]
      have hne : KeywordAbility.hasHorsemanship #[Keyword.changeling] = false := by
        rw [hasHorsemanship_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasHorsemanship o.toCardDef.keywords =
    KeywordAbility.hasHorsemanship o.keywords
  unfold EventObject.toCardDef
  simp only [hpr]
  rw [htoxic, hch]

/-- CR 113.7a / 702.31a: Reconstructing a `CardDef` from an `EventObject` with `printed = some c`
yields `c.hasSimpleKeyword (.mechanic .horsemanship)`. -/
theorem hasSimpleKeyword_horsemanship_toCardDef_some (o : EventObject) (c : CardDef)
    (hpr : o.printed = some c) :
    o.toCardDef.hasSimpleKeyword (.mechanic .horsemanship) =
      c.hasSimpleKeyword (.mechanic .horsemanship) := by
  unfold EventObject.toCardDef
  simp [hpr]

end EventObject

/-! ### 4. CR 122.1b — No Horsemanship Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.horsemanship`. -/
theorem grantedKeyword?_ne_horsemanship (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.horsemanship := by
  cases k <;> simp [grantedKeyword?, Keyword.horsemanship]

end CounterKind

namespace EvalExpr

/-- CR 113.7a / 702.31a: Evaluating an `ObjectPred.hasKeyword` horsemanship test against any LKI
`EventObject` view agrees with `KeywordAbility.hasHorsemanship eo.keywords`. -/
theorem viewHasKeywordWith_lki_horsemanship (ops : CharacteristicOps) (g : Game)
    (eo : EventObject) :
    viewHasKeywordWith ops g (.lki eo) (.simple (.mechanic .horsemanship)) =
      KeywordAbility.hasHorsemanship eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_horsemanship_eq_hasHorsemanship]
  cases KeywordAbility.hasHorsemanship eo.keywords <;> rfl

/-- CR 113.7a / 702.31a: Evaluating an `ObjectPred.hasKeyword` horsemanship test against any live
LKI-snapshot `GameObject` view (`o.isLkiSnapshot = true`) agrees with
`KeywordAbility.hasHorsemanship o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_horsemanship (ops : CharacteristicOps) (g : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops g (.live o) (.simple (.mechanic .horsemanship)) =
      KeywordAbility.hasHorsemanship o.printed.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  simp only [hlki, ↓reduceIte]
  unfold Game.staticLkiHasKeyword
  rw [KeywordAbility.hasTag_horsemanship_eq_hasHorsemanship]
  cases KeywordAbility.hasHorsemanship o.printed.keywords <;> rfl

end EvalExpr

namespace Game

/-- CR 113.7a / 702.31a: `staticLkiHasKeyword` for the horsemanship tag agrees with
`KeywordAbility.hasHorsemanship` on the LKI snapshot's frozen keywords. -/
theorem staticLkiHasKeyword_horsemanship (o : GameObject) :
    staticLkiHasKeyword o (.simple (.mechanic .horsemanship)) =
      KeywordAbility.hasHorsemanship o.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_horsemanship_eq_hasHorsemanship]
  cases KeywordAbility.hasHorsemanship o.printed.keywords <;> rfl

private theorem foldl_keywordCounters_hasHorsemanship_false (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (hnone : ∀ p ∈ entries, p.2 ≠ Keyword.horsemanship)
    (hacc : KeywordAbility.hasHorsemanship acc = false) :
    KeywordAbility.hasHorsemanship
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
    have hrest : ∀ q ∈ rest, q.2 ≠ Keyword.horsemanship :=
      fun q hq => hnone q (List.mem_cons_of_mem _ hq)
    have hkw : kw ≠ Keyword.horsemanship := hnone (k, kw) List.mem_cons_self
    simp only [List.foldl_cons]
    apply ih _ hrest
    split
    · apply Bool.eq_false_iff.mpr
      intro hmem
      rw [KeywordAbility.merge_hasHorsemanship_iff] at hmem
      rcases hmem with haccT | hkwArr
      · exact Bool.noConfusion (hacc.symm.trans haccT)
      · rw [KeywordAbility.hasHorsemanship_iff_mem] at hkwArr
        split at hkwArr
        · exact hkw (Array.eq_of_mem_replicate hkwArr).symm
        · rw [← Array.mem_toList_iff] at hkwArr
          simp only [List.mem_singleton] at hkwArr
          exact hkw hkwArr.symm
    · exact hacc

/-- CR 122.1b / 702.31a: Keyword counters on `o` never grant `Keyword.horsemanship`. -/
theorem keywordCounterAbilities_hasHorsemanship_false (o : GameObject) :
    KeywordAbility.hasHorsemanship (keywordCounterAbilities o) = false := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.hasHorsemanship, KeywordAbility.hasSimple]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnone : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.horsemanship := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp [hgk] at hmap
        subst hmap
        intro heq
        exact CounterKind.grantedKeyword?_ne_horsemanship k (hgk.trans (congrArg some heq))
    exact foldl_keywordCounters_hasHorsemanship_false o CounterKind.keywordCounters.toList #[]
      hnone (by simp [KeywordAbility.hasHorsemanship, KeywordAbility.hasSimple])

/-- CR 122.1b / 702.31c: `keywordCounterAbilities o` always contains zero `Keyword.horsemanship`
instances. -/
theorem keywordCounterAbilities_horsemanship_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .horsemanship) = 0 :=
  countSimple_horsemanship_eq_zero_of_not_hasHorsemanship
    (keywordCounterAbilities_hasHorsemanship_false o)

/-! ### 5. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Zone Scope, LKI, Face-Down, Snapshot & Layer 6 -/

/-- CR 113.6 / 702.31a / 702.178b: Horsemanship functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_horsemanship (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.horsemanship = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.31a: Any multiplicity of `Keyword.horsemanship` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_horsemanship_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.horsemanship) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepHorsemanship (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem resolveProtStepHorsemanship_hasHorsemanship (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasHorsemanship
      (resolveProtStepHorsemanship src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasHorsemanship acc || (k == Keyword.horsemanship)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasHorsemanship
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasHorsemanship a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasHorsemanship_push]
        change (KeywordAbility.hasHorsemanship a || false) = KeywordAbility.hasHorsemanship a
        exact Bool.or_false _
  unfold resolveProtStepHorsemanship
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.horsemanship) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasHorsemanship_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasHorsemanship_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasHorsemanship_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasHorsemanship_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.horsemanship) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasHorsemanship_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasHorsemanship_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasHorsemanship_push]; exact Bool.or_false _
  | _ => exact hasHorsemanship_push acc _

private theorem resolveProtectionKeywords_foldl_hasHorsemanship (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship
      (ks.foldl (resolveProtStepHorsemanship src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasHorsemanship acc || ks.any (· == Keyword.horsemanship)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepHorsemanship_hasHorsemanship, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.horsemanship`. -/
theorem resolveProtectionKeywords_hasHorsemanship (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasHorsemanship (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasHorsemanship ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepHorsemanship src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasHorsemanship, hasHorsemanship_eq_any_list ks]
  have hempty : KeywordAbility.hasHorsemanship #[] = false := by
    simp [KeywordAbility.hasHorsemanship, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepHorsemanship_countSimple_horsemanship (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
      (resolveProtStepHorsemanship src cmdId? dropUnchosen acc k) (.mechanic .horsemanship) =
      KeywordAbility.countSimple acc (.mechanic .horsemanship) +
        if (k == Keyword.horsemanship) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        (.mechanic .horsemanship) =
        KeywordAbility.countSimple a (.mechanic .horsemanship) := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_horsemanship_push]
        change KeywordAbility.countSimple a (.mechanic .horsemanship) +
          (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepHorsemanship
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.horsemanship) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_horsemanship_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_horsemanship_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_horsemanship_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_horsemanship_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.horsemanship) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_horsemanship_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_horsemanship_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_horsemanship_push]; exact Nat.add_zero _
  | _ => exact countSimple_horsemanship_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_horsemanship (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
      (ks.foldl (resolveProtStepHorsemanship src cmdId? dropUnchosen) acc)
      (.mechanic .horsemanship) =
      KeywordAbility.countSimple acc (.mechanic .horsemanship) +
        ks.foldl (fun n k => if k == Keyword.horsemanship then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepHorsemanship_countSimple_horsemanship]
    by_cases hk : (k == Keyword.horsemanship) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countHorsemanship_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.horsemanship`. -/
theorem resolveProtectionKeywords_countSimple_horsemanship (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
      (.mechanic .horsemanship) =
      KeywordAbility.countSimple ks (.mechanic .horsemanship) := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepHorsemanship src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_horsemanship]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.31a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the snapshot's
recorded horsemanship status. -/
theorem baseKeywordsWithCounters_lki_hasHorsemanship (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasHorsemanship (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasHorsemanship o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasHorsemanship o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.31a: A face-down masked non-LKI object has no horsemanship in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
horsemanship). -/
theorem baseKeywordsWithCounters_faceDown_hasHorsemanship (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasHorsemanship (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasHorsemanship_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.31a: A face-up non-LKI object has horsemanship in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has horsemanship (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasHorsemanship (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasHorsemanship (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasHorsemanship (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasHorsemanship_iff, resolveProtectionKeywords_hasHorsemanship,
    keywordCounterAbilities_hasHorsemanship_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasHorsemanship_applyTextChanges, or_false]

/-- CR 113.7a / 702.31a: On an LKI snapshot, `Game.hasHorsemanship` evaluates directly to
`KeywordAbility.hasHorsemanship o.printed.keywords`. -/
theorem hasHorsemanship_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasHorsemanship o = KeywordAbility.hasHorsemanship o.printed.keywords := by
  unfold hasHorsemanship hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasHorsemanship o o.printed.keywords false

/-- CR 113.7a / 702.31a: Reconstructing an `EventObject` snapshot via
`lkiEventObjectAsGameObject` preserves horsemanship in `Game.hasHorsemanship`. -/
theorem hasHorsemanship_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasHorsemanship (lkiEventObjectAsGameObject eo prepared) =
      eo.hasSimpleKeyword (.mechanic .horsemanship) := by
  rw [hasHorsemanship_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasHorsemanship (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasHorsemanship kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasHorsemanship_push]
      change (KeywordAbility.hasHorsemanship kws || false) = KeywordAbility.hasHorsemanship kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasHorsemanship
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasHorsemanship eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasHorsemanship_iff]
      have hne : KeywordAbility.hasHorsemanship #[Keyword.changeling] = false := by
        rw [hasHorsemanship_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasHorsemanship (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasHorsemanship eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 613.1f / 702.31a: `"loses all abilities"` (`AbilityRemoval.all`) removes horsemanship. -/
theorem applyLayer6Removal_all_hasHorsemanship (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasHorsemanship (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasHorsemanship, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.31a: `"loses indestructible"` leaves horsemanship untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasHorsemanship (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasHorsemanship
      (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasHorsemanship st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasHorsemanship_iff_mem, KeywordAbility.hasHorsemanship_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.31a: `"loses [keywords]"` removes horsemanship when
`Keyword.horsemanship ∈ ks`. -/
theorem applyLayer6Removal_loseHorsemanship_hasHorsemanship (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.horsemanship ∈ ks) :
    KeywordAbility.hasHorsemanship
      (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hhm
  rw [KeywordAbility.hasHorsemanship_iff_mem, Array.mem_filter] at hhm
  rcases hhm with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.horsemanship (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.31a: `"loses [keywords]"` leaves horsemanship untouched when
`Keyword.horsemanship ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_horsemanship (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.horsemanship ∉ ks) :
    KeywordAbility.hasHorsemanship
      (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasHorsemanship st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasHorsemanship_iff_mem, KeywordAbility.hasHorsemanship_iff_mem,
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
        have hsk : sk = .mechanic .horsemanship := (simpleKeyword_beq_horsemanship_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.31c: Layer-6 ability removals never increase the count of horsemanship
instances. -/
theorem applyLayer6Removal_countSimple_horsemanship_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw
      (.mechanic .horsemanship) ≤
      KeywordAbility.countSimple st.kw (.mechanic .horsemanship) := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_horsemanship_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_horsemanship_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] (.mechanic .horsemanship) ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.31a: Any Layer-6 entry whose `addKw` contains horsemanship grants horsemanship
to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasHorsemanship_of_addHorsemanship (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasHorsemanship e.addKw = true) :
    KeywordAbility.hasHorsemanship (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasHorsemanship_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasHorsemanship_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasHorsemanship_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.31c: Applying any Layer-6 entry preserves the single-instance horsemanship
bound `countSimple ... (.mechanic .horsemanship) ≤ 1`. -/
theorem applyLayer6Entry_countSimple_horsemanship_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw
      (.mechanic .horsemanship) ≤ 1 := by
  have hbase : KeywordAbility.countSimple
      (applyLayer6Removal trackKw isOnBf e.rem cur).kw (.mechanic .horsemanship) ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_horsemanship_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_horsemanship_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_horsemanship_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_horsemanship_le_one _ _ hbase

/-- CR 613.1f / 702.31a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasHorsemanship`. -/
theorem evalLayer6Fast_hasHorsemanship_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasHorsemanship (g.evalLayer6Fast o).kw =
      KeywordAbility.hasHorsemanship (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasHorsemanship (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed horsemanship. -/
theorem mkLayer6InitState_masked_hasHorsemanship (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasHorsemanship
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasHorsemanship, KeywordAbility.hasSimple]

/-- CR 613.1a,c,f / 702.31a: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasHorsemanship bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasHorsemanship (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasHorsemanship
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasHorsemanship bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasHorsemanship]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasHorsemanship_applyTextChanges]

/-- CR 613.1f / 702.31c: `mkLayer6InitState` produces at most as many horsemanship instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_horsemanship_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw (.mechanic .horsemanship) ≤
      KeywordAbility.countSimple bc.keywords (.mechanic .horsemanship) := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_horsemanship]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_horsemanship]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.31c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of horsemanship instances. -/
theorem finalizeLayer6State_countSimple_horsemanship_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      (.mechanic .horsemanship) ≤
      KeywordAbility.countSimple st.kw (.mechanic .horsemanship) := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_horsemanship_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_horsemanship_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_horsemanship_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.31c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... (.mechanic .horsemanship) ≤ 1` across arbitrary numbers of grants,
counters, and removals. -/
theorem evalLayer6Loop_countSimple_horsemanship_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .horsemanship) ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_horsemanship_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.31c: `runLayer6Entries` preserves
`countSimple ... (.mechanic .horsemanship) ≤ 1` whenever `initState` has at most one horsemanship
instance and `finalize` does not increase horsemanship count. -/
theorem runLayer6Entries_countSimple_horsemanship_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .horsemanship) ≤
      KeywordAbility.countSimple s.kw (.mechanic .horsemanship))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .horsemanship) ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_horsemanship_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_horsemanship_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.31c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
horsemanship instance on any object whose base card (or LKI snapshot) has at most one printed
horsemanship instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous
effects in `g`. -/
theorem evalLayer6Aux_countSimple_horsemanship_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .horsemanship) ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw (.mechanic .horsemanship) ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_horsemanship]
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
      apply runLayer6Entries_countSimple_horsemanship_le_one
      · intro s
        exact finalizeLayer6State_countSimple_horsemanship_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_horsemanship_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.31c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.horsemanship`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed horsemanship instance
(`hle`). -/
theorem evalLayer6Fast_horsemanship_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw (.mechanic .horsemanship) ≤ 1 :=
  evalLayer6Aux_countSimple_horsemanship_le_one g false .full 2 o hle

/-- CR 702.31c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.horsemanship` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed horsemanship instance
(`hle`). -/
theorem evalLayer6_horsemanship_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw (.mechanic .horsemanship) ≤ 1 :=
  evalLayer6Aux_countSimple_horsemanship_le_one g true .full 2 o hle

/-- CR 702.31c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.horsemanship`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed horsemanship instance
(`hle`). -/
theorem currentKeywords_horsemanship_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .horsemanship) ≤ 1 :=
  evalLayer6Aux_countSimple_horsemanship_le_one g false .keywords 2 o hle

/-- CR 702.31c / 613.1f: Exact horsemanship-instance count in `Game.currentKeywords g o` (`1` if
`g.hasHorsemanship o = true` and `0` if `g.hasHorsemanship o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed horsemanship instance (`hle`). -/
theorem currentKeywords_horsemanship_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .horsemanship) =
      if g.hasHorsemanship o then 1 else 0 := by
  have hbound := currentKeywords_horsemanship_count_le_one g o hle
  cases hhm : g.hasHorsemanship o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .horsemanship) :=
      (KeywordAbility.countSimple_horsemanship_pos_iff _).mpr hhm
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_horsemanship_eq_zero_of_not_hasHorsemanship hhm

/-- CR 113.7a / 613.1f / 702.31a: `Game.snapshot g o` records the exact Layer-6 horsemanship status
of `o` from `g.evalLayer6Fast o`. -/
theorem snapshot_hasHorsemanship_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .horsemanship) =
      KeywordAbility.hasHorsemanship (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.31a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on `EventObject.hasSimpleKeyword (.mechanic .horsemanship)`. -/
theorem snapshot_hasHorsemanship_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .horsemanship) =
      KeywordAbility.hasHorsemanship (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasHorsemanship_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.31a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` yields the exact Layer-6 horsemanship status from
`g.evalLayer6 o`. -/
theorem hasHorsemanship_lkiEventObjectAsGameObject_snapshot (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    g.hasHorsemanship (lkiEventObjectAsGameObject (g.snapshot o) prepared) =
      KeywordAbility.hasHorsemanship (g.evalLayer6 o).kw :=
  (hasHorsemanship_lkiEventObjectAsGameObject g (g.snapshot o) prepared).trans
    (snapshot_hasHorsemanship_eq_evalLayer6 g o)

/-! ### 6. CR 702.31b, CR 506.3 & CR 509.1b — Combat Blocking Evasion (`Game.canBlock`) -/

/-- CR 702.31b / 509.1b: A creature with horsemanship can't be blocked by a creature without
horsemanship. -/
theorem canBlock_false_of_horsemanship_without (g : Game) (blocker attacker : GameObject)
    (hatk : g.hasHorsemanship attacker = true)
    (hblk : g.hasHorsemanship blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hblk]

/-- CR 702.31b / 509.1b (necessity): Every legal blocker of an attacking creature with horsemanship
under `Game.canBlock` must have horsemanship. -/
theorem canBlock_horsemanship_requires_horsemanship (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasHorsemanship attacker = true) :
    g.hasHorsemanship blocker = true := by
  cases hblk : g.hasHorsemanship blocker with
  | true => rfl
  | false =>
    exact absurd
      ((canBlock_false_of_horsemanship_without g blocker attacker hatk hblk) ▸ h)
      Bool.noConfusion

/-- CR 506.3 / 509.1b / 702.31b (full necessity): Every legal blocker of an attacking creature with
horsemanship under `Game.canBlock` is a creature (CR 506.3) with horsemanship
(CR 702.31b / 509.1b). (Other `Game.canBlock` checks — such as battlefield presence, defending-team
control, untapped/unblocked status, and other evasion/blocking restrictions — still apply.) -/
theorem canBlock_horsemanship_requires_creature_and_horsemanship (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasHorsemanship attacker = true) :
    g.isCreature blocker = true ∧ g.hasHorsemanship blocker = true := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  exact ⟨hcr, canBlock_horsemanship_requires_horsemanship g blocker attacker h hatk⟩

/-- CR 702.31b (exact conjunct characterization): The horsemanship evasion conjunct in
`Game.canBlock` holds if and only if whenever `attacker` has horsemanship, `blocker` has
horsemanship. (This characterizes only the CR 702.31b horsemanship evasion conjunct; other
`Game.canBlock` checks and blocking restrictions/evasions still apply.) -/
theorem canBlock_horsemanship_clause_iff (g : Game) (blocker attacker : GameObject) :
    (!g.hasHorsemanship attacker || g.hasHorsemanship blocker) = true ↔
      (g.hasHorsemanship attacker = true → g.hasHorsemanship blocker = true) := by
  cases g.hasHorsemanship attacker <;>
    cases g.hasHorsemanship blocker <;>
    decide

/-- CR 702.31b (vacuous case / asymmetry): Unlike shadow (CR 702.28b), horsemanship is
one-directional — when `attacker` does not have horsemanship, the CR 702.31b horsemanship evasion
conjunct in `Game.canBlock` holds vacuously regardless of whether `blocker` has horsemanship (so a
blocker's own horsemanship imposes no restriction in this conjunct). (Other `Game.canBlock` checks
and blocking restrictions/evasions still apply.) -/
theorem canBlock_horsemanship_clause_of_no_attacker_horsemanship (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasHorsemanship attacker = false) :
    (!g.hasHorsemanship attacker || g.hasHorsemanship blocker) = true := by
  simp [hatk]

/-- CR 702.31b (second sentence — "A creature with horsemanship can block a creature with or
without horsemanship"): Any blocker with horsemanship satisfies the horsemanship evasion conjunct
in `Game.canBlock` regardless of whether `attacker` has horsemanship. (Other `Game.canBlock` checks
and blocking restrictions/evasions — such as flying, shadow, fear, intimidate, skulk, landwalk, and
protection — still apply.) -/
theorem canBlock_horsemanship_clause_of_horsemanship_blocker (g : Game)
    (blocker attacker : GameObject)
    (hblk : g.hasHorsemanship blocker = true) :
    (!g.hasHorsemanship attacker || g.hasHorsemanship blocker) = true := by
  simp [hblk]

end Game
end Mtg.Engine
