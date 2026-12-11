import Mtg.Engine.Game.Activation
import Mtg.Engine.Proofs.LayersLayer6

/-!
# CR 702.10 Haste Rule Proofs (`Mtg.Engine.Proofs.RulesHaste`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 702.10
(Haste)** and its interactions with CR 101.2, CR 107.5–6, CR 113.6, CR 113.7a,
CR 122.1b, CR 302.6, CR 305.7, CR 506.3, CR 508.1a, CR 509.1b, CR 602.5a, CR 605.3,
CR 609.4, CR 612.2 / 613.1c, CR 613.1a/f, and CR 708.2a:

- **CR 702.10a** (static ability AST / canonical name / `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?` / tag matching / direct empty
  `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance / `EventObject.hasSimpleKeyword ... .haste` LKI consistency)
- **CR 702.10d** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .haste ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_haste_count_le_one` / `currentKeywords_haste_count`
  whenever the base card or LKI snapshot has at most one printed haste
  instance)
- **CR 122.1b** (haste keyword counters: `CounterKind.haste.oracleName`,
  `CounterKind.haste.grantedKeyword?`, `CounterKind.grantedKeyword?_eq_haste_iff`,
  `CounterKind.haste_mem_keywordCounters`,
  `keywordCounterAbilities_hasHaste_iff`, and single-instance deduplication
  across arbitrary positive haste-counter counts in
  `keywordCounterAbilities_haste_count`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a** (battlefield-only
  zone scope in `keywordFunctionsInZone`, `resolveProtectionKeywords` and
  `baseKeywordsWithCounters` characterizations for LKI snapshots, face-down
  permanents, and face-up permanents, `hasHaste_lkiSnapshot`,
  `mkLayer6InitState` masked/count bounds, `applyLayer6Removal` /
  `applyLayer6Entry` / `finalizeLayer6State` / `evalLayer6Loop` /
  `runLayer6Entries` / `evalLayer6Aux` haste semantics and `countSimple ≤ 1`
  preservation, and `evalLayer6Fast` vs. `evalLayer6` agreement)
- **CR 302.6 / CR 702.10b–c** (summoning sickness in
  `Game.hasSummoningSickness`: exact four-conjunct characterization, haste
  bypass `hasSummoningSickness_false_of_hasHaste`, non-creature and non-sick
  exemptions, and `clearSummoningSickFor` clearing `summoningSick` for the
  active team at turn start)
- **CR 702.10b / CR 302.6 / CR 506.3 / CR 508.1a** (attacking legality in
  `Game.canAttack`: summoning-sick creatures without haste cannot attack,
  legal attacking with `summoningSick = true` requires `hasHaste = true`, and
  exact summoning-sickness conjunct characterization)
- **CR 509.1b** (continuous blocking restriction referencing haste in
  `Game.canBlock`: `cantBeBlockedExceptByHasteUntilEot` rejects blockers
  without haste)
- **CR 702.10c / CR 302.6 / CR 602.5a / CR 605.3 / CR 609.4 / CR 107.6**
  (`{T}` tap-cost activated abilities and `{T}` mana abilities in
  `Game.canTapForPlainMana`, `Game.manaSources`, `Game.tapChoicesForSource`,
  `Game.validateActivation`, `Game.canActivate`, `Game.activateAbility`, and
  `Game.activatesAsThoughHaste`: summoning-sick creatures without haste and
  without a CR 609.4 `"activate abilities as though they had haste"` override
  cannot tap for `{T}` mana abilities or activate non-mana `{T}` abilities,
  while haste clears the summoning-sickness guard across all `{T}` activation
  and mana-source queries; non-`{T}` abilities and noncreature permanents are
  unaffected. Note that activated-ability `{Q}` untap-symbol costs from CR
  702.10c / 302.6 are unmodeled in `Activation.lean` per CR 107.6, explicitly
  witnessed by `validateActivation_not_ok_of_untap`, `canActivate_false_of_untap`,
  and `activateAbility_not_ok_of_untap`).
-/

namespace Mtg.Engine

/-! ### Private `BEq`, Array & `Except` Helpers for `Keyword.haste` -/

private theorem simpleKeyword_beq_haste_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.haste) = true ↔ sk = .haste := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem haste_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.haste == sk) = true ↔ sk = .haste := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_haste_iff (k : KeywordAbility) :
    (k == Keyword.haste) = true ↔ k = Keyword.haste := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.haste) = true ↔
      KeywordAbility.simple sk = .simple .haste
    rw [simpleKeyword_beq_haste_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem haste_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.haste == k) = true ↔ k = Keyword.haste := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.haste == sk) = true ↔
      KeywordAbility.simple sk = .simple .haste
    rw [haste_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_haste_symm (k : KeywordAbility) :
    (Keyword.haste == k) = (k == Keyword.haste) :=
  Bool.eq_iff_iff.mpr ((haste_beq_keyword_iff k).trans (keyword_beq_haste_iff k).symm)

private theorem list_countHaste_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.haste then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.haste then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.haste) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_haste_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .haste =
      KeywordAbility.countSimple ks .haste +
        if (k == Keyword.haste) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.haste) = true
  · simp [Keyword.haste] at hk ⊢
    simp [hk]
  · simp [Keyword.haste] at hk ⊢
    simp [hk]

private theorem hasHaste_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasHaste ks = ks.toList.any (· == Keyword.haste) := by
  unfold KeywordAbility.hasHaste KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.haste == x) =
      (fun x : KeywordAbility => x == Keyword.haste) := by
    funext x
    exact keyword_beq_haste_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countHaste_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.haste) = false) :
    xs.foldl (fun n k => if k == Keyword.haste then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_haste_eq_zero_of_not_hasHaste {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHaste ks = false) :
    KeywordAbility.countSimple ks .haste = 0 := by
  rw [hasHaste_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countHaste_eq_zero_of_any_false h

private theorem list_countHaste_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.haste) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.haste then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.haste) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countHaste_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.haste) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_haste_pos_of_hasHaste {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHaste ks = true) :
    0 < KeywordAbility.countSimple ks .haste := by
  rw [hasHaste_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countHaste_pos_of_any_true h

private theorem list_filter_countHaste_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.haste then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.haste then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.haste) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countHaste_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.haste) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countHaste_foldl (rest.filter p) 1, list_countHaste_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_haste_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .haste ≤
      KeywordAbility.countSimple ks .haste := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countHaste_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_haste (s : String)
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

private theorem zone_beq_battlefield_false_of_ne {z : Zone} (hne : z ≠ .battlefield) :
    (z == Zone.battlefield) = false := by
  cases z with
  | battlefield => exact absurd rfl hne
  | _ => rfl

private theorem except_bind_isOk_false_of_cont_haste {ε α β : Type}
    (x : Except ε α) (f : α → Except ε β)
    (hf : ∀ a, (f a).isOk = false) :
    (x >>= f).isOk = false := by
  cases x with
  | error _ => rfl
  | ok a => exact hf a

private theorem except_ite_isOk_false_haste {ε β : Type}
    (c : Bool) (t e : Except ε β)
    (ht : t.isOk = false) (he : e.isOk = false) :
    (if c = true then t else e).isOk = false := by
  cases c with
  | true => exact ht
  | false => exact he

private theorem except_throw_bind_isOk_false_haste {ε α β : Type}
    (msg : ε) (f : α → Except ε β) :
    ((throw msg : Except ε α) >>= f).isOk = false := rfl

private theorem except_bind_isOk_false_of_first_haste {ε α β : Type}
    (x : Except ε α) (f : α → Except ε β)
    (hx : x.isOk = false) :
    (x >>= f).isOk = false := by
  cases x with
  | error _ => rfl
  | ok _ => exact Bool.noConfusion hx

/-! ### 1. CR 702.10a — Static Ability AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.10a: Canonical Oracle text name of `SimpleKeyword.haste`. -/
theorem haste_oracleName : SimpleKeyword.haste.oracleName = "haste" := rfl

/-- CR 702.10a: `SimpleKeyword.haste` belongs to `SimpleKeyword.all`. -/
theorem haste_mem_all : SimpleKeyword.haste ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.10a: `SimpleKeyword.ofName?` parses `"haste"` to `some .haste`. -/
theorem haste_ofName? : SimpleKeyword.ofName? "haste" = some .haste := by
  unfold SimpleKeyword.ofName?
  have htr : "haste".trimAscii.copy = "haste" :=
    trimAscii_copy_eq_self_of_no_ws_haste "haste" (by decide)
  have hlow : "haste".map Char.toLower = "haste" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.10a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Haste"` to
`some .haste`. -/
theorem haste_ofName?_title : SimpleKeyword.ofName? "Haste" = some .haste := by
  unfold SimpleKeyword.ofName?
  have htr : "Haste".trimAscii.copy = "Haste" :=
    trimAscii_copy_eq_self_of_no_ws_haste "Haste" (by decide)
  have hlow : "Haste".map Char.toLower = "haste" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.10d: Multiple instances of haste on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem haste_not_cumulative : SimpleKeyword.haste.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.10a: Layer-3 text-changing effects leave `Keyword.haste`
unchanged. -/
theorem applyTextChanges_haste (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.haste = Keyword.haste := by
  change (if tcs.isEmpty then Keyword.haste else _) = Keyword.haste
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.10a: `KeywordAbility.ofSimpleName?` parses `"haste"` to `some Keyword.haste`. -/
theorem ofSimpleName?_haste :
    KeywordAbility.ofSimpleName? "haste" = some Keyword.haste := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "haste".trimAscii.copy = "haste" :=
    trimAscii_copy_eq_self_of_no_ws_haste "haste" (by decide)
  have hlow : "haste".map Char.toLower = "haste" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.haste_ofName?]
  rfl

/-- CR 702.10a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Haste"` to
`some Keyword.haste`. -/
theorem ofSimpleName?_haste_title :
    KeywordAbility.ofSimpleName? "Haste" = some Keyword.haste := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Haste".trimAscii.copy = "Haste" :=
    trimAscii_copy_eq_self_of_no_ws_haste "Haste" (by decide)
  have hlow : "Haste".map Char.toLower = "haste" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.haste_ofName?]
  rfl

/-- CR 702.10a: `Keyword.haste` matches the simple keyword tag `.simple sk` if and only if
`sk = .haste`. -/
theorem matchesTag_haste_simple_iff (sk : SimpleKeyword) :
    Keyword.haste.matchesTag (.simple sk) = true ↔ sk = .haste := by
  change (SimpleKeyword.haste == sk) = true ↔ sk = .haste
  exact haste_beq_simpleKeyword_iff sk

/-- CR 702.10a: `Keyword.haste` never matches any parameterized keyword tag. -/
theorem matchesTag_haste_param (pt : ParamKeywordTag) :
    Keyword.haste.matchesTag (.param pt) = false := rfl

/-- CR 702.10a: Haste is a direct static ability with an empty `KeywordAbility.expand`
(no expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_haste_empty :
    KeywordAbility.expand Keyword.haste = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.10a: Layer-3 text-changing effects neither add nor remove haste
from any keyword array. -/
theorem hasHaste_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasHaste (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasHaste ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.haste) = (k == Keyword.haste) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.haste) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasHaste
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasHaste ks
  split
  · rfl
  · rw [hasHaste_eq_any_list, hasHaste_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.haste) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.haste) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.10a: Layer-3 text-changing effects preserve the exact number of
haste instances in any keyword array. -/
theorem countSimple_applyTextChanges_haste (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .haste =
      KeywordAbility.countSimple ks .haste := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.haste) = (k == Keyword.haste) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.haste) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .haste =
    KeywordAbility.countSimple ks .haste
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.haste) = true then n + 1 else n) =
        (if (k == Keyword.haste) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k => if (HasTextChange.applyTextChanges tcs k == Keyword.haste) = true then n + 1 else n) =
        (fun n k => if (k == Keyword.haste) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.10d — Redundancy & Deduplication of Multiple Haste Instances -/

/-- CR 702.10d: Multiple instances of haste on the same creature are redundant. -/
theorem haste_not_cumulative : Keyword.haste.isCumulative = false := rfl

/-- `KeywordAbility.hasHaste ks = true` if and only if `Keyword.haste ∈ ks`. -/
theorem hasHaste_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasHaste ks = true ↔ Keyword.haste ∈ ks := by
  rw [hasHaste_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_haste_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.haste, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .haste` if and only if
`KeywordAbility.hasHaste ks = true`. -/
theorem countSimple_haste_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .haste ↔ KeywordAbility.hasHaste ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasHaste ks with
    | true => rfl
    | false =>
      have hz := countSimple_haste_eq_zero_of_not_hasHaste h
      omega
  · exact countSimple_haste_pos_of_hasHaste

/-- CR 702.10d: Adding `Keyword.haste` to a keyword array that already has haste is a no-op. -/
theorem add_haste_of_hasHaste {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHaste ks = true) :
    KeywordAbility.add ks Keyword.haste = ks := by
  unfold add
  have hcont : ks.contains Keyword.haste = true := h
  simp [haste_not_cumulative, hcont]

/-- Adding `Keyword.haste` guarantees `hasHaste = true`. -/
theorem add_haste_hasHaste (ks : Array KeywordAbility) :
    KeywordAbility.hasHaste (KeywordAbility.add ks Keyword.haste) = true := by
  by_cases h : KeywordAbility.hasHaste ks = true
  · rw [add_haste_of_hasHaste h]; exact h
  · have hfalse : ks.contains Keyword.haste = false := Bool.eq_false_iff.mpr h
    rw [hasHaste_iff_mem]
    unfold add
    simp only [haste_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasHaste = true` iff `ks` already had haste or
`k = Keyword.haste`. -/
theorem add_hasHaste_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasHaste (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasHaste ks = true ∨ k = Keyword.haste := by
  rw [hasHaste_iff_mem, hasHaste_iff_mem]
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
      · exact (hasHaste_iff_mem ks).mp hcont

/-- CR 702.10d: Merging two haste instances deduplicates to a single instance. -/
theorem merge_haste_dup :
    KeywordAbility.merge #[Keyword.haste] #[Keyword.haste] = #[Keyword.haste] := by
  have hhaste : KeywordAbility.hasHaste #[Keyword.haste] = true :=
    (hasHaste_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_haste_of_hasHaste hhaste]

/-- CR 702.10d: Merging `#[Keyword.haste]` into an array that already has haste is a no-op. -/
theorem merge_haste_of_hasHaste {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHaste ks = true) :
    KeywordAbility.merge ks #[Keyword.haste] = ks := by
  unfold merge
  simp [add_haste_of_hasHaste h]

private theorem foldl_add_hasHaste_iff (xs : List KeywordAbility) (a : Array KeywordAbility) :
    KeywordAbility.hasHaste (xs.foldl add a) = true ↔
      KeywordAbility.hasHaste a = true ∨ Keyword.haste ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasHaste_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has haste iff either input array has haste. -/
theorem merge_hasHaste_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasHaste (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasHaste a = true ∨ KeywordAbility.hasHaste b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasHaste_iff, Array.mem_toList_iff,
    ← hasHaste_iff_mem]

/-- CR 702.10d: Adding `Keyword.haste` to an array with at most one haste instance produces
exactly one haste instance (never two). -/
theorem countSimple_add_haste_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .haste ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.haste) .haste = 1 := by
  by_cases h : KeywordAbility.hasHaste ks = true
  · rw [add_haste_of_hasHaste h]
    have hpos := countSimple_haste_pos_of_hasHaste h
    omega
  · have hfalse : KeywordAbility.hasHaste ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_haste_eq_zero_of_not_hasHaste hfalse
    have hcont : ks.contains Keyword.haste = false := hfalse
    unfold add
    simp only [haste_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_haste_push, hz]
    have hbeq : (Keyword.haste == Keyword.haste) = true := rfl
    simp [hbeq]

/-- CR 702.10d: Adding any keyword `k` to an array with at most one haste instance preserves
`countSimple ... .haste ≤ 1`. -/
theorem countSimple_add_haste_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .haste ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .haste ≤ 1 := by
  by_cases hk : (k == Keyword.haste) = true
  · have heq : k = Keyword.haste := (keyword_beq_haste_iff k).mp hk
    subst heq
    rw [countSimple_add_haste_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_haste_push]
      have hkF : (k == Keyword.haste) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.10d: Merging any keyword array `b` (even containing repeated haste entries) into an
array `a` with at most one haste instance never exceeds one haste instance. -/
theorem countSimple_merge_haste_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .haste ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .haste ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_haste_le_one a k hle)

private theorem foldl_merge_hasHaste_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasHaste (xss.foldl merge acc) = true ↔
      KeywordAbility.hasHaste acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasHaste ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasHaste_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hh⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hh⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hh⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hh)
      · exact Or.inr ⟨ys, hys, hh⟩

/-- `KeywordAbility.mergeAll kss` has haste iff some input array in `kss` has haste. -/
theorem mergeAll_hasHaste_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasHaste (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasHaste ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasHaste_iff]
  have hempty : KeywordAbility.hasHaste #[] = false := by
    simp [KeywordAbility.hasHaste, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.10d: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.haste` instance, regardless of how many haste entries appear across `kss`. -/
theorem countSimple_mergeAll_haste_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .haste ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .haste ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .haste ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_haste_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.10a / 113.7a: `EventObject.hasSimpleKeyword ... .haste` agrees with
`KeywordAbility.hasHaste` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_haste_eq_hasHaste (o : EventObject) :
    o.hasSimpleKeyword .haste = KeywordAbility.hasHaste o.keywords := rfl

/-- CR 702.10a / 113.7a: `EventObject.hasSimpleKeyword o .haste = true` if and only if
`Keyword.haste ∈ o.keywords`. -/
theorem hasSimpleKeyword_haste_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .haste = true ↔ Keyword.haste ∈ o.keywords :=
  KeywordAbility.hasHaste_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Haste Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: Canonical Oracle name of `CounterKind.haste`. -/
theorem haste_oracleName : CounterKind.haste.oracleName = "haste" := rfl

/-- CR 122.1b / 702.10a: A haste counter grants `Keyword.haste`. -/
theorem haste_grantedKeyword? :
    CounterKind.haste.grantedKeyword? = some Keyword.haste := rfl

/-- CR 122.1b: Only `CounterKind.haste` grants `Keyword.haste` among all counter kinds. -/
theorem grantedKeyword?_eq_haste_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.haste ↔ k = .haste := by
  cases k <;> simp [grantedKeyword?, Keyword.haste]

/-- CR 122.1b: `(.haste, Keyword.haste)` is present in `CounterKind.keywordCounters`. -/
theorem haste_mem_keywordCounters :
    (CounterKind.haste, Keyword.haste) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?, Keyword.haste]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_haste {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasHaste (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.haste ↔ p.1 = .haste) :
    KeywordAbility.hasHaste
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasHaste acc = true ∨
        ((.haste, Keyword.haste) ∈ entries ∧ 0 < o.status.counterCount .haste) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.haste ↔ q.1 = .haste :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.haste ↔ k = .haste := huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasHaste_iff]
      by_cases hk : k = .haste
      · subst hk
        have hkw : kw = Keyword.haste := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasHaste #[Keyword.haste] = true :=
          (KeywordAbility.hasHaste_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.haste_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.haste := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.haste, Keyword.haste) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoHaste : KeywordAbility.hasHaste
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hh
          rw [KeywordAbility.hasHaste_iff_mem] at hh
          split at hh
          · exact hkw (Array.eq_of_mem_replicate hh).symm
          · rw [← Array.mem_toList_iff] at hh
            simp only [List.mem_singleton] at hh
            exact hkw hh.symm
        simp only [hnoHaste, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .haste
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .haste) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.haste, Keyword.haste) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.10a: `keywordCounterAbilities o` grants `Keyword.haste` if and only if
`o` has at least one haste counter. -/
theorem keywordCounterAbilities_hasHaste_iff (o : GameObject) :
    KeywordAbility.hasHaste (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .haste := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .haste = 0 :=
      counterBag_count_eq_zero_of_isEmpty_haste hemp .haste
    simp [KeywordAbility.hasHaste, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 = Keyword.haste ↔ p.1 = .haste := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.haste])
    rw [foldl_keywordCounters_hasHaste o CounterKind.keywordCounters.toList #[] huniq]
    have hmem : (CounterKind.haste, Keyword.haste) ∈ CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.haste_mem_keywordCounters
    simp [KeywordAbility.hasHaste, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.10d: Regardless of how many haste counters are on `o`,
`keywordCounterAbilities o` contains `1` haste instance when `o` has at least one haste
counter and `0` otherwise. -/
theorem keywordCounterAbilities_haste_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .haste =
      if 0 < o.status.counterCount .haste then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .haste ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .haste ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .haste ≤ 1 by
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
        · exact KeywordAbility.countSimple_merge_haste_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .haste
  · simp only [hpos, ↓reduceIte]
    have hh : KeywordAbility.hasHaste (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasHaste_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .haste :=
      (KeywordAbility.countSimple_haste_pos_iff _).mpr hh
    omega
  · simp only [hpos, ↓reduceIte]
    have hh : KeywordAbility.hasHaste (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr (fun h => hpos ((keywordCounterAbilities_hasHaste_iff o).mp h))
    exact countSimple_haste_eq_zero_of_not_hasHaste hh

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a — Zone Scope, LKI, Face-Down & Layer 6 -/

/-- CR 113.6 / 702.10a / 702.178b: Haste functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_haste (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.haste = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.10a: Any multiplicity of `Keyword.haste` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_haste_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.haste) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepHaste (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem hasHaste_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasHaste (a.push k) =
      (KeywordAbility.hasHaste a || (k == Keyword.haste)) := by
  rw [hasHaste_eq_any_list, hasHaste_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepHaste_hasHaste (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasHaste (resolveProtStepHaste src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasHaste acc || (k == Keyword.haste)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasHaste
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasHaste a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasHaste_push]
        change (KeywordAbility.hasHaste a || false) = KeywordAbility.hasHaste a
        exact Bool.or_false _
  unfold resolveProtStepHaste
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.haste) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasHaste_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasHaste_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasHaste_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasHaste_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.haste) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasHaste_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasHaste_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasHaste_push]; exact Bool.or_false _
  | _ => exact hasHaste_push acc _

private theorem resolveProtectionKeywords_foldl_hasHaste (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasHaste (ks.foldl (resolveProtStepHaste src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasHaste acc || ks.any (· == Keyword.haste)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepHaste_hasHaste, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.haste`. -/
theorem resolveProtectionKeywords_hasHaste (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasHaste (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasHaste ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepHaste src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasHaste, hasHaste_eq_any_list ks]
  have hempty : KeywordAbility.hasHaste #[] = false := by
    simp [KeywordAbility.hasHaste, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepHaste_countSimple_haste (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (resolveProtStepHaste src cmdId? dropUnchosen acc k) .haste =
      KeywordAbility.countSimple acc .haste +
        if (k == Keyword.haste) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) .haste =
        KeywordAbility.countSimple a .haste := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_haste_push]
        change KeywordAbility.countSimple a .haste + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepHaste
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.haste) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_haste_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_haste_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_haste_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_haste_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.haste) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_haste_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_haste_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_haste_push]; exact Nat.add_zero _
  | _ => exact countSimple_haste_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_haste (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepHaste src cmdId? dropUnchosen) acc) .haste =
      KeywordAbility.countSimple acc .haste +
        ks.foldl (fun n k => if k == Keyword.haste then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepHaste_countSimple_haste]
    by_cases hk : (k == Keyword.haste) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countHaste_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.haste`. -/
theorem resolveProtectionKeywords_countSimple_haste (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .haste =
      KeywordAbility.countSimple ks .haste := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepHaste src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_haste]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.10a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded haste status. -/
theorem baseKeywordsWithCounters_lki_hasHaste (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasHaste (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasHaste o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasHaste o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.10a: A face-down masked non-LKI object has no printed haste in
`baseKeywordsWithCounters`; it has haste there iff it has a haste counter. -/
theorem baseKeywordsWithCounters_faceDown_hasHaste_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasHaste (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .haste := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasHaste_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.10a: A face-up non-LKI object has haste in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has haste or it has a
haste counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasHaste_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasHaste (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasHaste (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .haste := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasHaste_iff, resolveProtectionKeywords_hasHaste,
    keywordCounterAbilities_hasHaste_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.hasHaste_applyTextChanges]

/-- CR 113.7a / 702.10a: On an LKI snapshot, `Game.hasHaste` evaluates directly to
`KeywordAbility.hasHaste o.printed.keywords`. -/
theorem hasHaste_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasHaste o = KeywordAbility.hasHaste o.printed.keywords := by
  unfold hasHaste hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasHaste o o.printed.keywords false

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes haste. -/
theorem applyLayer6Removal_all_hasHaste (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasHaste (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasHaste, KeywordAbility.hasSimple]

/-- CR 613.1f: `"loses indestructible"` leaves haste untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasHaste (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasHaste (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasHaste st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasHaste_iff_mem, KeywordAbility.hasHaste_iff_mem, Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f: `"loses [keywords]"` removes haste when `Keyword.haste ∈ ks`. -/
theorem applyLayer6Removal_loseHaste_hasHaste (isOnBf : Bool) (ks : Array KeywordAbility)
    (st : Layer6State) (hmem : Keyword.haste ∈ ks) :
    KeywordAbility.hasHaste (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hh
  rw [KeywordAbility.hasHaste_iff_mem, Array.mem_filter] at hh
  rcases hh with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.haste (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f: `"loses [keywords]"` leaves haste untouched when `Keyword.haste ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_haste (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.haste ∉ ks) :
    KeywordAbility.hasHaste (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasHaste st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasHaste_iff_mem, KeywordAbility.hasHaste_iff_mem, Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk =>
        have hsk : sk = .haste := (simpleKeyword_beq_haste_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.10d: Layer-6 ability removals never increase the count of haste instances. -/
theorem applyLayer6Removal_countSimple_haste_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .haste ≤
      KeywordAbility.countSimple st.kw .haste := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_haste_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_haste_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .haste ≤ _
    exact Nat.zero_le _

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains haste grants haste to the resulting
`Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasHaste_of_addHaste (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasHaste e.addKw = true) :
    KeywordAbility.hasHaste (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasHaste_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasHaste_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasHaste_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.10d: Applying any Layer-6 entry preserves the single-instance haste bound
`countSimple ... .haste ≤ 1`. -/
theorem applyLayer6Entry_countSimple_haste_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .haste ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .haste ≤ 1 := by
  have hbase : KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf e.rem cur).kw .haste ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_haste_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_haste_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_haste_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_haste_le_one _ _ hbase

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasHaste`. -/
theorem evalLayer6Fast_hasHaste_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasHaste (g.evalLayer6Fast o).kw =
      KeywordAbility.hasHaste (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasHaste (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed haste. -/
theorem mkLayer6InitState_masked_hasHaste (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasHaste
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasHaste, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.10d: `mkLayer6InitState` produces at most as many haste instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_haste_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .haste ≤
      KeywordAbility.countSimple bc.keywords .haste := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_haste]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_haste]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.10d: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of haste instances. -/
theorem finalizeLayer6State_countSimple_haste_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw .haste ≤
      KeywordAbility.countSimple st.kw .haste := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_haste_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_haste_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_haste_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.10d: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .haste ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_haste_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .haste ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .haste ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_haste_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.10d: `runLayer6Entries` preserves `countSimple ... .haste ≤ 1` whenever
`initState` has at most one haste instance and `finalize` does not increase haste count. -/
theorem runLayer6Entries_countSimple_haste_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .haste ≤
      KeywordAbility.countSimple s.kw .haste)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .haste ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .haste ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_haste_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_haste_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.10d: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one haste
instance on any object whose base card (or LKI snapshot) has at most one printed haste
instance, regardless of haste counters, Auras, Equipment, static abilities, or continuous
effects in `g`. -/
theorem evalLayer6Aux_countSimple_haste_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .haste ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .haste ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .haste ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_haste]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc : (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
          g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_haste_le_one
      · intro s
        exact finalizeLayer6State_countSimple_haste_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_haste_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.10d / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.haste`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed haste instance
(`hle`). -/
theorem evalLayer6Fast_haste_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .haste ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .haste ≤ 1 :=
  evalLayer6Aux_countSimple_haste_le_one g false .full 2 o hle

/-- CR 702.10d / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.haste`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed haste instance
(`hle`). -/
theorem evalLayer6_haste_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .haste ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .haste ≤ 1 :=
  evalLayer6Aux_countSimple_haste_le_one g true .full 2 o hle

/-- CR 702.10d / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.haste`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed haste instance
(`hle`). -/
theorem currentKeywords_haste_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .haste ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .haste ≤ 1 :=
  evalLayer6Aux_countSimple_haste_le_one g false .keywords 2 o hle

/-- CR 702.10d / 613.1f: Exact haste-instance count in `Game.currentKeywords g o` (`1` if
`g.hasHaste o = true` and `0` if `g.hasHaste o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed haste instance (`hle`). -/
theorem currentKeywords_haste_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .haste ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .haste =
      if g.hasHaste o then 1 else 0 := by
  have hbound := currentKeywords_haste_count_le_one g o hle
  cases hh : g.hasHaste o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .haste :=
      (KeywordAbility.countSimple_haste_pos_iff _).mpr hh
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_haste_eq_zero_of_not_hasHaste hh

/-! ### 5. CR 302.6 & CR 702.10b–c — Summoning Sickness (`Game.hasSummoningSickness`) -/

/-- CR 302.6 / 702.10b–c: Exact characterization of `Game.hasSummoningSickness` — an object is
currently affected by summoning sickness if and only if it is a battlefield creature without
haste whose `summoningSick` status flag is `true`. -/
theorem hasSummoningSickness_iff (g : Game) (o : GameObject) :
    g.hasSummoningSickness o = true ↔
      o.isOnBattlefield = true ∧ g.isCreature o = true ∧
        g.hasHaste o = false ∧ o.status.summoningSick = true := by
  unfold hasSummoningSickness
  cases o.isOnBattlefield <;> cases g.isCreature o <;>
    cases g.hasHaste o <;> cases o.status.summoningSick <;> decide

/-- CR 702.10b–c / 302.6: Any permanent with haste is never affected by summoning sickness
(`Game.hasSummoningSickness g o = false`), even when `o.status.summoningSick = true`. -/
theorem hasSummoningSickness_false_of_hasHaste (g : Game) (o : GameObject)
    (hh : g.hasHaste o = true) :
    g.hasSummoningSickness o = false := by
  unfold hasSummoningSickness
  simp [hh]

/-- CR 302.6: An object not on the battlefield (or phased out) is never affected by summoning
sickness. -/
theorem hasSummoningSickness_false_of_not_onBattlefield (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = false) :
    g.hasSummoningSickness o = false := by
  unfold hasSummoningSickness
  simp [hbf]

/-- CR 302.6: Summoning sickness affects only creatures — a noncreature permanent is unaffected
even without haste and with `summoningSick = true`. -/
theorem hasSummoningSickness_false_of_not_creature (g : Game) (o : GameObject)
    (hcr : g.isCreature o = false) :
    g.hasSummoningSickness o = false := by
  unfold hasSummoningSickness
  simp [hcr]

/-- CR 302.6: A permanent controlled continuously since its controller's most recent turn began
(`summoningSick = false`) is never affected by summoning sickness even without haste. -/
theorem hasSummoningSickness_false_of_not_summoningSick (g : Game) (o : GameObject)
    (hsick : o.status.summoningSick = false) :
    g.hasSummoningSickness o = false := by
  unfold hasSummoningSickness
  simp [hsick]

/-- CR 302.6 / 702.10b–c: A battlefield creature with `summoningSick = true` and without haste
is affected by summoning sickness. -/
theorem hasSummoningSickness_of_sick_creature_without_haste (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false) :
    g.hasSummoningSickness o = true := by
  unfold hasSummoningSickness
  simp [hbf, hcr, hsick, hno]

/-- CR 302.6 / 702.10b–c: For a battlefield creature with `summoningSick = true`,
`Game.hasSummoningSickness g o` reduces identically to `!g.hasHaste o`. -/
theorem hasSummoningSickness_eq_not_hasHaste_of_sick_creature (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    g.hasSummoningSickness o = !g.hasHaste o := by
  unfold hasSummoningSickness
  simp [hbf, hcr, hsick]

/-- CR 302.6 / 805.4a / 810.2: `Game.clearSummoningSickFor` clears `summoningSick` on every
battlefield permanent controlled by `ap` or a teammate in `g.teamMembers ap` while preserving
array length. -/
theorem clearSummoningSickFor_clears_controlled (g : Game) (ap : PlayerId) (i : Nat)
    (hi : i < g.objects.size)
    (hbf : g.objects[i].zone = .battlefield)
    (hctrl : (g.teamMembers ap).any (fun tm => g.controlledBy g.objects[i] tm) = true) :
    ((g.clearSummoningSickFor ap).objects[i]'(by
      simpa [clearSummoningSickFor] using hi)).status.summoningSick = false := by
  unfold clearSummoningSickFor
  dsimp only
  rw [Array.getElem_map]
  have hz : (g.objects[i].zone == Zone.battlefield) = true := by rw [hbf]; rfl
  simp only [hz, Bool.true_and, hctrl, Bool.and_true]
  cases hs : g.objects[i].status.summoningSick with
  | true => rfl
  | false => simp [hs]

/-- CR 302.6: `Game.clearSummoningSickFor` leaves `summoningSick` unchanged on every object
that is either not on the battlefield or not controlled by `ap`'s team. -/
theorem clearSummoningSickFor_preserves_other (g : Game) (ap : PlayerId) (i : Nat)
    (hi : i < g.objects.size)
    (hother : g.objects[i].zone ≠ .battlefield ∨
      (g.teamMembers ap).any (fun tm => g.controlledBy g.objects[i] tm) = false) :
    ((g.clearSummoningSickFor ap).objects[i]'(by
      simpa [clearSummoningSickFor] using hi)) = g.objects[i] := by
  unfold clearSummoningSickFor
  dsimp only
  rw [Array.getElem_map]
  rcases hother with hnotbf | hnotctrl
  · have hbeq : (g.objects[i].zone == Zone.battlefield) = false :=
      zone_beq_battlefield_false_of_ne hnotbf
    simp [hbeq]
  · simp [hnotctrl]

/-! ### 6. CR 702.10b, CR 302.6, CR 506.3 & CR 508.1a — Attacking Legality (`Game.canAttack`) -/

/-- CR 302.6 / 508.1a: Any object currently affected by summoning sickness cannot be declared
as an attacker (`Game.canAttack g o = false`). -/
theorem canAttack_false_of_hasSummoningSickness (g : Game) (o : GameObject)
    (hs : g.hasSummoningSickness o = true) :
    g.canAttack o = false := by
  unfold canAttack
  simp [hs]

/-- CR 702.10b / 302.6 / 508.1a: A summoning-sick battlefield creature without haste cannot
attack. -/
theorem canAttack_false_of_summoningSick_without_haste (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false) :
    g.canAttack o = false :=
  canAttack_false_of_hasSummoningSickness g o
    (hasSummoningSickness_of_sick_creature_without_haste g o hbf hcr hsick hno)

/-- CR 702.10b / 302.6 (necessity): Every legal attacker with `summoningSick = true` must have
haste. -/
theorem canAttack_summoningSick_requires_haste (g : Game) (o : GameObject)
    (h : g.canAttack o = true) (hsick : o.status.summoningSick = true) :
    g.hasHaste o = true := by
  unfold canAttack at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hbf, hcr⟩, _⟩, _⟩, _⟩, hnotSick⟩, _⟩, _⟩
  rw [hasSummoningSickness_eq_not_hasHaste_of_sick_creature g o hbf hcr hsick] at hnotSick
  cases hh : g.hasHaste o with
  | true => rfl
  | false => simp [hh] at hnotSick

/-- CR 702.10b / 302.6 / 506.3 / 508.1a (full necessity): Every legal attacker with
`summoningSick = true` is a battlefield creature controlled by the active player with haste. -/
theorem canAttack_summoningSick_requires_creature_and_haste (g : Game) (o : GameObject)
    (h : g.canAttack o = true) (hsick : o.status.summoningSick = true) :
    o.isOnBattlefield = true ∧ g.isCreature o = true ∧
      g.controlledBy o g.activePlayer = true ∧ g.hasHaste o = true := by
  have hh := canAttack_summoningSick_requires_haste g o h hsick
  unfold canAttack at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hbf, hcr⟩, hctrl⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨hbf, hcr, hctrl, hh⟩

/-- CR 702.10b (sufficiency for the summoning-sickness conjunct): Any creature with haste
satisfies the `!g.hasSummoningSickness o` conjunct in `Game.canAttack`, regardless of
`o.status.summoningSick`. (Other attacking legality conditions and restrictions in
`Game.canAttack` still apply.) -/
theorem canAttack_haste_clause_of_hasHaste (g : Game) (o : GameObject)
    (hh : g.hasHaste o = true) :
    (!g.hasSummoningSickness o) = true := by
  rw [hasSummoningSickness_false_of_hasHaste g o hh]
  rfl

/-- CR 302.6: A permanent with `summoningSick = false` satisfies the
`!g.hasSummoningSickness o` conjunct in `Game.canAttack` regardless of haste. -/
theorem canAttack_haste_clause_of_not_summoningSick (g : Game) (o : GameObject)
    (hsick : o.status.summoningSick = false) :
    (!g.hasSummoningSickness o) = true := by
  rw [hasSummoningSickness_false_of_not_summoningSick g o hsick]
  rfl

/-- CR 702.10b / 302.6 (exact conjunct characterization on a summoning-sick battlefield
creature): The `!g.hasSummoningSickness o` conjunct in `Game.canAttack` holds if and only if
`g.hasHaste o = true`. -/
theorem canAttack_haste_clause_iff_of_sick_creature (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    (!g.hasSummoningSickness o) = true ↔ g.hasHaste o = true := by
  rw [hasSummoningSickness_eq_not_hasHaste_of_sick_creature g o hbf hcr hsick]
  cases g.hasHaste o <;> decide

/-! ### 7. CR 509.1b — Haste-Blocker Restriction (`Game.canBlock`) -/

/-- CR 509.1b: When an attacker has an active `"can't be blocked this turn except by
creatures with haste"` restriction (`cantBeBlockedExceptByHasteUntilEot`), a creature without
haste cannot block it (`Game.canBlock g blocker attacker = false`). -/
theorem canBlock_false_of_cantBeBlockedExceptByHasteUntilEot_without_haste (g : Game)
    (blocker attacker : GameObject)
    (hrest : g.cantBeBlockedExceptByHasteUntilEot attacker = true)
    (hno : g.hasHaste blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hrest, hno]

/-- CR 509.1b (necessity): Every legal blocker of an attacker with
`cantBeBlockedExceptByHasteUntilEot = true` must have haste. -/
theorem canBlock_cantBeBlockedExceptByHaste_requires_haste (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hrest : g.cantBeBlockedExceptByHasteUntilEot attacker = true) :
    g.hasHaste blocker = true := by
  cases hh : g.hasHaste blocker with
  | true => rfl
  | false =>
    exact absurd
      ((canBlock_false_of_cantBeBlockedExceptByHasteUntilEot_without_haste
        g blocker attacker hrest hh) ▸ h)
      Bool.noConfusion

/-- CR 509.1b (exact conjunct characterization): The
`cantBeBlockedExceptByHasteUntilEot` conjunct in `Game.canBlock` holds if and only if whenever
that restriction is active on `attacker`, `blocker` has haste. -/
theorem canBlock_cantBeBlockedExceptByHaste_clause_iff (g : Game)
    (blocker attacker : GameObject) :
    (!(g.cantBeBlockedExceptByHasteUntilEot attacker && !g.hasHaste blocker)) = true ↔
      (g.cantBeBlockedExceptByHasteUntilEot attacker = true → g.hasHaste blocker = true) := by
  cases g.cantBeBlockedExceptByHasteUntilEot attacker <;> cases g.hasHaste blocker <;> decide

/-! ### 8. CR 702.10c, CR 302.6, CR 602.5a, CR 605.3, CR 609.4 & CR 107.6 — `{T}` Activated Abilities & `{T}` Mana Abilities -/

/-- CR 609.4: On an empty battlefield, no permanent grants `activatesAsThoughHaste`. -/
theorem activatesAsThoughHaste_false_of_empty_battlefield (g : Game) (p : PlayerId)
    (hbf : g.battlefield = #[]) :
    g.activatesAsThoughHaste p = false := by
  unfold activatesAsThoughHaste
  simp [hbf]

/-- CR 702.10c / 302.6 / 605.3 / 609.4: When `o` has haste, the CR 302.6 summoning-sickness
conjunct in plain `{T}` mana-ability legality holds regardless of `o.status.summoningSick`. -/
theorem tapMana_haste_clause_of_hasHaste (g : Game) (p : PlayerId) (o : GameObject)
    (hh : g.hasHaste o = true) :
    (!(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))) = true := by
  rw [hasSummoningSickness_false_of_hasHaste g o hh]
  rfl

/-- CR 302.6 / 605.3: A noncreature permanent is unaffected by summoning sickness for plain
`{T}` mana abilities even without haste. -/
theorem tapMana_haste_clause_of_not_creature (g : Game) (p : PlayerId) (o : GameObject)
    (hcr : g.isCreature o = false) :
    (!(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))) = true := by
  rw [hasSummoningSickness_false_of_not_creature g o hcr]
  rfl

/-- CR 609.4 / 302.6 / 605.3: An active `activatesAsThoughHaste` override satisfies the
summoning-sickness conjunct for any creature `p` activates. -/
theorem tapMana_haste_clause_of_activatesAsThoughHaste (g : Game) (p : PlayerId) (o : GameObject)
    (has : g.activatesAsThoughHaste p = true) :
    (!(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))) = true := by
  cases hcr : g.isCreature o with
  | false =>
    rw [hasSummoningSickness_false_of_not_creature g o hcr]
    rfl
  | true => simp [has]

/-- CR 702.10c / 302.6 / 605.3 / 609.4 (exact conjunct characterization on a summoning-sick
battlefield creature): The summoning-sickness guard for `{T}` mana abilities holds if and only
if `o` has haste or `p` has an active `activatesAsThoughHaste` effect. -/
theorem tapMana_haste_clause_iff_of_sick_creature (g : Game) (p : PlayerId) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    (!(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))) = true ↔
      g.hasHaste o = true ∨ g.activatesAsThoughHaste p = true := by
  rw [hasSummoningSickness_eq_not_hasHaste_of_sick_creature g o hbf hcr hsick, hcr]
  cases g.hasHaste o <;> cases g.activatesAsThoughHaste p <;> decide

/-- CR 702.10c / 302.6 / 605.3: A summoning-sick battlefield creature without haste and without
an active `activatesAsThoughHaste` override cannot be tapped for a plain `{T}` mana ability. -/
theorem canTapForPlainMana_false_of_summoningSick_without_haste (g : Game) (p : PlayerId)
    (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    g.canTapForPlainMana p o = false := by
  unfold canTapForPlainMana
  rw [hasSummoningSickness_of_sick_creature_without_haste g o hbf hcr hsick hno]
  simp [hnoAs]

/-- CR 702.10c / 302.6 / 605.3 / 609.4 (necessity): If a summoning-sick creature can be tapped
for a plain `{T}` mana ability (`Game.canTapForPlainMana p o = true`), then it has haste or
`p` has an active `activatesAsThoughHaste` effect. -/
theorem canTapForPlainMana_summoningSick_requires_haste_or_asThough (g : Game) (p : PlayerId)
    (o : GameObject)
    (h : g.canTapForPlainMana p o = true)
    (hcr : g.isCreature o = true) (hsick : o.status.summoningSick = true) :
    g.hasHaste o = true ∨ g.activatesAsThoughHaste p = true := by
  unfold canTapForPlainMana at h
  simp only [Bool.and_eq_true] at h
  have hbf : o.isOnBattlefield = true := h.1.1.1.1
  exact (tapMana_haste_clause_iff_of_sick_creature g p o hbf hcr hsick).mp h.2

/-- CR 702.10c / 302.6 / 605.3 (sufficiency): An untapped battlefield permanent controlled by
`p` with plain `{T}` mana abilities and haste can be tapped for plain mana even while
`o.status.summoningSick = true`. -/
theorem canTapForPlainMana_of_hasHaste (g : Game) (p : PlayerId) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hctrl : g.controlledBy o p = true)
    (huntap : o.status.tapped = false) (hmana : (g.manaAbilitiesOf o).isEmpty = false)
    (hh : g.hasHaste o = true) :
    g.canTapForPlainMana p o = true := by
  unfold canTapForPlainMana
  rw [hasSummoningSickness_false_of_hasHaste g o hh]
  simp [hbf, hctrl, huntap, hmana]

/-- CR 702.10c / 302.6 / 605.3: A summoning-sick battlefield creature without haste and without
`activatesAsThoughHaste` is excluded from `Game.manaSources g p`. -/
theorem not_mem_manaSources_of_summoningSick_without_haste (g : Game) (p : PlayerId)
    (o : GameObject) (types : Array ManaType)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    (o, types) ∉ g.manaSources p := by
  intro hmem
  unfold manaSources at hmem
  rw [Array.mem_filterMap] at hmem
  rcases hmem with ⟨x, _, hx⟩
  dsimp only at hx
  split at hx
  · cases hx
  · split at hx
    · cases hx
    · rename_i hnotSick
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      rcases hx with ⟨hxEq, _⟩
      subst hxEq
      have hs := hasSummoningSickness_of_sick_creature_without_haste g x hbf hcr hsick hno
      simp [hs, hnoAs] at hnotSick

/-- CR 702.10c / 302.6 / 605.3 (sufficiency): Any untapped permanent in `g.permanentsOf p` with
plain `{T}` mana abilities and haste is included in `Game.manaSources g p`, even when
`o.status.summoningSick = true`. -/
theorem mem_manaSources_of_hasHaste (g : Game) (p : PlayerId) (o : GameObject)
    (hperm : o ∈ g.permanentsOf p)
    (hmana : (g.manaAbilitiesOf o).isEmpty = false)
    (huntap : o.status.tapped = false)
    (hh : g.hasHaste o = true) :
    (o, g.manaAbilitiesOf o) ∈ g.manaSources p := by
  unfold manaSources
  rw [Array.mem_filterMap]
  refine ⟨o, hperm, ?_⟩
  simp [hmana, huntap, hasSummoningSickness_false_of_hasHaste g o hh]

/-- CR 702.10c / 302.6 / 605.3: A summoning-sick battlefield creature without haste and without
`activatesAsThoughHaste` for its controller yields no tap mana choices in
`Game.tapChoicesForSource`. -/
theorem tapChoicesForSource_empty_of_summoningSick_without_haste (g : Game)
    (o : GameObject) (types : Array ManaType) (cost : ManaCost)
    (dedupSingleTypes : Array ManaType → Array ManaType := id)
    (prop? : Option ProposedSpell := none) (spend : ManaSpend := {})
    (maxZeroReps? : Option Nat := none) (needSingleTapResolution : Bool := true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste ((g.controllerOf o).getD o.owner) = false) :
    g.tapChoicesForSource o types cost dedupSingleTypes prop? spend maxZeroReps?
      needSingleTapResolution = #[] := by
  unfold tapChoicesForSource
  dsimp only
  rw [hasSummoningSickness_of_sick_creature_without_haste g o hbf hcr hsick hno]
  simp [hnoAs]

/-- CR 702.10c / 302.6 / 602.5a: When `o` has haste, the `{T}` summoning-sickness guard in
`Game.validateActivation` is `false` regardless of `o.status.summoningSick`. -/
theorem validateActivation_tap_guard_false_of_hasHaste (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hh : g.hasHaste o = true) :
    (ab.cost.tap && g.hasSummoningSickness o &&
      !(g.isCreature o && g.activatesAsThoughHaste p)) = false := by
  rw [hasSummoningSickness_false_of_hasHaste g o hh]
  simp

/-- CR 302.6 / 602.5a: An activated ability whose cost does not include `{T}` (`ab.cost.tap = false`)
never triggers the summoning-sickness guard in `Game.validateActivation`, even on a
summoning-sick creature without haste. -/
theorem validateActivation_tap_guard_false_of_no_tap (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hnotap : ab.cost.tap = false) :
    (ab.cost.tap && g.hasSummoningSickness o &&
      !(g.isCreature o && g.activatesAsThoughHaste p)) = false := by
  simp [hnotap]

/-- CR 302.6 / 602.5a: A noncreature permanent never triggers the `{T}` summoning-sickness guard
in `Game.validateActivation`, even without haste. -/
theorem validateActivation_tap_guard_false_of_not_creature (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hcr : g.isCreature o = false) :
    (ab.cost.tap && g.hasSummoningSickness o &&
      !(g.isCreature o && g.activatesAsThoughHaste p)) = false := by
  rw [hasSummoningSickness_false_of_not_creature g o hcr]
  simp

private theorem except_ite_prop_isOk_false_haste {ε β : Type}
    {P : Prop} [Decidable P] (t e : Except ε β)
    (ht : t.isOk = false) (he : e.isOk = false) :
    (if P then t else e).isOk = false := by
  by_cases hP : P
  · simpa [hP] using ht
  · simpa [hP] using he

private theorem validateActivation_not_ok_of_tail_haste (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat)
    (htail :
      ∀ (tail : Except String Unit → Except String Unit),
        (∀ x, x.isOk = false → (tail x).isOk = false) →
        (if ab.cost.untap = true then
          (throw s!"{g.name o}'s ability has an unmodeled untap cost (CR 107.6 / 602.5a)" : Except String Unit) >>= fun _ => tail (pure ())
        else if (ab.cost.tap && o.status.tapped) = true then
          (throw s!"{g.name o} is already tapped" : Except String Unit) >>= fun _ => tail (pure ())
        else if (ab.cost.tap && g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p)) = true then
          (throw s!"{g.name o} has summoning sickness (CR 302.6)" : Except String Unit) >>= fun _ => tail (pure ())
        else tail (pure ())).isOk = false) :
    (g.validateActivation p o ab idx?).isOk = false := by
  have hstep : ∀ (k : Unit → Except String Unit),
      ((if ab.cost.items.foldl (fun acc item => if (item == CostItem.tapSelf) = true then acc + 1 else acc) 0 > 1 then
          (throw s!"{g.name o} can't be tapped more than once to pay a single cost (CR 118.3)" : Except String Unit) >>= fun _ =>
            if ab.cost.untap = true then
              (throw s!"{g.name o}'s ability has an unmodeled untap cost (CR 107.6 / 602.5a)" : Except String Unit) >>= k
            else if (ab.cost.tap && o.status.tapped) = true then
              (throw s!"{g.name o} is already tapped" : Except String Unit) >>= k
            else if (ab.cost.tap && g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p)) = true then
              (throw s!"{g.name o} has summoning sickness (CR 302.6)" : Except String Unit) >>= k
            else k ()
        else if ab.cost.untap = true then
          (throw s!"{g.name o}'s ability has an unmodeled untap cost (CR 107.6 / 602.5a)" : Except String Unit) >>= k
        else if (ab.cost.tap && o.status.tapped) = true then
          (throw s!"{g.name o} is already tapped" : Except String Unit) >>= k
        else if (ab.cost.tap && g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p)) = true then
          (throw s!"{g.name o} has summoning sickness (CR 302.6)" : Except String Unit) >>= k
        else k ()).isOk = false) := by
    intro k
    apply except_ite_prop_isOk_false_haste _ _ (except_throw_bind_isOk_false_haste _ _)
    exact htail (fun x => x >>= k) (fun x hx => except_bind_isOk_false_of_first_haste x k hx)
  delta validateActivation
  dsimp only
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  apply except_bind_isOk_false_of_cont_haste
  intro _
  apply except_bind_isOk_false_of_cont_haste
  intro _
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  apply except_ite_isOk_false_haste
  · apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
    apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
    apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
    apply except_ite_isOk_false_haste
    · cases ab.cost.netLoyaltyDelta 0 with
      | none => exact hstep _
      | some k =>
        dsimp only
        apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
        exact hstep _
    · exact hstep _
  · exact hstep _

/-- CR 107.6 / 602.5a (engine boundary witness): Activated-ability `{Q}` untap-symbol costs
(`ab.cost.untap = true`) are currently unmodeled in `Activation.lean` and are unconditionally
rejected by `Game.validateActivation` (even when `o` has haste). -/
theorem validateActivation_not_ok_of_untap (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (idx? : Option Nat := none)
    (huntap : ab.cost.untap = true) :
    (g.validateActivation p o ab idx?).isOk = false := by
  apply validateActivation_not_ok_of_tail_haste
  intro tail _
  simp only [huntap, ↓reduceIte]
  exact except_throw_bind_isOk_false_haste _ _

/-- CR 702.10c / 302.6 / 602.5a: `Game.validateActivation` rejects any `{T}` activated ability
of a permanent affected by summoning sickness (`g.hasSummoningSickness o = true`) unless
`g.isCreature o && g.activatesAsThoughHaste p`. -/
theorem validateActivation_not_ok_of_tap_hasSummoningSickness (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (htap : ab.cost.tap = true)
    (hs : g.hasSummoningSickness o = true)
    (hnoAs : (g.isCreature o && g.activatesAsThoughHaste p) = false) :
    (g.validateActivation p o ab idx?).isOk = false := by
  apply validateActivation_not_ok_of_tail_haste
  intro tail _
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  simp only [htap, hs, hnoAs, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact except_throw_bind_isOk_false_haste _ _

/-- CR 702.10c / 302.6 / 602.5a: `Game.validateActivation` rejects any `{T}` activated ability
of a summoning-sick battlefield creature without haste and without an active
`activatesAsThoughHaste` override. -/
theorem validateActivation_not_ok_of_tap_summoningSick_without_haste (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (htap : ab.cost.tap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_not_ok_of_tap_hasSummoningSickness g p o ab idx? htap
    (hasSummoningSickness_of_sick_creature_without_haste g o hbf hcr hsick hno)
    (by simp [hcr, hnoAs])

/-- CR 702.10c / 302.6 / 602.5a / 609.4 (necessity): If `Game.validateActivation` succeeds
(`.ok ()`) for a `{T}` activated ability of a summoning-sick battlefield creature, then that
creature must have haste or `p` must have an active `activatesAsThoughHaste` effect. -/
theorem validateActivation_ok_tap_summoningSick_requires_haste_or_asThough (g : Game)
    (p : PlayerId) (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hok : g.validateActivation p o ab idx? = .ok ())
    (htap : ab.cost.tap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    g.hasHaste o = true ∨ g.activatesAsThoughHaste p = true := by
  cases hh : g.hasHaste o with
  | true => exact Or.inl rfl
  | false =>
    cases has : g.activatesAsThoughHaste p with
    | true => exact Or.inr rfl
    | false =>
      have hbad :=
        validateActivation_not_ok_of_tap_summoningSick_without_haste
          g p o ab idx? htap hbf hcr hsick hh has
      rw [hok] at hbad
      exact Bool.noConfusion hbad

/-- CR 107.6 / 602.5a (engine boundary witness): For any non-turn-face-up ability with an
unmodeled `{Q}` untap cost (`ab.cost.untap = true`), `Game.canActivate` returns `false`. -/
theorem canActivate_false_of_untap (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (huntap : ab.cost.untap = true) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte]
  exact validateActivation_not_ok_of_untap g p o ab idx? huntap

/-- CR 702.10c / 302.6 / 602.5a: For any non-turn-face-up `{T}` activated ability of a
summoning-sick battlefield creature without haste and without `activatesAsThoughHaste`,
`Game.canActivate` returns `false`. -/
theorem canActivate_false_of_tap_summoningSick_without_haste (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (htap : ab.cost.tap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte]
  exact validateActivation_not_ok_of_tap_summoningSick_without_haste
    g p o ab idx? htap hbf hcr hsick hno hnoAs

/-- CR 702.10c / 302.6 / 602.5a / 609.4 (necessity): If `Game.canActivate` allows a
non-turn-face-up `{T}` activated ability of a summoning-sick battlefield creature, then that
creature must have haste or `p` must have an active `activatesAsThoughHaste` effect. -/
theorem canActivate_tap_summoningSick_requires_haste_or_asThough (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (h : g.canActivate p o ab idx? = true)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (htap : ab.cost.tap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    g.hasHaste o = true ∨ g.activatesAsThoughHaste p = true := by
  unfold canActivate at h
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte] at h
  cases hval : g.validateActivation p o ab idx? with
  | error _ => simp [hval, Except.isOk, Except.toBool] at h
  | ok u =>
    cases u
    exact validateActivation_ok_tap_summoningSick_requires_haste_or_asThough
      g p o ab idx? hval htap hbf hcr hsick

/-- CR 107.6 / 602.5a (engine boundary witness): `Game.activateAbility` rejects any
non-turn-face-up, non-mana activated ability with an unmodeled `{Q}` untap cost. -/
theorem activateAbility_not_ok_of_untap (g : Game) (p : PlayerId) (id : ObjectId)
    (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (hnotMana : (g.manaAbilityDefs o).findIdx? (fun d => d.activatedIdx == some abilityIdx) = none)
    (huntap : ab.cost.untap = true) :
    (g.activateAbility p id abilityIdx).isOk = false := by
  have hne : (g.activatedAbilitiesOf o).isEmpty = false := by
    cases hemp : (g.activatedAbilitiesOf o).isEmpty with
    | false => rfl
    | true =>
      have hsz : (g.activatedAbilitiesOf o).size = 0 := by simpa [Array.isEmpty] using hemp
      have hnone : (g.activatedAbilitiesOf o)[abilityIdx]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [hnone] at hab
      exact nomatch hab
  delta activateAbility
  rw [hfind]; dsimp only
  rw [hne, ite_eq_right (fun h => Bool.noConfusion h)]
  rw [hab]; dsimp only
  rw [hnotTurnUp, ite_eq_right (fun h => Bool.noConfusion h)]
  rw [hnotMana]; dsimp only
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  exact except_bind_isOk_false_of_first_haste _ _
    (validateActivation_not_ok_of_untap g p o ab (some abilityIdx) huntap)

/-- CR 702.10c / 302.6 / 602.5a: `Game.activateAbility` rejects any non-turn-face-up, non-mana
`{T}` activated ability of a summoning-sick battlefield creature without haste and without an
active `activatesAsThoughHaste` override. -/
theorem activateAbility_not_ok_of_tap_summoningSick_without_haste (g : Game) (p : PlayerId)
    (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (hnotMana : (g.manaAbilityDefs o).findIdx? (fun d => d.activatedIdx == some abilityIdx) = none)
    (htap : ab.cost.tap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    (g.activateAbility p id abilityIdx).isOk = false := by
  have hne : (g.activatedAbilitiesOf o).isEmpty = false := by
    cases hemp : (g.activatedAbilitiesOf o).isEmpty with
    | false => rfl
    | true =>
      have hsz : (g.activatedAbilitiesOf o).size = 0 := by simpa [Array.isEmpty] using hemp
      have hnone : (g.activatedAbilitiesOf o)[abilityIdx]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [hnone] at hab
      exact nomatch hab
  delta activateAbility
  rw [hfind]; dsimp only
  rw [hne, ite_eq_right (fun h => Bool.noConfusion h)]
  rw [hab]; dsimp only
  rw [hnotTurnUp, ite_eq_right (fun h => Bool.noConfusion h)]
  rw [hnotMana]; dsimp only
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  exact except_bind_isOk_false_of_first_haste _ _
    (validateActivation_not_ok_of_tap_summoningSick_without_haste
      g p o ab (some abilityIdx) htap hbf hcr hsick hno hnoAs)

end Game
end Mtg.Engine
