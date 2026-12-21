import Mtg.Engine.Game.Layers.Layer56
import Mtg.Engine.Proofs.CardKeywordHelpers
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# Generic `SimpleKeyword` Layer-6 Proof Suite (`Mtg.Engine.Proofs.RulesSimpleKeywordLayer6`)

Non-precompiled Tier-B kernel-checked parametric formal proof library shared by
the per-keyword `Mtg.Engine.Proofs.Rules*` suites. Proves once—parametrically
over any `sk : SimpleKeyword` (and non-cumulative `sk.isCumulative = false`)—all
`BEq`, `HasTextChange`, `KeywordAbility.hasSimple`/`countSimple`/`add`/`merge`/
`mergeAll`, `expandedKeywordTriggers`, `keywordCounterAbilities`,
`resolveProtectionKeywords`, `baseKeywordsWithCounters`, `mkLayer6InitState`,
`applyLayer6Removal`, `applyLayer6Entry`, `finalizeLayer6State`,
`evalLayer6Loop`, `runLayer6Entries`, `evalLayer6Aux`, `evalLayer6Fast`,
`evalLayer6`, and `currentKeywords` contracts, plus the shared
`trimAscii_copy_eq_self_of_no_ws` string helper.
-/

namespace Mtg.Engine

/-! ### Shared String & `BEq` Helpers -/

theorem trimAscii_copy_eq_self_of_ends_non_ws (s : String)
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

theorem trimAscii_copy_eq_self_of_no_ws (s : String)
    (hno : ∀ c ∈ s.toList, c.isWhitespace = false) :
    s.trimAscii.copy = s :=
  trimAscii_copy_eq_self_of_ends_non_ws s
    (fun c hc => hno c (List.mem_of_head? hc))
    (fun c hc => hno c (List.mem_of_getLast? hc))

private theorem mechanicKeyword_ofNat_ctorIdx (m : MechanicKeyword) :
    MechanicKeyword.ofNat m.ctorIdx = m := by
  cases m <;> rfl

theorem mechanicKeyword_beq_iff (a b : MechanicKeyword) :
    (a == b) = true ↔ a = b := by
  constructor
  · intro h
    have hidx : a.ctorIdx = b.ctorIdx := beq_iff_eq.mp h
    have h1 := congrArg MechanicKeyword.ofNat hidx
    rw [mechanicKeyword_ofNat_ctorIdx, mechanicKeyword_ofNat_ctorIdx] at h1
    exact h1
  · rintro rfl
    exact beq_self_eq_true a.ctorIdx

private theorem playtestSimpleKeyword_ofNat_ctorIdx (m : PlaytestSimpleKeyword) :
    PlaytestSimpleKeyword.ofNat m.ctorIdx = m := by
  cases m <;> rfl

theorem playtestSimpleKeyword_beq_iff (a b : PlaytestSimpleKeyword) :
    (a == b) = true ↔ a = b := by
  constructor
  · intro h
    have hidx : a.ctorIdx = b.ctorIdx := beq_iff_eq.mp h
    have h1 := congrArg PlaytestSimpleKeyword.ofNat hidx
    rw [playtestSimpleKeyword_ofNat_ctorIdx, playtestSimpleKeyword_ofNat_ctorIdx] at h1
    exact h1
  · rintro rfl
    exact beq_self_eq_true a.ctorIdx

theorem simpleKeyword_beq_iff (a b : SimpleKeyword) :
    (a == b) = true ↔ a = b := by
  constructor
  · intro h
    change instBEqSimpleKeyword.beq a b = true at h
    unfold instBEqSimpleKeyword.beq at h
    split at h
    · split at h
      all_goals
        first
        | rfl
        | exact congrArg SimpleKeyword.mechanic ((mechanicKeyword_beq_iff _ _).mp h)
        | exact congrArg SimpleKeyword.playtest ((playtestSimpleKeyword_beq_iff _ _).mp h)
    · exact Bool.noConfusion h
  · rintro rfl
    cases a with
    | mechanic kw => exact (mechanicKeyword_beq_iff kw kw).mpr rfl
    | playtest kw => exact (playtestSimpleKeyword_beq_iff kw kw).mpr rfl
    | _ => rfl

theorem keyword_beq_simple_iff (k : KeywordAbility) (sk : SimpleKeyword) :
    (k == KeywordAbility.simple sk) = true ↔ k = .simple sk := by
  cases k with
  | simple sk' =>
    change (sk' == sk) = true ↔ KeywordAbility.simple sk' = .simple sk
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

theorem simple_beq_keyword_iff (sk : SimpleKeyword) (k : KeywordAbility) :
    (KeywordAbility.simple sk == k) = true ↔ k = .simple sk := by
  cases k with
  | simple sk' =>
    change (sk == sk') = true ↔ KeywordAbility.simple sk' = .simple sk
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h.symm, fun h => (KeywordAbility.simple.inj h).symm⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

theorem keyword_beq_simple_symm (sk : SimpleKeyword) (k : KeywordAbility) :
    (KeywordAbility.simple sk == k) = (k == KeywordAbility.simple sk) :=
  Bool.eq_iff_iff.mpr ((simple_beq_keyword_iff sk k).trans (keyword_beq_simple_iff k sk).symm)

/-! ### Generic `HasTextChange` & `KeywordAbility` Lemmas for `SimpleKeyword` -/

namespace HasTextChange

theorem applyTextChanges_simple (sk : SimpleKeyword) (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.simple sk) = KeywordAbility.simple sk := by
  change (if tcs.isEmpty then KeywordAbility.simple sk else _) = KeywordAbility.simple sk
  split <;> rfl

end HasTextChange

namespace KeywordAbility

private theorem list_countSimple_foldl (sk : SimpleKeyword) (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == KeywordAbility.simple sk then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == KeywordAbility.simple sk then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == KeywordAbility.simple sk) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

theorem countSimple_push (ks : Array KeywordAbility) (k : KeywordAbility) (sk : SimpleKeyword) :
    KeywordAbility.countSimple (ks.push k) sk =
      KeywordAbility.countSimple ks sk +
        if (k == KeywordAbility.simple sk) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == KeywordAbility.simple sk) = true
  · simp [hk]
  · simp [hk]

theorem hasSimple_eq_any_list (ks : Array KeywordAbility) (sk : SimpleKeyword) :
    KeywordAbility.hasSimple ks sk = ks.toList.any (· == KeywordAbility.simple sk) := by
  unfold KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => KeywordAbility.simple sk == x) =
      (fun x : KeywordAbility => x == KeywordAbility.simple sk) := by
    funext x
    exact keyword_beq_simple_symm sk x
  exact congrArg (List.any ks.toList) hfun

theorem hasSimple_push (a : Array KeywordAbility) (k : KeywordAbility) (sk : SimpleKeyword) :
    KeywordAbility.hasSimple (a.push k) sk =
      (KeywordAbility.hasSimple a sk || (k == KeywordAbility.simple sk)) := by
  rw [hasSimple_eq_any_list, hasSimple_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem list_countSimple_eq_zero_of_any_false (sk : SimpleKeyword) {xs : List KeywordAbility}
    (h : xs.any (· == KeywordAbility.simple sk) = false) :
    xs.foldl (fun n k => if k == KeywordAbility.simple sk then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

theorem countSimple_eq_zero_of_not_hasSimple (sk : SimpleKeyword) {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSimple ks sk = false) :
    KeywordAbility.countSimple ks sk = 0 := by
  rw [hasSimple_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countSimple_eq_zero_of_any_false sk h

private theorem list_countSimple_pos_of_any_true (sk : SimpleKeyword) {xs : List KeywordAbility}
    (h : xs.any (· == KeywordAbility.simple sk) = true) :
    0 < xs.foldl (fun n k => if k == KeywordAbility.simple sk then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == KeywordAbility.simple sk) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countSimple_foldl sk rest 1]
      omega
    · have hrest : rest.any (· == KeywordAbility.simple sk) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

theorem countSimple_pos_of_hasSimple (sk : SimpleKeyword) {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSimple ks sk = true) :
    0 < KeywordAbility.countSimple ks sk := by
  rw [hasSimple_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countSimple_pos_of_any_true sk h

private theorem list_filter_countSimple_le (sk : SimpleKeyword) (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == KeywordAbility.simple sk then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == KeywordAbility.simple sk then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == KeywordAbility.simple sk) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countSimple_foldl sk rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == KeywordAbility.simple sk) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countSimple_foldl sk (rest.filter p) 1, list_countSimple_foldl sk rest 1]
        omega
      · simp only [hk]
        exact ih

theorem array_filter_countSimple_le (sk : SimpleKeyword) (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) sk ≤ KeywordAbility.countSimple ks sk := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countSimple_le sk ks.toList p

private theorem list_countSimple_filter_eq (sk : SimpleKeyword) (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) (init : Nat) :
    (xs.filter p).foldl (fun n k => if k == KeywordAbility.simple sk then n + 1 else n) init =
      if p (.simple sk) then
        xs.foldl (fun n k => if k == KeywordAbility.simple sk then n + 1 else n) init
      else init := by
  induction xs generalizing init with
  | nil => cases p (.simple sk) <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | true =>
      by_cases hk : k = .simple sk
      · subst hk
        have hbeq : (KeywordAbility.simple sk == KeywordAbility.simple sk) = true :=
          (keyword_beq_simple_iff (.simple sk) sk).mpr rfl
        simp only [List.foldl_cons, hp, hbeq, ↓reduceIte]
        have h := ih (init + 1)
        simpa [hp] using h
      · have hbeq : (k == KeywordAbility.simple sk) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k sk).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | false =>
      by_cases hk : k = .simple sk
      · subst hk
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h := ih init
        simpa [hp] using h
      · have hbeq : (k == KeywordAbility.simple sk) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k sk).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init

theorem array_filter_countSimple_eq (sk : SimpleKeyword) (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) sk =
      if p (.simple sk) then KeywordAbility.countSimple ks sk else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_filter, ← Array.foldl_toList]
  exact list_countSimple_filter_eq sk p ks.toList 0

theorem countSimple_append (sk : SimpleKeyword) (a b : Array KeywordAbility) :
    KeywordAbility.countSimple (a ++ b) sk =
      KeywordAbility.countSimple a sk + KeywordAbility.countSimple b sk := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append,
    ← Array.foldl_toList, ← Array.foldl_toList]
  exact list_countSimple_foldl sk b.toList _

theorem matchesTag_simple_simple_iff (sk sk' : SimpleKeyword) :
    (KeywordAbility.simple sk).matchesTag (.simple sk') = true ↔ sk' = sk := by
  change (sk == sk') = true ↔ sk' = sk
  rw [simpleKeyword_beq_iff]
  exact ⟨Eq.symm, Eq.symm⟩

theorem matchesTag_eq_simple_iff (sk : SimpleKeyword) (kw : KeywordAbility) :
    kw.matchesTag (.simple sk) = true ↔ kw = .simple sk := by
  cases kw with
  | simple sk' =>
    rw [matchesTag_simple_simple_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h.symm,
      fun h => (KeywordAbility.simple.inj h).symm⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

theorem hasTag_simple_eq_hasSimple (sk : SimpleKeyword) (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple sk) = KeywordAbility.hasSimple ks sk := by
  unfold KeywordAbility.hasTag
  rw [hasSimple_eq_any_list, ← Array.any_toList]
  have hfun : (fun k : KeywordAbility => k.matchesTag (.simple sk)) =
      (fun k : KeywordAbility => k == KeywordAbility.simple sk) := by
    funext k
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_iff sk k).trans (keyword_beq_simple_iff k sk).symm)
  exact congrArg (List.any ks.toList) hfun

theorem matchesTag_simple_param (sk : SimpleKeyword) (hne : sk ≠ .mechanic .bloodthirstX)
    (pt : ParamKeywordTag) :
    (KeywordAbility.simple sk).matchesTag (.param pt) = false := by
  cases sk with
  | mechanic kw =>
    cases kw with
    | bloodthirstX => exact absurd rfl hne
    | _ => rfl
  | _ => rfl

theorem hasSimple_applyTextChanges (sk : SimpleKeyword) (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.hasSimple (HasTextChange.applyTextChanges tcs ks) sk =
      KeywordAbility.hasSimple ks sk := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == KeywordAbility.simple sk) =
        (k == KeywordAbility.simple sk) := by
    intro k
    change ((if tcs.isEmpty then k else _) == KeywordAbility.simple sk) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) sk =
    KeywordAbility.hasSimple ks sk
  split
  · rfl
  · rw [hasSimple_eq_any_list, hasSimple_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == KeywordAbility.simple sk) ∘ HasTextChange.applyTextChanges tcs) =
        (· == KeywordAbility.simple sk) := by
      funext k
      exact hsingle k
    rw [hcomp]

theorem countSimple_applyTextChanges (sk : SimpleKeyword) (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) sk =
      KeywordAbility.countSimple ks sk := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == KeywordAbility.simple sk) =
        (k == KeywordAbility.simple sk) := by
    intro k
    change ((if tcs.isEmpty then k else _) == KeywordAbility.simple sk) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) sk =
    KeywordAbility.countSimple ks sk
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == KeywordAbility.simple sk) = true then n + 1 else n) =
        (fun n k => if (k == KeywordAbility.simple sk) = true then n + 1 else n) := by
      funext n k; rw [hsingle k]
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

theorem hasSimple_iff_mem (sk : SimpleKeyword) (ks : Array KeywordAbility) :
    KeywordAbility.hasSimple ks sk = true ↔ KeywordAbility.simple sk ∈ ks := by
  rw [hasSimple_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_simple_iff k sk).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨KeywordAbility.simple sk, hmem, (keyword_beq_simple_iff (.simple sk) sk).mpr rfl⟩

theorem countSimple_pos_iff (sk : SimpleKeyword) (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks sk ↔ KeywordAbility.hasSimple ks sk = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasSimple ks sk with
    | true => rfl
    | false =>
      have hz := countSimple_eq_zero_of_not_hasSimple sk h
      omega
  · exact countSimple_pos_of_hasSimple sk

theorem add_simple_of_hasSimple (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    {ks : Array KeywordAbility} (h : KeywordAbility.hasSimple ks sk = true) :
    KeywordAbility.add ks (.simple sk) = ks := by
  unfold add
  have hcont : ks.contains (.simple sk) = true := h
  have hnc' : (KeywordAbility.simple sk).isCumulative = false := hnc
  simp [hnc', hcont]

theorem add_simple_hasSimple (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (ks : Array KeywordAbility) :
    KeywordAbility.hasSimple (KeywordAbility.add ks (.simple sk)) sk = true := by
  by_cases h : KeywordAbility.hasSimple ks sk = true
  · rw [add_simple_of_hasSimple sk hnc h]; exact h
  · have hfalse : ks.contains (.simple sk) = false := Bool.eq_false_iff.mpr h
    have hnc' : (KeywordAbility.simple sk).isCumulative = false := hnc
    rw [hasSimple_iff_mem]
    unfold add
    simp only [hnc', hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

theorem add_hasSimple_iff (sk : SimpleKeyword) (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasSimple (KeywordAbility.add ks k) sk = true ↔
      KeywordAbility.hasSimple ks sk = true ∨ k = .simple sk := by
  rw [hasSimple_iff_mem, hasSimple_iff_mem]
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
      · exact (hasSimple_iff_mem sk ks).mp hcont

theorem merge_simple_dup (sk : SimpleKeyword) (hnc : sk.isCumulative = false) :
    KeywordAbility.merge #[.simple sk] #[.simple sk] = #[.simple sk] := by
  have hhas : KeywordAbility.hasSimple #[.simple sk] sk = true :=
    (hasSimple_iff_mem sk _).mpr (by simp)
  unfold merge
  simp [add_simple_of_hasSimple sk hnc hhas]

theorem merge_simple_of_hasSimple (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    {ks : Array KeywordAbility} (h : KeywordAbility.hasSimple ks sk = true) :
    KeywordAbility.merge ks #[.simple sk] = ks := by
  unfold merge
  simp [add_simple_of_hasSimple sk hnc h]

private theorem foldl_add_hasSimple_iff (sk : SimpleKeyword) (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasSimple (xs.foldl add a) sk = true ↔
      KeywordAbility.hasSimple a sk = true ∨ KeywordAbility.simple sk ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasSimple_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

theorem merge_hasSimple_iff (sk : SimpleKeyword) (a b : Array KeywordAbility) :
    KeywordAbility.hasSimple (KeywordAbility.merge a b) sk = true ↔
      KeywordAbility.hasSimple a sk = true ∨ KeywordAbility.hasSimple b sk = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasSimple_iff, Array.mem_toList_iff, ← hasSimple_iff_mem]

theorem countSimple_add_simple_of_le_one (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    {ks : Array KeywordAbility} (hle : KeywordAbility.countSimple ks sk ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks (.simple sk)) sk = 1 := by
  by_cases h : KeywordAbility.hasSimple ks sk = true
  · rw [add_simple_of_hasSimple sk hnc h]
    have hpos := countSimple_pos_of_hasSimple sk h
    omega
  · have hfalse : KeywordAbility.hasSimple ks sk = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_eq_zero_of_not_hasSimple sk hfalse
    have hcont : ks.contains (.simple sk) = false := hfalse
    have hnc' : (KeywordAbility.simple sk).isCumulative = false := hnc
    unfold add
    simp only [hnc', hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_push, hz]
    have hbeq : (KeywordAbility.simple sk == KeywordAbility.simple sk) = true :=
      (keyword_beq_simple_iff (.simple sk) sk).mpr rfl
    simp [hbeq]

theorem countSimple_add_le_one (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks sk ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) sk ≤ 1 := by
  by_cases hk : (k == KeywordAbility.simple sk) = true
  · have heq : k = .simple sk := (keyword_beq_simple_iff k sk).mp hk
    subst heq
    rw [countSimple_add_simple_of_le_one sk hnc hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_push]
      have hkF : (k == KeywordAbility.simple sk) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

theorem countSimple_merge_le_one (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (a b : Array KeywordAbility) (hle : KeywordAbility.countSimple a sk ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) sk ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_le_one sk hnc a k hle)

private theorem foldl_merge_hasSimple_iff (sk : SimpleKeyword)
    (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility) :
    KeywordAbility.hasSimple (xss.foldl merge acc) sk = true ↔
      KeywordAbility.hasSimple acc sk = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasSimple ks sk = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasSimple_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hhas⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hhas⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hhas⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hhas)
      · exact Or.inr ⟨ys, hys, hhas⟩

theorem mergeAll_hasSimple_iff (sk : SimpleKeyword) (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasSimple (KeywordAbility.mergeAll kss) sk = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasSimple ks sk = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasSimple_iff]
  have hempty : KeywordAbility.hasSimple #[] sk = false := by
    simp [KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

theorem countSimple_mergeAll_le_one (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) sk ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc sk ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) sk ≤ 1 by
    exact this kss.toList #[] (by simp [KeywordAbility.countSimple])
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_le_one sk hnc acc ks hacc)

end KeywordAbility

namespace CounterKind

theorem mem_keywordCounters_of_granted (k : CounterKind) (kw : KeywordAbility)
    (h : k.grantedKeyword? = some kw) :
    (k, kw) ∈ CounterKind.keywordCounters := by
  unfold CounterKind.keywordCounters
  rw [List.mem_toArray, List.mem_filterMap]
  exact ⟨k, CounterKind.mem_all k, by rw [h]; rfl⟩

end CounterKind

/-! ### Generic Layer-6 & Keyword-Counter Lemmas for `SimpleKeyword` -/

namespace Game

/-- Single fold step matching `Game.expandedKeywordTriggers`'s body. -/
def expandKwTrigStep (acc : Array TriggeredAbility) (k : KeywordAbility) :
    Array TriggeredAbility :=
  match k with
  | .simple .exalted | .simple .decayed | .simple .myriad | .simple .undying
  | .simple (.mechanic .persist)
  | .simple (.mechanic .battleCry) | .simple (.mechanic .melee)
  | .simple (.mechanic .storm) | .simple (.mechanic .increment)
  | .simple (.mechanic .gravestorm) | .simple (.mechanic .evolve)
  | .simple (.mechanic .ingest) | .simple (.mechanic .mentor)
  | .simple (.mechanic .jobSelect) | .simple (.mechanic .forMirrodin)
  | .simple (.mechanic .dethrone) | .simple (.mechanic .flanking)
  | .simple (.mechanic .provoke)
  | .simple (.mechanic .training) | .simple (.mechanic .ravenous)
  | .simple (.mechanic .soulbond) | .simple (.mechanic .exploit)
  | .simple (.mechanic .haunt)
  | .demonstrate | .livingWeapon
  | .squad _ | .suspend _ _ | .replicate _ | .cumulativeUpkeep _
  | .evoke _ | .champion _ | .echo _ | .partnerWith _ | .recover _
  | .counted .hideaway _ | .counted .vanishing _ | .counted .firebending _
  | .firebendingX _
  | .counted .annihilator _ | .annihilatorX _ | .counted .graft _ | .counted .modular _
  | .counted .afterlife _ | .counted .bushido _ | .counted .poisonous _
  | .counted .frenzy _ | .counted .afflict _ | .counted .rampage _
  | .counted .soulshift _ | .counted .fading _ | .counted .fabricate _
  | .counted .renown _ | .counted .mobilize _ | .mobilizeX _ | .gift _ =>
    acc ++ (KeywordAbility.expand k).triggeredAbilities
  | _ => acc

theorem expandKwTrigStep_eq_or (acc : Array TriggeredAbility) (k : KeywordAbility) :
    expandKwTrigStep acc k = acc ∨
      expandKwTrigStep acc k = acc ++ (KeywordAbility.expand k).triggeredAbilities := by
  cases k with
  | simple sk =>
    cases sk with
    | exalted | decayed | myriad | undying => exact Or.inr rfl
    | mechanic mk =>
      cases mk with
      | persist | battleCry | melee | storm | increment | gravestorm | evolve | ingest
      | mentor | jobSelect | forMirrodin | dethrone | flanking | training | ravenous
      | soulbond | exploit | provoke | haunt => exact Or.inr rfl
      | _ => exact Or.inl rfl
    | _ => exact Or.inl rfl
  | demonstrate | livingWeapon | squad _ | suspend _ _ | replicate _ | cumulativeUpkeep _
  | evoke _ | champion _ | echo _ | partnerWith _ | recover _ | firebendingX _ | annihilatorX _ | mobilizeX _ | gift _ =>
    exact Or.inr rfl
  | counted ck _ =>
    cases ck with
    | hideaway | vanishing | firebending | annihilator | graft | modular | afterlife
    | bushido | poisonous | frenzy | afflict | rampage | soulshift | fading | fabricate
    | renown | mobilize => exact Or.inr rfl
    | _ => exact Or.inl rfl
  | _ => exact Or.inl rfl

theorem expandKwTrigStep_append (a b : Array TriggeredAbility) (k : KeywordAbility) :
    expandKwTrigStep (a ++ b) k = a ++ expandKwTrigStep b k := by
  cases k with
  | simple sk =>
    cases sk with
    | exalted | decayed | myriad | undying => exact Array.append_assoc
    | mechanic mk =>
      cases mk with
      | persist | battleCry | melee | storm | increment | gravestorm | evolve | ingest
      | mentor | jobSelect | forMirrodin | dethrone | flanking | training | ravenous
      | soulbond | exploit | provoke | haunt => exact Array.append_assoc
      | _ => rfl
    | _ => rfl
  | demonstrate | livingWeapon | squad _ | suspend _ _ | replicate _ | cumulativeUpkeep _
  | evoke _ | champion _ | echo _ | partnerWith _ | recover _ | firebendingX _ | annihilatorX _ | mobilizeX _ | gift _ =>
    exact Array.append_assoc
  | counted ck _ =>
    cases ck with
    | hideaway | vanishing | firebending | annihilator | graft | modular | afterlife
    | bushido | poisonous | frenzy | afflict | rampage | soulshift | fading | fabricate
    | renown | mobilize => exact Array.append_assoc
    | _ => rfl
  | _ => rfl

theorem expandedKeywordTriggers_eq_foldl (ks : Array KeywordAbility) :
    expandedKeywordTriggers ks = ks.foldl expandKwTrigStep #[] := rfl

theorem expandedKeywordTriggers_empty : expandedKeywordTriggers #[] = #[] := by
  rw [expandedKeywordTriggers_eq_foldl, ← Array.foldl_toList]
  simp only [List.foldl_nil]

private theorem expandedKeywordTriggers_foldl_shift (xs : List KeywordAbility)
    (acc : Array TriggeredAbility) :
    xs.foldl expandKwTrigStep acc = acc ++ xs.foldl expandKwTrigStep #[] := by
  induction xs generalizing acc with
  | nil => simp only [List.foldl_nil, Array.append_empty]
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (expandKwTrigStep #[] k)]
    have hstep : expandKwTrigStep acc k = acc ++ expandKwTrigStep #[] k := by
      simpa only [Array.append_empty] using expandKwTrigStep_append acc #[] k
    rw [hstep, Array.append_assoc]

theorem expandedKeywordTriggers_append_shared (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b := by
  rw [expandedKeywordTriggers_eq_foldl, expandedKeywordTriggers_eq_foldl,
    expandedKeywordTriggers_eq_foldl, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  exact expandedKeywordTriggers_foldl_shift b.toList _

theorem expandedKeywordTriggers_singleton_eq_empty_or_expand (k : KeywordAbility) :
    expandedKeywordTriggers #[k] = #[] ∨
      expandedKeywordTriggers #[k] = (KeywordAbility.expand k).triggeredAbilities := by
  have h1 : expandedKeywordTriggers #[k] = expandKwTrigStep #[] k := by
    rw [expandedKeywordTriggers_eq_foldl, ← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
  rw [h1]
  rcases expandKwTrigStep_eq_or #[] k with h0 | h2
  · exact Or.inl h0
  · exact Or.inr (h2.trans Array.empty_append)

theorem expandedKeywordTriggers_filter_of_singleton (sk : SimpleKeyword)
    (trig : TriggeredAbility) (isTrig : TriggeredAbility → Bool)
    (hsing : expandKwTrigStep #[] (.simple sk) = #[trig])
    (his : isTrig trig = true)
    (hnon : ∀ k : KeywordAbility, k ≠ .simple sk → (expandKwTrigStep #[] k).filter isTrig = #[])
    (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter isTrig =
      Array.replicate (KeywordAbility.countSimple ks sk) trig := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filter isTrig =
        Array.replicate (KeywordAbility.countSimple xs.toArray sk) trig by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_shared, KeywordAbility.countSimple_append]
    have hfApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filter isTrig = u.filter isTrig ++ v.filter isTrig := fun u v => by
      apply Array.ext'; simp
    rw [hfApp, ih]
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStep #[] k := by
      rw [expandedKeywordTriggers_eq_foldl]; rfl
    rw [hsingle]
    by_cases hsk : k = .simple sk
    · subst hsk
      have hc1 : KeywordAbility.countSimple #[.simple sk] sk = 1 := by
        have hbeq : (KeywordAbility.simple sk == KeywordAbility.simple sk) = true :=
          (keyword_beq_simple_iff (.simple sk) sk).mpr rfl
        simp [KeywordAbility.countSimple, hbeq]
      rw [hsing, hc1]
      apply Array.ext'
      rw [Array.toList_append, Array.toList_filter, Array.toList_replicate, Array.toList_replicate,
        Nat.add_comm 1, List.replicate_succ]
      change List.filter isTrig [trig] ++ _ = _
      rw [List.filter_cons, his]
      rfl
    · have h0 := hnon k hsk
      have hc0 : KeywordAbility.countSimple #[k] sk = 0 := by
        apply KeywordAbility.countSimple_eq_zero_of_not_hasSimple sk
        apply Bool.eq_false_iff.mpr
        intro hhas
        have hmem := (KeywordAbility.hasSimple_iff_mem sk #[k]).mp hhas
        simp at hmem
        exact hsk hmem.symm
      rw [h0, hc0, Nat.zero_add, Array.empty_append]

/-- Fast 2-field classifier for `whenever` triggers whose pattern is `TriggerPattern.attacks`. -/
def isWheneverAttacksTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern with
  | .whenever, .attacks .. => true
  | _, _ => false

/-- Fast 2-field classifier for `whenever` triggers whose pattern is `TriggerPattern.attacksWithGreaterPower`. -/
def isWheneverAttacksWithGreaterPowerTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern with
  | .whenever, .attacksWithGreaterPower .. => true
  | _, _ => false

/-- Fast 2-field classifier for `whenever` triggers whose pattern is `TriggerPattern.becomesBlockedBy`. -/
def isWheneverBecomesBlockedByTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern with
  | .whenever, .becomesBlockedBy .. => true
  | _, _ => false

private theorem array_filter_eq_empty_of_all_not {α : Type} (xs : Array α) (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true)
    (hall : xs.toList.all (fun x => !q x) = true) :
    xs.filter p = #[] := by
  apply Array.ext'
  rw [Array.toList_filter]
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  have hnq : (!q x) = true := (List.all_eq_true.mp hall) x hx
  cases hp : p x with
  | false => simp
  | true =>
    have hq := hpq x hp
    rw [hq] at hnq
    exact Bool.noConfusion hnq

/-- O(1) elimination for any `isTrig` recognizer matching only `whenever` + `.attacks` triggers:
discharges all ~130 non-`.attacks` `KeywordAbility` constructors once here, leaving callers with
only the 12 `.whenever`/`.attacks` keyword constructors. -/
theorem expandKwTrigStep_filter_empty_of_wheneverAttacks (isTrig : TriggeredAbility → Bool)
    (hpat : ∀ tr, isTrig tr = true → isWheneverAttacksTrigger tr = true)
    (k : KeywordAbility)
    (h_exalted : k = .simple .exalted → (KeywordAbility.expand (.simple .exalted)).triggeredAbilities.filter isTrig = #[])
    (h_myriad : k = .simple .myriad → (KeywordAbility.expand (.simple .myriad)).triggeredAbilities.filter isTrig = #[])
    (h_battleCry : k = .simple (.mechanic .battleCry) → (KeywordAbility.expand (.simple (.mechanic .battleCry))).triggeredAbilities.filter isTrig = #[])
    (h_melee : k = .simple (.mechanic .melee) → (KeywordAbility.expand (.simple (.mechanic .melee))).triggeredAbilities.filter isTrig = #[])
    (h_mentor : k = .simple (.mechanic .mentor) → (KeywordAbility.expand (.simple (.mechanic .mentor))).triggeredAbilities.filter isTrig = #[])
    (h_dethrone : k = .simple (.mechanic .dethrone) → (KeywordAbility.expand (.simple (.mechanic .dethrone))).triggeredAbilities.filter isTrig = #[])
    (h_provoke : k = .simple (.mechanic .provoke) → (KeywordAbility.expand (.simple (.mechanic .provoke))).triggeredAbilities.filter isTrig = #[])
    (h_firebending : ∀ n, k = .counted .firebending n → (KeywordAbility.expand (.counted .firebending n)).triggeredAbilities.filter isTrig = #[])
    (h_firebendingX : ∀ x, k = .firebendingX x → (KeywordAbility.expand (.firebendingX x)).triggeredAbilities.filter isTrig = #[])
    (h_annihilator : ∀ n, k = .counted .annihilator n → (KeywordAbility.expand (.counted .annihilator n)).triggeredAbilities.filter isTrig = #[])
    (h_mobilize : ∀ n, k = .counted .mobilize n → (KeywordAbility.expand (.counted .mobilize n)).triggeredAbilities.filter isTrig = #[])
    (h_mobilizeX : ∀ x, k = .mobilizeX x → (KeywordAbility.expand (.mobilizeX x)).triggeredAbilities.filter isTrig = #[])
    (h_annihilatorX : ∀ x, k = .annihilatorX x → (KeywordAbility.expand (.annihilatorX x)).triggeredAbilities.filter isTrig = #[]) :
    (expandKwTrigStep #[] k).filter isTrig = #[] := by
  rcases expandKwTrigStep_eq_or #[] k with h0 | h1
  · rw [h0]; rfl
  · rw [h1, Array.empty_append]
    cases k with
    | simple sk =>
      cases sk with
      | exalted => exact h_exalted rfl
      | myriad => exact h_myriad rfl
      | mechanic mk =>
        cases mk with
        | battleCry => exact h_battleCry rfl
        | melee => exact h_melee rfl
        | mentor => exact h_mentor rfl
        | dethrone => exact h_dethrone rfl
        | provoke => exact h_provoke rfl
        | _ => exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksTrigger hpat rfl
      | playtest pk =>
        cases pk with
        | annihinfect =>
          exfalso
          have hno : expandKwTrigStep #[] (.simple (.playtest .annihinfect)) = #[] := rfl
          rw [hno] at h1
          exact nomatch h1
        | _ => exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksTrigger hpat rfl
      | _ => exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksTrigger hpat rfl
    | playtest pk =>
      cases pk <;> exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksTrigger hpat rfl
    | firebendingX x => exact h_firebendingX x rfl
    | annihilatorX x => exact h_annihilatorX x rfl
    | mobilizeX x => exact h_mobilizeX x rfl
    | counted ck n =>
      cases ck with
      | firebending => exact h_firebending n rfl
      | annihilator => exact h_annihilator n rfl
      | mobilize => exact h_mobilize n rfl
      | _ => exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksTrigger hpat rfl
    | mayhem cost =>
      have hno : expandKwTrigStep #[] (.mayhem cost) = #[] := rfl
      rw [hno, Array.empty_append] at h1
      rw [← h1]; rfl
    | _ => exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksTrigger hpat rfl

/-- O(1) elimination for any `isTrig` recognizer matching only `whenever` + `.attacksWithGreaterPower`
triggers (`Keyword.training` is the sole keyword emitting this pattern). -/
theorem expandKwTrigStep_filter_empty_of_wheneverAttacksWithGreaterPower
    (isTrig : TriggeredAbility → Bool)
    (hpat : ∀ tr, isTrig tr = true → isWheneverAttacksWithGreaterPowerTrigger tr = true)
    (k : KeywordAbility) (hnon : k ≠ .simple (.mechanic .training)) :
    (expandKwTrigStep #[] k).filter isTrig = #[] := by
  rcases expandKwTrigStep_eq_or #[] k with h0 | h1
  · rw [h0]; rfl
  · rw [h1, Array.empty_append]
    cases k with
    | simple sk =>
      cases sk with
      | mechanic mk =>
        cases mk with
        | training => exact absurd rfl hnon
        | _ => exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksWithGreaterPowerTrigger hpat rfl
      | playtest pk =>
        cases pk <;> exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksWithGreaterPowerTrigger hpat rfl
      | _ => exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksWithGreaterPowerTrigger hpat rfl
    | playtest pk =>
      cases pk <;> exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksWithGreaterPowerTrigger hpat rfl
    | counted ck _ =>
      cases ck <;> exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksWithGreaterPowerTrigger hpat rfl
    | mayhem cost =>
      have hno : expandKwTrigStep #[] (.mayhem cost) = #[] := rfl
      rw [hno, Array.empty_append] at h1
      rw [← h1]; rfl
    | _ => exact array_filter_eq_empty_of_all_not _ isTrig isWheneverAttacksWithGreaterPowerTrigger hpat rfl

/-- O(1) elimination for any `isTrig` recognizer matching only `whenever` + `.becomesBlockedBy`
triggers (`Keyword.flanking` is the sole keyword emitting this pattern). -/
theorem expandKwTrigStep_filter_empty_of_wheneverBecomesBlockedBy
    (isTrig : TriggeredAbility → Bool)
    (hpat : ∀ tr, isTrig tr = true → isWheneverBecomesBlockedByTrigger tr = true)
    (k : KeywordAbility) (hnon : k ≠ .simple (.mechanic .flanking)) :
    (expandKwTrigStep #[] k).filter isTrig = #[] := by
  rcases expandKwTrigStep_eq_or #[] k with h0 | h1
  · rw [h0]; rfl
  · rw [h1, Array.empty_append]
    cases k with
    | simple sk =>
      cases sk with
      | mechanic mk =>
        cases mk with
        | flanking => exact absurd rfl hnon
        | _ => exact array_filter_eq_empty_of_all_not _ isTrig isWheneverBecomesBlockedByTrigger hpat rfl
      | playtest pk =>
        cases pk <;> exact array_filter_eq_empty_of_all_not _ isTrig isWheneverBecomesBlockedByTrigger hpat rfl
      | _ => exact array_filter_eq_empty_of_all_not _ isTrig isWheneverBecomesBlockedByTrigger hpat rfl
    | playtest pk =>
      cases pk <;> exact array_filter_eq_empty_of_all_not _ isTrig isWheneverBecomesBlockedByTrigger hpat rfl
    | counted ck _ =>
      cases ck <;> exact array_filter_eq_empty_of_all_not _ isTrig isWheneverBecomesBlockedByTrigger hpat rfl
    | mayhem cost =>
      have hno : expandKwTrigStep #[] (.mayhem cost) = #[] := rfl
      rw [hno, Array.empty_append] at h1
      rw [← h1]; rfl
    | _ => exact array_filter_eq_empty_of_all_not _ isTrig isWheneverBecomesBlockedByTrigger hpat rfl

theorem expandedKeywordTriggers_replicate_empty (kw : KeywordAbility)
    (hempty : expandedKeywordTriggers #[kw] = #[]) (n : Nat) :
    expandedKeywordTriggers (Array.replicate n kw) = #[] := by
  unfold expandedKeywordTriggers at hempty ⊢
  rw [← Array.foldl_toList, Array.toList_replicate]
  rw [← Array.foldl_toList] at hempty
  simp only [List.foldl_cons, List.foldl_nil] at hempty
  induction n with
  | zero => simp only [List.replicate_zero, List.foldl_nil]
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons, hempty]
    exact ih

private theorem counterBag_count_eq_zero_of_isEmpty {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasSimple (sk : SimpleKeyword) (ck : CounterKind)
    (hnc : sk.isCumulative = false) (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = KeywordAbility.simple sk ↔ p.1 = ck) :
    KeywordAbility.hasSimple
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) sk = true ↔
      KeywordAbility.hasSimple acc sk = true ∨
        ((ck, KeywordAbility.simple sk) ∈ entries ∧ 0 < o.status.counterCount ck) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = KeywordAbility.simple sk ↔ q.1 = ck :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = KeywordAbility.simple sk ↔ k = ck := huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasSimple_iff]
      by_cases hk : k = ck
      · subst hk
        have hkw : kw = KeywordAbility.simple sk := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasSimple #[KeywordAbility.simple sk] sk = true :=
          (KeywordAbility.hasSimple_iff_mem sk _).mpr (by simp)
        have hnc' : (KeywordAbility.simple sk).isCumulative = false := hnc
        simp only [hnc', Bool.false_eq_true, ↓reduceIte, hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ KeywordAbility.simple sk := fun h => hk (hp.mp h)
        have hnePair : (ck, KeywordAbility.simple sk) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hno : KeywordAbility.hasSimple
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) sk =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hhas
          rw [KeywordAbility.hasSimple_iff_mem] at hhas
          split at hhas
          · exact hkw (Array.eq_of_mem_replicate hhas).symm
          · rw [← Array.mem_toList_iff] at hhas
            simp only [List.mem_singleton] at hhas
            exact hkw hhas.symm
        simp only [hno, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = ck
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount k) := hcnt
        simp [hnotpos]
      · have hnePair : (ck, KeywordAbility.simple sk) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

theorem keywordCounterAbilities_hasSimple_iff (sk : SimpleKeyword) (ck : CounterKind)
    (hnc : sk.isCumulative = false)
    (huniqCk : ∀ k : CounterKind, k.grantedKeyword? = some (.simple sk) ↔ k = ck)
    (hmem : (ck, KeywordAbility.simple sk) ∈ CounterKind.keywordCounters)
    (o : GameObject) :
    KeywordAbility.hasSimple (keywordCounterAbilities o) sk = true ↔
      0 < o.status.counterCount ck := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount ck = 0 := counterBag_count_eq_zero_of_isEmpty hemp ck
    simp [KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList,
        p.2 = KeywordAbility.simple sk ↔ p.1 = ck := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        exact ⟨fun h => (huniqCk k).mp (h ▸ hgk), fun h => by
          have := (huniqCk k).mpr h
          rw [hgk] at this
          exact Option.some.inj this⟩
    rw [foldl_keywordCounters_hasSimple sk ck hnc o CounterKind.keywordCounters.toList #[] huniq]
    have hmemL : (ck, KeywordAbility.simple sk) ∈ CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr hmem
    simp [KeywordAbility.hasSimple, hmemL]

theorem keywordCounterAbilities_countSimple_le_one (sk : SimpleKeyword)
    (hnc : sk.isCumulative = false) (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) sk ≤ 1 := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.countSimple]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        KeywordAbility.countSimple acc sk ≤ 1 →
        KeywordAbility.countSimple
          (entries.foldl (fun acc (k, kw) =>
            let cnt := o.status.counterCount k
            if cnt > 0 then
              let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
              KeywordAbility.merge acc kwArr
            else acc) acc) sk ≤ 1 by
      exact this CounterKind.keywordCounters.toList #[] (by simp [KeywordAbility.countSimple])
    intro entries
    induction entries with
    | nil => intro acc hacc; exact hacc
    | cons p rest ih =>
      intro acc hacc
      rcases p with ⟨k, kw⟩
      simp only [List.foldl_cons]
      apply ih
      split
      · exact KeywordAbility.countSimple_merge_le_one sk hnc acc _ hacc
      · exact hacc

theorem keywordCounterAbilities_countSimple_of_counter (sk : SimpleKeyword) (ck : CounterKind)
    (hnc : sk.isCumulative = false)
    (huniqCk : ∀ k : CounterKind, k.grantedKeyword? = some (.simple sk) ↔ k = ck)
    (hmem : (ck, KeywordAbility.simple sk) ∈ CounterKind.keywordCounters)
    (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) sk =
      if 0 < o.status.counterCount ck then 1 else 0 := by
  have hle := keywordCounterAbilities_countSimple_le_one sk hnc o
  by_cases hpos : 0 < o.status.counterCount ck
  · simp only [hpos, ↓reduceIte]
    have hhas := (keywordCounterAbilities_hasSimple_iff sk ck hnc huniqCk hmem o).mpr hpos
    have hgt := (KeywordAbility.countSimple_pos_iff sk _).mpr hhas
    omega
  · simp only [hpos, ↓reduceIte]
    have hhas : KeywordAbility.hasSimple (keywordCounterAbilities o) sk = false :=
      Bool.eq_false_iff.mpr (fun h => hpos ((keywordCounterAbilities_hasSimple_iff sk ck hnc huniqCk hmem o).mp h))
    exact KeywordAbility.countSimple_eq_zero_of_not_hasSimple sk hhas

theorem keywordCounterAbilities_hasSimple_false (sk : SimpleKeyword)
    (hne : ∀ k : CounterKind, k.grantedKeyword? ≠ some (.simple sk))
    (o : GameObject) :
    KeywordAbility.hasSimple (keywordCounterAbilities o) sk = false := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.hasSimple]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnoMem : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ KeywordAbility.simple sk := by
      intro p hp heq
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        exact hne k (heq ▸ hgk)
    suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ entries, p.2 ≠ KeywordAbility.simple sk) →
        KeywordAbility.hasSimple acc sk = false →
        KeywordAbility.hasSimple
          (entries.foldl (fun acc (k, kw) =>
            let cnt := o.status.counterCount k
            if cnt > 0 then
              let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
              KeywordAbility.merge acc kwArr
            else acc) acc) sk = false by
      exact this CounterKind.keywordCounters.toList #[] hnoMem (by simp [KeywordAbility.hasSimple])
    intro entries
    induction entries with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hall hacc
      rcases p with ⟨k, kw⟩
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      split
      · apply Bool.eq_false_iff.mpr
        intro hhas
        rcases (KeywordAbility.merge_hasSimple_iff sk acc _).mp hhas with h1 | h2
        · rw [hacc] at h1; cases h1
        · rw [KeywordAbility.hasSimple_iff_mem] at h2
          have hkw := hall (k, kw) List.mem_cons_self
          split at h2
          · exact hkw (Array.eq_of_mem_replicate h2).symm
          · rw [← Array.mem_toList_iff] at h2
            simp only [List.mem_singleton] at h2
            exact hkw h2.symm
      · exact hacc

theorem keywordCounterAbilities_countSimple_zero (sk : SimpleKeyword)
    (hne : ∀ k : CounterKind, k.grantedKeyword? ≠ some (.simple sk))
    (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) sk = 0 :=
  KeywordAbility.countSimple_eq_zero_of_not_hasSimple sk
    (keywordCounterAbilities_hasSimple_false sk hne o)

private def resolveProtStepSimple (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem resolveProtStepSimple_hasSimple (sk : SimpleKeyword) (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasSimple (resolveProtStepSimple src cmdId? dropUnchosen acc k) sk =
      (KeywordAbility.hasSimple acc sk || (k == KeywordAbility.simple sk)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) sk =
        KeywordAbility.hasSimple a sk := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, KeywordAbility.hasSimple_push]
        change (KeywordAbility.hasSimple a sk || false) = KeywordAbility.hasSimple a sk
        exact Bool.or_false _
  unfold resolveProtStepSimple
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == KeywordAbility.simple sk) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
      | none =>
        dsimp only; split
        · rfl
        · rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
        | none =>
          dsimp only; split
          · rfl
          · rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
      | _ => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
        | none =>
          dsimp only; split
          · rfl
          · rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
      | _ => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only; split
        · rfl
        · rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
    | _ => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == KeywordAbility.simple sk) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
          | none =>
            dsimp only; split
            · rfl
            · rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
        | _ => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
          | none =>
            dsimp only; split
            · rfl
            · rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
        | _ => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
      | _ => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
    | none => dsimp only; rw [KeywordAbility.hasSimple_push]; exact Bool.or_false _
  | _ => exact KeywordAbility.hasSimple_push acc _ sk

private theorem resolveProtectionKeywords_foldl_hasSimple (sk : SimpleKeyword) (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasSimple (ks.foldl (resolveProtStepSimple src cmdId? dropUnchosen) acc) sk =
      (KeywordAbility.hasSimple acc sk || ks.any (· == KeywordAbility.simple sk)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepSimple_hasSimple, Bool.or_assoc]

theorem resolveProtectionKeywords_hasSimple (sk : SimpleKeyword) (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) sk =
      KeywordAbility.hasSimple ks sk := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepSimple src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasSimple, KeywordAbility.hasSimple_eq_any_list ks sk]
  have hempty : KeywordAbility.hasSimple #[] sk = false := by
    simp [KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepSimple_countSimple (sk : SimpleKeyword) (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (resolveProtStepSimple src cmdId? dropUnchosen acc k) sk =
      KeywordAbility.countSimple acc sk +
        if (k == KeywordAbility.simple sk) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) sk =
        KeywordAbility.countSimple a sk := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, KeywordAbility.countSimple_push]
        change KeywordAbility.countSimple a sk + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepSimple
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == KeywordAbility.simple sk) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
      | none =>
        dsimp only; split
        · rfl
        · rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
        | none =>
          dsimp only; split
          · rfl
          · rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
        | none =>
          dsimp only; split
          · rfl
          · rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only; split
        · rfl
        · rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == KeywordAbility.simple sk) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
          | none =>
            dsimp only; split
            · rfl
            · rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
          | none =>
            dsimp only; split
            · rfl
            · rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
    | none => dsimp only; rw [KeywordAbility.countSimple_push]; exact Nat.add_zero _
  | _ => exact KeywordAbility.countSimple_push acc _ sk

private theorem resolveProtectionKeywords_foldl_countSimple (sk : SimpleKeyword)
    (src : GameObject) (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepSimple src cmdId? dropUnchosen) acc) sk =
      KeywordAbility.countSimple acc sk +
        ks.foldl (fun n k => if k == KeywordAbility.simple sk then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepSimple_countSimple]
    by_cases hk : (k == KeywordAbility.simple sk) = true
    · simp only [hk, ↓reduceIte]
      rw [KeywordAbility.list_countSimple_foldl sk rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

theorem resolveProtectionKeywords_countSimple (sk : SimpleKeyword) (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) sk =
      KeywordAbility.countSimple ks sk := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepSimple src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

theorem baseKeywordsWithCounters_lki_hasSimple (sk : SimpleKeyword) (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasSimple (g.baseKeywordsWithCounters o) sk =
      KeywordAbility.hasSimple o.printed.keywords sk := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasSimple sk o o.printed.keywords false

theorem baseKeywordsWithCounters_faceDown_hasSimple_of_counter (sk : SimpleKeyword)
    (ck : CounterKind) (hnc : sk.isCumulative = false)
    (huniqCk : ∀ k : CounterKind, k.grantedKeyword? = some (.simple sk) ↔ k = ck)
    (hmem : (ck, KeywordAbility.simple sk) ∈ CounterKind.keywordCounters)
    (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasSimple (g.baseKeywordsWithCounters o) sk = true ↔
      0 < o.status.counterCount ck := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasSimple_iff sk ck hnc huniqCk hmem o

theorem baseKeywordsWithCounters_faceDown_hasSimple_false (sk : SimpleKeyword)
    (hne : ∀ k : CounterKind, k.grantedKeyword? ≠ some (.simple sk))
    (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasSimple (g.baseKeywordsWithCounters o) sk = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasSimple_false sk hne o

theorem baseKeywordsWithCounters_faceUp_hasSimple_of_counter (sk : SimpleKeyword)
    (ck : CounterKind) (hnc : sk.isCumulative = false)
    (huniqCk : ∀ k : CounterKind, k.grantedKeyword? = some (.simple sk) ↔ k = ck)
    (hmem : (ck, KeywordAbility.simple sk) ∈ CounterKind.keywordCounters)
    (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasSimple (g.baseKeywordsWithCounters o) sk = true ↔
      KeywordAbility.hasSimple (g.baseCard o).keywords sk = true ∨
        0 < o.status.counterCount ck := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasSimple_iff, resolveProtectionKeywords_hasSimple,
    keywordCounterAbilities_hasSimple_iff sk ck hnc huniqCk hmem]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.hasSimple_applyTextChanges]

theorem baseKeywordsWithCounters_faceUp_hasSimple_noCounter (sk : SimpleKeyword)
    (hne : ∀ k : CounterKind, k.grantedKeyword? ≠ some (.simple sk))
    (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasSimple (g.baseKeywordsWithCounters o) sk =
      KeywordAbility.hasSimple (g.baseCard o).keywords sk := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  apply Bool.eq_iff_iff.mpr
  rw [KeywordAbility.merge_hasSimple_iff, resolveProtectionKeywords_hasSimple,
    keywordCounterAbilities_hasSimple_false sk hne]
  simp only [Bool.false_eq_true, or_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.hasSimple_applyTextChanges]

theorem hasSimpleKeyword_lkiSnapshot (sk : SimpleKeyword) (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasSimpleKeyword o sk = KeywordAbility.hasSimple o.printed.keywords sk := by
  unfold hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasSimple sk o o.printed.keywords false

theorem applyLayer6Removal_all_hasSimple (sk : SimpleKeyword) (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasSimple (applyLayer6Removal trackKw isOnBf .all st).kw sk = false := by
  simp [applyLayer6Removal, KeywordAbility.hasSimple]

theorem applyLayer6Removal_loseIndestructible_hasSimple (sk : SimpleKeyword)
    (hne : sk ≠ .indestructible) (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasSimple (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw sk =
      KeywordAbility.hasSimple st.kw sk := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasSimple_iff_mem, KeywordAbility.hasSimple_iff_mem, Array.mem_filter]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have hneq : (KeywordAbility.simple sk == Keyword.indestructible) = false :=
      Bool.eq_false_iff.mpr (fun heq => hne (KeywordAbility.simple.inj ((keyword_beq_simple_iff _ _).mp heq)))
    simp [bne, hneq]
  · rfl

theorem applyLayer6Removal_loseSimple_hasSimple (sk : SimpleKeyword) (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : KeywordAbility.simple sk ∈ ks) :
    KeywordAbility.hasSimple (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw sk =
      false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hhas
  rw [KeywordAbility.hasSimple_iff_mem, Array.mem_filter] at hhas
  rcases hhas with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep (KeywordAbility.simple sk) (Array.mem_toList_iff.mpr hmem)
  have hself : (KeywordAbility.simple sk == KeywordAbility.simple sk) = true :=
    (keyword_beq_simple_iff (.simple sk) sk).mpr rfl
  exact hbad hself

theorem applyLayer6Removal_loseKeywords_preserves_simple (sk : SimpleKeyword)
    (trackKw isOnBf : Bool) (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : KeywordAbility.simple sk ∉ ks) :
    KeywordAbility.hasSimple (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw sk =
      KeywordAbility.hasSimple st.kw sk := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasSimple_iff_mem, KeywordAbility.hasSimple_iff_mem, Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk' =>
        have hsk : sk' = sk := (simpleKeyword_beq_iff sk' sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

theorem applyLayer6Removal_countSimple_le (sk : SimpleKeyword) (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw sk ≤
      KeywordAbility.countSimple st.kw sk := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact KeywordAbility.array_filter_countSimple_le sk st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact KeywordAbility.array_filter_countSimple_le sk st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] sk ≤ _
    exact Nat.zero_le _

theorem applyLayer6Entry_hasSimple_of_addSimple (sk : SimpleKeyword) (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasSimple e.addKw sk = true) :
    KeywordAbility.hasSimple (applyLayer6Entry mode true isOnBf tsOf cur e).kw sk = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasSimple_iff sk _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasSimple_iff sk _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasSimple_iff sk _ _).mpr (Or.inr hadd)

theorem applyLayer6Entry_countSimple_le_one (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw sk ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw sk ≤ 1 := by
  have hbase : KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf e.rem cur).kw sk ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_le sk trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords => exact KeywordAbility.countSimple_merge_le_one sk hnc _ _ hbase
  | statics =>
    cases trackKw with
    | true => exact KeywordAbility.countSimple_merge_le_one sk hnc _ _ hbase
    | false => exact hbase
  | full => exact KeywordAbility.countSimple_merge_le_one sk hnc _ _ hbase

theorem mkLayer6InitState_masked_hasSimple (sk : SimpleKeyword) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw sk = false := by
  unfold mkLayer6InitState
  simp only [↓reduceIte]
  split
  · simp [KeywordAbility.hasSimple]; rfl
  · simp [KeywordAbility.hasSimple]

theorem mkLayer6InitState_faceUp_hasSimple (sk : SimpleKeyword) (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw sk = KeywordAbility.hasSimple bc.keywords sk := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_hasSimple]
  split
  · rfl
  · exact KeywordAbility.hasSimple_applyTextChanges sk oTcs bc.keywords

theorem mkLayer6InitState_countSimple_le (sk : SimpleKeyword) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw sk ≤
      KeywordAbility.countSimple bc.keywords sk := by
  unfold mkLayer6InitState
  dsimp only
  split
  · dsimp only
    split
    · change (if (KeywordAbility.ward (CostSpec.ofMana (ManaCost.ofGeneric 2)) == KeywordAbility.simple sk) = true then 1 else 0) ≤ _
      have hne : (KeywordAbility.ward (CostSpec.ofMana (ManaCost.ofGeneric 2)) == KeywordAbility.simple sk) = false := rfl
      rw [hne]; exact Nat.zero_le _
    · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges]
        exact Nat.le_refl _

theorem finalizeLayer6State_countSimple_le (sk : SimpleKeyword) (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw sk ≤
      KeywordAbility.countSimple st.kw sk := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.countSimple st'.kw sk ≤ KeywordAbility.countSimple st.kw sk := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_le sk true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

theorem evalLayer6Loop_countSimple_le_one (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw sk ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw sk ≤
      1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_le_one sk hnc mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

theorem runLayer6Entries_countSimple_le_one (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (needStaticsTs : Bool) (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (oObjTs : Unit → Nat × Nat) (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw sk ≤
      KeywordAbility.countSimple s.kw sk)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw sk ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw sk ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_le_one sk hnc mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_le_one sk hnc mode trackKw isOnBf _ entryApplies _ _
          initState hle)

theorem evalLayer6Aux_countSimple_le_one (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (g : Game) (needStaticsTs : Bool) (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) sk ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw sk ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple (evalLayer6Step g needStaticsTs mode evalPeer? o).kw sk ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc : (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
          g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_le_one sk hnc
      · intro s
        exact finalizeLayer6State_countSimple_le sk g mode _ o _ _ _ _ s
      · have hkwEq : ∀ (c : Bool) (st : Layer6State) (f : Nat → StaticAbility × (Nat × Nat) → StaticAbility × (Nat × Nat)),
            (if c then { st with staticsWithTs := st.staticsWithTs.mapIdx f } else st).kw = st.kw :=
          fun c _ _ => by cases c <;> rfl
        rw [hkwEq]
        exact Nat.le_trans
          (mkLayer6InitState_countSimple_le sk mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

theorem evalLayer6Fast_countSimple_le_one (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) sk ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw sk ≤ 1 :=
  evalLayer6Aux_countSimple_le_one sk hnc g false .full 2 o hle

theorem evalLayer6_countSimple_le_one (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) sk ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw sk ≤ 1 :=
  evalLayer6Aux_countSimple_le_one sk hnc g true .full 2 o hle

theorem currentKeywords_countSimple_le_one (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) sk ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) sk ≤ 1 :=
  evalLayer6Aux_countSimple_le_one sk hnc g false .keywords 2 o hle

theorem currentKeywords_countSimple (sk : SimpleKeyword) (hnc : sk.isCumulative = false)
    (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) sk ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) sk =
      if g.hasSimpleKeyword o sk then 1 else 0 := by
  have hbound := currentKeywords_countSimple_le_one sk hnc g o hle
  cases hhas : g.hasSimpleKeyword o sk with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) sk :=
      (KeywordAbility.countSimple_pos_iff sk _).mpr hhas
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact KeywordAbility.countSimple_eq_zero_of_not_hasSimple sk hhas

end Game

end Mtg.Engine
